/// Compile JavaScript AST to Imperative IR
module Js.Compile.JsToIR

open Js.Lang.Ast
open Js.Runtime.Context
// Alias for Builtins module (hashPropertyName, etc.)
module Builtins = Js.Runtime.Builtins
module NetRuntime = Js.Runtime.NetRuntime
open Js.IR.Types
// Alias for HighLang to avoid conflicts with Js.Lang.Ast.Expr
module HL = Js.IR.HighLang

/// Global names defined by the prelude (not captured by closures)
/// This is the single source of truth — Prelude.isGlobal delegates here
let isPreludeGlobal (name: string) : bool =
    match name with
    | "Array" | "Promise" | "Math" | "Object" | "console" -> true
    | "parseInt" | "parseFloat" | "Number" | "String" | "Symbol" | "Function" | "Boolean" -> true
    | "JSON" | "Date" | "isNaN" | "isFinite" -> true
    | "Error" | "TypeError" | "RangeError" | "SyntaxError" -> true
    | "ReferenceError" | "URIError" | "EvalError" -> true
    | "NaN" | "Infinity" -> true
    | "undefined" | "null" | "true" | "false" -> true
    | "globalThis" | "self" | "global" -> true
    | "__compiledCount" -> true
    | _ -> false

/// Get the full list of global names for prelude registration
let getGlobalNames () : string list =
    ["Array"; "Promise"; "Math"; "Object"; "console";
     "parseInt"; "parseFloat"; "Number"; "String"; "Symbol"; "Function"; "Boolean";
     "JSON"; "Date"; "isNaN"; "isFinite";
     "Error"; "TypeError"; "RangeError"; "SyntaxError";
     "ReferenceError"; "URIError"; "EvalError";
     "NaN"; "Infinity";
     "globalThis"; "self"; "global";
     "__compiledCount"]

/// Compute captured variables from free vars, filtering out params, non-escaping known
/// functions, compile-time resolvable globals, and vars not in scope.
/// funcName: Some name to remove (self-reference), None to keep all
let computeCaptures
    (bodyFreeVars: Set<string>)
    (funcName: string option)
    (paramSet: Set<string>)
    (nonEscapingKnown: Set<string>)
    (declaredVars: Set<string>)
    (boxedVars: Map<string, string>)
    (globals: Map<string, int64>)
    : string list =
    bodyFreeVars
    |> fun s -> match funcName with Some n -> Set.remove n s | None -> s
    |> fun s -> Set.difference s paramSet
    |> fun s -> Set.difference s nonEscapingKnown
    |> Set.filter (fun name -> not (Map.containsKey name globals))
    |> Set.filter (fun name -> Set.contains name declaredVars || Map.containsKey name boxedVars)
    |> Set.toList
    |> List.sort

// Special values using 3-bit tagging scheme
// No longer stored in heap - these are immediate values encoded in the tag bits
// Tag constants are int64 since HL.Lit(LInt n) uses int64
module SpecialValues =
    open Js.Value.Tagged

    /// Get the tagged value for null (tag = 010)
    let nullValue () = Tag.Null
    /// Get the tagged value for undefined (tag = 011)
    let undefinedValue () = Tag.Undefined
    /// Get the tagged value for true (tag = 101)
    let trueValue () = Tag.True
    /// Get the tagged value for false (tag = 100)
    let falseValue () = Tag.False

/// Undefined value used as 'this' arg for JsCall/JsCallIndirect
let private jsUndefined = HL.Const(SpecialValues.undefinedValue())

// ============================================================================
// Declared Name Collection (for free variable detection)
// ============================================================================

/// Collect all variable/function names declared in statements.
/// Recurses into blocks, if/for/while/try/switch so that var declarations
/// (which hoist to function scope in JS) are captured. Also includes
/// let/const/function at any level (conservative — safe direction).
let collectAllDeclaredNames (stmts: Stmt list) : Set<string> =
    let names = ResizeArray<string>()
    let rec walk (stmt: Stmt) =
        match stmt with
        | SVar(name, _) | SLet(name, _) | SConst(name, _) -> names.Add(name)
        | SFunction(name, _, _) | SAsyncFunction(name, _, _) | SGeneratorFunction(name, _, _) -> names.Add(name)
        | SBlock stmts -> stmts |> List.iter walk
        | SIf(_, t, e) -> walk t; match e with Some e -> walk e | None -> ()
        | SWhile(_, body) | SDoWhile(body, _) -> walk body
        | SFor(init, _, _, body) ->
            match init with Some i -> walk i | None -> ()
            walk body
        | SForIn(varDecl, _, body) | SForOf(varDecl, _, body) ->
            match varDecl with ForVar n | ForLet n | ForConst n -> names.Add(n)
            walk body
        | STry(tryBody, exnVar, catchBody, finallyBody) ->
            tryBody |> List.iter walk
            names.Add(exnVar)
            catchBody |> List.iter walk
            match finallyBody with Some stmts -> stmts |> List.iter walk | None -> ()
        | SSwitch(_, cases) ->
            cases |> List.iter (fun case -> case.Body |> List.iter walk)
        | SLabel(_, body) -> walk body
        | SExport(ExportDecl inner) -> walk inner
        | _ -> ()
    stmts |> List.iter walk
    Set.ofSeq names

// ============================================================================
// Free Variable Analysis
// ============================================================================

/// Find free variables in an expression
let rec freeVarsExpr (expr: Expr) : Set<string> =
    match expr with
    | ENumber _ | EBool _ | ENull | EUndefined | EString _ | EThis -> Set.empty
    | EVar name -> Set.singleton name
    | EBinary(_, left, right) -> Set.union (freeVarsExpr left) (freeVarsExpr right)
    | EUnary(_, operand) -> freeVarsExpr operand
    | ECall(callee, args) ->
        let calleeVars = freeVarsExpr callee
        let argVars = args |> List.map freeVarsExpr |> Set.unionMany
        Set.union calleeVars argVars
    | EProperty(obj, _) -> freeVarsExpr obj
    | EAssign(target, value) -> Set.union (freeVarsExpr target) (freeVarsExpr value)
    | ECompoundAssign(_, target, value) -> Set.union (freeVarsExpr target) (freeVarsExpr value)
    | ETernary(cond, thenE, elseE) ->
        Set.unionMany [freeVarsExpr cond; freeVarsExpr thenE; freeVarsExpr elseE]
    | EIndex(arr, idx) -> Set.union (freeVarsExpr arr) (freeVarsExpr idx)
    | EObject props ->
        props |> List.map (fun (k, v) ->
            let kVars = match k with PropExpr e -> freeVarsExpr e | PropName _ | PropSpread -> Set.empty
            Set.union kVars (freeVarsExpr v)) |> Set.unionMany
    | EArray elems -> elems |> List.map freeVarsExpr |> Set.unionMany
    | ENew(ctor, args) ->
        let ctorVars = freeVarsExpr ctor
        let argVars = args |> List.map freeVarsExpr |> Set.unionMany
        Set.union ctorVars argVars
    | EFunction(name, params', body) ->
        // Function expression: free vars are those used but not in params
        let bodyVars = freeVarsStmts body
        let cleanParams = params' |> List.map (fun p -> if p.StartsWith("...") then p.Substring(3) else p)
        let boundVars =
            match name with
            | Some n -> Set.add n (Set.ofList cleanParams)
            | None -> Set.ofList cleanParams
        Set.difference bodyVars boundVars
    | EAwait expr -> freeVarsExpr expr
    | EAsyncFunction(name, params', body) ->
        // Async function expression: same as regular function
        let bodyVars = freeVarsStmts body
        let cleanParams = params' |> List.map (fun p -> if p.StartsWith("...") then p.Substring(3) else p)
        let boundVars =
            match name with
            | Some n -> Set.add n (Set.ofList cleanParams)
            | None -> Set.ofList cleanParams
        Set.difference bodyVars boundVars
    | EYield expr -> freeVarsExpr expr
    | EYieldStar expr -> freeVarsExpr expr
    | EGeneratorFunction(name, params', body) ->
        let bodyVars = freeVarsStmts body
        let cleanParams = params' |> List.map (fun p -> if p.StartsWith("...") then p.Substring(3) else p)
        let boundVars =
            match name with
            | Some n -> Set.add n (Set.ofList cleanParams)
            | None -> Set.ofList cleanParams
        Set.difference bodyVars boundVars
    | ETemplateLiteral(_, exprs) ->
        exprs |> List.map freeVarsExpr |> List.fold Set.union Set.empty
    | ESpread e -> freeVarsExpr e
    | EComma exprs -> exprs |> List.map freeVarsExpr |> List.fold Set.union Set.empty
    | ERegex _ -> Set.empty
    | EBuiltinCall(_, args) -> args |> List.map freeVarsExpr |> Set.unionMany

/// Find free variables in a statement
and freeVarsStmt (stmt: Stmt) : Set<string> =
    match stmt with
    | SVar(name, init) | SLet(name, init) ->
        // Variable declaration binds name, init may use free vars
        let initVars = match init with Some e -> freeVarsExpr e | None -> Set.empty
        Set.remove name initVars
    | SConst(name, init) ->
        // const always has init
        Set.remove name (freeVarsExpr init)
    | SExpr expr -> freeVarsExpr expr
    | SBlock stmts -> freeVarsStmts stmts
    | SIf(cond, thenBr, elseBr) ->
        let condVars = freeVarsExpr cond
        let thenVars = freeVarsStmt thenBr
        let elseVars = match elseBr with Some s -> freeVarsStmt s | None -> Set.empty
        Set.unionMany [condVars; thenVars; elseVars]
    | SWhile(cond, body) -> Set.union (freeVarsExpr cond) (freeVarsStmt body)
    | SDoWhile(body, cond) -> Set.union (freeVarsExpr cond) (freeVarsStmt body)
    | SFor(init, cond, incr, body) ->
        let initVars = match init with Some s -> freeVarsStmt s | None -> Set.empty
        let condVars = match cond with Some e -> freeVarsExpr e | None -> Set.empty
        let incrVars = match incr with Some e -> freeVarsExpr e | None -> Set.empty
        let bodyVars = freeVarsStmt body
        // Remove variables declared in the for-loop init from free vars
        // Handle both single-var (SVar) and multi-var (SBlock([SVar;...])) for-inits
        let declared = match init with
                       | Some(SVar(name, _)) | Some(SLet(name, _)) | Some(SConst(name, _)) -> Set.singleton name
                       | Some(SBlock stmts) ->
                           stmts |> List.choose (function
                               | SVar(name, _) | SLet(name, _) | SConst(name, _) -> Some name
                               | _ -> None)
                           |> Set.ofList
                       | _ -> Set.empty
        Set.difference (Set.unionMany [initVars; condVars; incrVars; bodyVars]) declared
    | SForIn(varDecl, obj, body) ->
        let varName = match varDecl with ForVar n | ForLet n | ForConst n -> n
        let objVars = freeVarsExpr obj
        let bodyVars = freeVarsStmt body |> Set.remove varName
        Set.union objVars bodyVars
    | SForOf(varDecl, iterable, body) ->
        let varName = match varDecl with ForVar n | ForLet n | ForConst n -> n
        let iterVars = freeVarsExpr iterable
        let bodyVars = freeVarsStmt body |> Set.remove varName
        Set.union iterVars bodyVars
    | SReturn expr -> match expr with Some e -> freeVarsExpr e | None -> Set.empty
    | SFunction(name, params', body) ->
        // Function declaration: binds name, params are local
        // Use freeVarsStmts to properly track local variable declarations
        let bodyVars = freeVarsStmts body
        let cleanParams = params' |> List.map (fun p -> if p.StartsWith("...") then p.Substring(3) else p)
        let localVars = Set.ofList (name :: cleanParams)
        Set.difference bodyVars localVars
    | SAsyncFunction(name, params', body) ->
        // Async function declaration: same as regular function
        let bodyVars = freeVarsStmts body
        let cleanParams = params' |> List.map (fun p -> if p.StartsWith("...") then p.Substring(3) else p)
        let localVars = Set.ofList (name :: cleanParams)
        Set.difference bodyVars localVars
    | SGeneratorFunction(name, params', body) ->
        let bodyVars = freeVarsStmts body
        let cleanParams = params' |> List.map (fun p -> if p.StartsWith("...") then p.Substring(3) else p)
        let localVars = Set.ofList (name :: cleanParams)
        Set.difference bodyVars localVars
    | SThrow expr -> freeVarsExpr expr
    | STry(tryBody, exnVar, catchBody, finallyBody) ->
        // Use freeVarsStmts to properly track local variable declarations
        let tryVars = freeVarsStmts tryBody
        let catchVars = freeVarsStmts catchBody
        let finallyVars = finallyBody |> Option.map freeVarsStmts |> Option.defaultValue Set.empty
        // exnVar is bound in catch body
        Set.unionMany [tryVars; Set.remove exnVar catchVars; finallyVars]
    | SSwitch(expr, cases) ->
        let exprVars = freeVarsExpr expr
        let caseVars =
            cases
            |> List.collect (fun c ->
                let testVars = c.Test |> Option.map freeVarsExpr |> Option.defaultValue Set.empty
                let bodyVars = freeVarsStmts c.Body
                [testVars; bodyVars])
            |> Set.unionMany
        Set.union exprVars caseVars
    | SBreak _ | SContinue _ | SEmpty -> Set.empty
    | SLabel(_, inner) -> freeVarsStmt inner

/// Find free variables in a list of statements, accounting for hoisting.
/// In JavaScript, var/function declarations hoist to function scope, so
/// references to later-declared names are NOT free variables.
and freeVarsStmts (stmts: Stmt list) : Set<string> =
    // Pre-collect all declarations (var, let, const, function) to handle hoisting.
    // All declared names in this scope are considered bound from the start.
    let allDeclared = collectAllDeclaredNames stmts
    // Process statements in order, accumulating free vars
    let rec loop free = function
        | [] -> free
        | stmt :: rest ->
            let stmtFree = freeVarsStmt stmt
            // Free vars are those not declared anywhere in this scope
            let newFree = Set.difference stmtFree allDeclared
            loop (Set.union free newFree) rest
    loop Set.empty stmts

// ============================================================================
// Variables Captured by Nested Functions
// ============================================================================

/// Collect variables captured by closure-creating nested function scopes within an
/// expression. EFunction expressions always create closures, so their captures are
/// always included. SFunction declarations are only included if they are in the
/// escaping set (non-escaping SFunctions are lambda-lifted and don't need boxing).
let rec private varsCapturedByFuncsExpr (escaping: Set<string>) (expr: Expr) : Set<string> =
    match expr with
    | EFunction(name, params', body) | EAsyncFunction(name, params', body) | EGeneratorFunction(name, params', body) ->
        // EFunction expressions always create closures - include their captures
        let bodyVars = freeVarsStmts body
        let cleanParams = params' |> List.map (fun p -> if p.StartsWith("...") then p.Substring(3) else p)
        let boundVars = match name with Some n -> Set.add n (Set.ofList cleanParams) | None -> Set.ofList cleanParams
        Set.difference bodyVars boundVars
    | ENumber _ | EBool _ | ENull | EUndefined | EString _ | EThis | EVar _ | ERegex _ -> Set.empty
    | EBinary(_, l, r) -> Set.union (varsCapturedByFuncsExpr escaping l) (varsCapturedByFuncsExpr escaping r)
    | EUnary(_, e) | EAwait e | EYield e | EYieldStar e | ESpread e -> varsCapturedByFuncsExpr escaping e
    | ECall(callee, args) ->
        Set.union (varsCapturedByFuncsExpr escaping callee) (args |> List.map (varsCapturedByFuncsExpr escaping) |> Set.unionMany)
    | EProperty(obj, _) -> varsCapturedByFuncsExpr escaping obj
    | EAssign(t, v) | ECompoundAssign(_, t, v) -> Set.union (varsCapturedByFuncsExpr escaping t) (varsCapturedByFuncsExpr escaping v)
    | ETernary(c, t, e) -> Set.unionMany [varsCapturedByFuncsExpr escaping c; varsCapturedByFuncsExpr escaping t; varsCapturedByFuncsExpr escaping e]
    | EIndex(a, i) -> Set.union (varsCapturedByFuncsExpr escaping a) (varsCapturedByFuncsExpr escaping i)
    | EObject props -> props |> List.map (fun (k, v) ->
        let kv = match k with PropExpr e -> varsCapturedByFuncsExpr escaping e | _ -> Set.empty
        Set.union kv (varsCapturedByFuncsExpr escaping v)) |> Set.unionMany
    | EArray elems -> elems |> List.map (varsCapturedByFuncsExpr escaping) |> Set.unionMany
    | ENew(ctor, args) ->
        Set.union (varsCapturedByFuncsExpr escaping ctor) (args |> List.map (varsCapturedByFuncsExpr escaping) |> Set.unionMany)
    | ETemplateLiteral(_, exprs) -> exprs |> List.map (varsCapturedByFuncsExpr escaping) |> Set.unionMany
    | EComma exprs -> exprs |> List.map (varsCapturedByFuncsExpr escaping) |> Set.unionMany
    | EBuiltinCall(_, args) -> args |> List.map (varsCapturedByFuncsExpr escaping) |> Set.unionMany

/// Collect variables captured by closure-creating nested function scopes in a statement.
/// All SFunction declarations contribute their captures, because non-escaping functions
/// may be called from escaping ones (transitive capture). If an escaping function `b`
/// calls non-escaping `y` which captures `An`, the transitive capture propagation will
/// add `An` to `b`'s closure. Since `b`'s closure is created before var assignments,
/// `An` must be boxed so `b` gets a reference (not a stale undefined value).
and private varsCapturedByFuncsStmt (escaping: Set<string>) (stmt: Stmt) : Set<string> =
    match stmt with
    | SFunction(name, params', body) | SAsyncFunction(name, params', body) | SGeneratorFunction(name, params', body) ->
        let bodyVars = freeVarsStmts body
        let cleanParams = params' |> List.map (fun p -> if p.StartsWith("...") then p.Substring(3) else p)
        Set.difference bodyVars (Set.ofList (name :: cleanParams))
    | SExpr e -> varsCapturedByFuncsExpr escaping e
    | SVar(_, Some init) | SLet(_, Some init) | SConst(_, init) -> varsCapturedByFuncsExpr escaping init
    | SVar(_, None) | SLet(_, None) | SReturn None | SBreak _ | SContinue _ | SEmpty -> Set.empty
    | SReturn(Some e) | SThrow e -> varsCapturedByFuncsExpr escaping e
    | SBlock stmts -> stmts |> List.map (varsCapturedByFuncsStmt escaping) |> Set.unionMany
    | SIf(cond, thenBr, elseBr) ->
        Set.unionMany [varsCapturedByFuncsExpr escaping cond; varsCapturedByFuncsStmt escaping thenBr;
                       match elseBr with Some s -> varsCapturedByFuncsStmt escaping s | None -> Set.empty]
    | SWhile(cond, body) | SDoWhile(body, cond) ->
        Set.union (varsCapturedByFuncsExpr escaping cond) (varsCapturedByFuncsStmt escaping body)
    | SFor(init, cond, incr, body) ->
        Set.unionMany [match init with Some s -> varsCapturedByFuncsStmt escaping s | None -> Set.empty;
                       match cond with Some e -> varsCapturedByFuncsExpr escaping e | None -> Set.empty;
                       match incr with Some e -> varsCapturedByFuncsExpr escaping e | None -> Set.empty;
                       varsCapturedByFuncsStmt escaping body]
    | SForIn(_, obj, body) | SForOf(_, obj, body) ->
        Set.union (varsCapturedByFuncsExpr escaping obj) (varsCapturedByFuncsStmt escaping body)
    | STry(tryBody, _, catchBody, finallyBody) ->
        Set.unionMany [tryBody |> List.map (varsCapturedByFuncsStmt escaping) |> Set.unionMany;
                       catchBody |> List.map (varsCapturedByFuncsStmt escaping) |> Set.unionMany;
                       match finallyBody with Some b -> b |> List.map (varsCapturedByFuncsStmt escaping) |> Set.unionMany | None -> Set.empty]
    | SSwitch(e, cases) ->
        Set.union (varsCapturedByFuncsExpr escaping e)
                  (cases |> List.collect (fun c -> c.Body) |> List.map (varsCapturedByFuncsStmt escaping) |> Set.unionMany)
    | SLabel(_, inner) -> varsCapturedByFuncsStmt escaping inner
    | SDebugger -> Set.empty
    | SExport(ExportDecl inner) -> varsCapturedByFuncsStmt escaping inner
    | SExport _ -> Set.empty

/// Collect all variables captured by closure-creating nested functions in a list of
/// statements. Only includes captures from escaping SFunction declarations and all
/// EFunction expressions (which always create closures).
let private varsCapturedByNestedFuncs (escaping: Set<string>) (body: Stmt list) : Set<string> =
    body |> List.map (varsCapturedByFuncsStmt escaping) |> Set.unionMany

// ============================================================================
// Transitive Capture Computation for Lambda Lifting
// ============================================================================

/// Extract the names of known (direct-call) functions called from statements.
/// Only considers ECall(EVar name, args) patterns where name is in knownFunctions.
let rec private calledKnownFuncsExpr (known: Set<string>) (expr: Expr) : Set<string> =
    match expr with
    | ECall(EVar name, args) ->
        let callee = if Set.contains name known then Set.singleton name else Set.empty
        let argCalls = args |> List.map (calledKnownFuncsExpr known) |> Set.unionMany
        Set.union callee argCalls
    | ENew(EVar name, args) ->
        let callee = if Set.contains name known then Set.singleton name else Set.empty
        let argCalls = args |> List.map (calledKnownFuncsExpr known) |> Set.unionMany
        Set.union callee argCalls
    | ECall(callee, args) ->
        let cs = calledKnownFuncsExpr known callee
        let acs = args |> List.map (calledKnownFuncsExpr known) |> Set.unionMany
        Set.union cs acs
    | ENew(ctor, args) ->
        let cs = calledKnownFuncsExpr known ctor
        let acs = args |> List.map (calledKnownFuncsExpr known) |> Set.unionMany
        Set.union cs acs
    | EBinary(_, l, r) -> Set.union (calledKnownFuncsExpr known l) (calledKnownFuncsExpr known r)
    | EUnary(_, e) -> calledKnownFuncsExpr known e
    | ETernary(c, t, e) -> Set.unionMany [calledKnownFuncsExpr known c; calledKnownFuncsExpr known t; calledKnownFuncsExpr known e]
    | EProperty(obj, _) -> calledKnownFuncsExpr known obj
    | EIndex(arr, idx) -> Set.union (calledKnownFuncsExpr known arr) (calledKnownFuncsExpr known idx)
    | EAssign(t, v) | ECompoundAssign(_, t, v) -> Set.union (calledKnownFuncsExpr known t) (calledKnownFuncsExpr known v)
    | EArray elems -> elems |> List.map (calledKnownFuncsExpr known) |> Set.unionMany
    | EObject props -> props |> List.map (fun (_, v) -> calledKnownFuncsExpr known v) |> Set.unionMany
    | EFunction(_, _, body) -> calledKnownFuncsStmts known body
    | EComma exprs -> exprs |> List.map (calledKnownFuncsExpr known) |> Set.unionMany
    | ESpread e -> calledKnownFuncsExpr known e
    | ETemplateLiteral(_, exprs) -> exprs |> List.map (calledKnownFuncsExpr known) |> Set.unionMany
    | _ -> Set.empty

and private calledKnownFuncsStmt (known: Set<string>) (stmt: Stmt) : Set<string> =
    match stmt with
    | SExpr e | SThrow e -> calledKnownFuncsExpr known e
    | SReturn(Some e) -> calledKnownFuncsExpr known e
    | SVar(_, Some e) -> calledKnownFuncsExpr known e
    | SLet(_, Some e) -> calledKnownFuncsExpr known e
    | SConst(_, e) -> calledKnownFuncsExpr known e
    | SBlock stmts -> calledKnownFuncsStmts known stmts
    | SIf(cond, thenBr, elseBr) ->
        let cs = calledKnownFuncsExpr known cond
        let ts = calledKnownFuncsStmt known thenBr
        let es = match elseBr with Some s -> calledKnownFuncsStmt known s | None -> Set.empty
        Set.unionMany [cs; ts; es]
    | SWhile(c, body) | SDoWhile(body, c) ->
        Set.union (calledKnownFuncsExpr known c) (calledKnownFuncsStmt known body)
    | SFor(init, cond, incr, body) ->
        let is = match init with Some s -> calledKnownFuncsStmt known s | None -> Set.empty
        let cs = match cond with Some e -> calledKnownFuncsExpr known e | None -> Set.empty
        let ins = match incr with Some e -> calledKnownFuncsExpr known e | None -> Set.empty
        Set.unionMany [is; cs; ins; calledKnownFuncsStmt known body]
    | SForIn(_, obj, body) | SForOf(_, obj, body) ->
        Set.union (calledKnownFuncsExpr known obj) (calledKnownFuncsStmt known body)
    | STry(tryBody, _, catchBody, finallyBody) ->
        let ts = calledKnownFuncsStmts known tryBody
        let cs = calledKnownFuncsStmts known catchBody
        let fs = match finallyBody with Some s -> calledKnownFuncsStmts known s | None -> Set.empty
        Set.unionMany [ts; cs; fs]
    | SSwitch(e, cases) ->
        let es = calledKnownFuncsExpr known e
        let cs = cases |> List.map (fun c -> calledKnownFuncsStmts known c.Body) |> Set.unionMany
        Set.union es cs
    | SLabel(_, body) -> calledKnownFuncsStmt known body
    | _ -> Set.empty

and private calledKnownFuncsStmts (known: Set<string>) (stmts: Stmt list) : Set<string> =
    stmts |> List.map (calledKnownFuncsStmt known) |> Set.unionMany

/// Compute transitive captures for a set of function declarations.
/// When lambda-lifted function F calls lambda-lifted function G, F must
/// capture everything G captures (since F expands calls to G with G's captures).
/// Returns a map: originalFuncName → capture list (sorted, deduplicated).
let computeTransitiveCaptures
    (funcDecls: (string * string list * Stmt list) list)
    (knownFunctions: Set<string>)
    (escapingFunctions: Set<string>)
    (declaredVars: Set<string>)
    (boxedVars: Map<string, string>)
    (globals: Map<string, int64>)
    : Map<string, string list> =

    let funcNames = funcDecls |> List.map (fun (n, _, _) -> n) |> Set.ofList
    let nonEscapingKnown = Set.difference knownFunctions escapingFunctions

    // Step 1: Compute direct captures for each function
    let directCaptures =
        funcDecls |> List.map (fun (origName, parameters, body) ->
            let bodyFreeVars = freeVarsStmts body
            let paramSet = Set.ofList parameters
            let escapes = Set.contains origName escapingFunctions
            let funcNameOpt = if escapes then None else Some origName
            let captured =
                computeCaptures bodyFreeVars funcNameOpt paramSet nonEscapingKnown declaredVars boxedVars globals
                |> Set.ofList
            (origName, captured)
        ) |> Map.ofList

    // Step 2: Compute which known functions each function calls
    let callGraph =
        funcDecls |> List.map (fun (origName, _, body) ->
            // Only track calls to sibling functions (same-level known funcs)
            let called = calledKnownFuncsStmts funcNames body
            (origName, Set.remove origName called)  // Don't track self-recursion
        ) |> Map.ofList

    // Step 3: Fixed-point iteration to propagate captures transitively
    let mutable captures = directCaptures
    let mutable changed = true
    while changed do
        changed <- false
        for KeyValue(funcName, called) in callGraph do
            let currentCaps = Map.tryFind funcName captures |> Option.defaultValue Set.empty
            let mutable newCaps = currentCaps
            for calledFunc in called do
                match Map.tryFind calledFunc captures with
                | Some calledCaps ->
                    // Add callee's captures to caller's captures
                    // (except for params of the calling function — those are already bound)
                    newCaps <- Set.union newCaps calledCaps
                | None -> ()
            if newCaps <> currentCaps then
                captures <- Map.add funcName newCaps captures
                changed <- true

    // Step 4: Remove locally declared names from transitive captures.
    // A function's local var declarations (e.g. `var c = ...`) shadow outer captures,
    // so even if transitive expansion added them, they must not be captured.
    let captures =
        funcDecls |> List.fold (fun caps (name, parameters, body) ->
            let bodyLocalDecls = collectAllDeclaredNames body
            let paramSet = Set.ofList parameters
            match Map.tryFind name caps with
            | Some funcCaps ->
                let filtered = funcCaps |> Set.filter (fun v ->
                    not (Set.contains v bodyLocalDecls) && not (Set.contains v paramSet))
                Map.add name filtered caps
            | None -> caps
        ) captures

    // Convert to sorted lists
    captures |> Map.map (fun _ caps -> caps |> Set.toList |> List.sort)

// ============================================================================
// 'this' Usage Detection
// ============================================================================

/// Check if an expression uses 'this' keyword
let rec usesThisExpr (expr: Expr) : bool =
    match expr with
    | EThis -> true
    | ENumber _ | EBool _ | ENull | EUndefined | EString _ -> false
    | EVar _ -> false
    | EBinary(_, l, r) -> usesThisExpr l || usesThisExpr r
    | EUnary(_, e) -> usesThisExpr e
    | ECall(callee, args) -> usesThisExpr callee || List.exists usesThisExpr args
    | EProperty(obj, _) -> usesThisExpr obj
    | EAssign(target, value) -> usesThisExpr target || usesThisExpr value
    | ECompoundAssign(_, target, value) -> usesThisExpr target || usesThisExpr value
    | ETernary(c, t, e) -> usesThisExpr c || usesThisExpr t || usesThisExpr e
    | EIndex(arr, idx) -> usesThisExpr arr || usesThisExpr idx
    | EObject props -> props |> List.exists (fun (k, v) ->
        (match k with PropExpr e -> usesThisExpr e | PropName _ | PropSpread -> false) || usesThisExpr v)
    | EArray elems -> elems |> List.exists usesThisExpr
    | ENew(ctor, args) -> usesThisExpr ctor || List.exists usesThisExpr args
    | EFunction _ | EAsyncFunction _ | EGeneratorFunction _ -> false  // Don't recurse into nested functions
    | EAwait e -> usesThisExpr e
    | EYield e -> usesThisExpr e
    | EYieldStar e -> usesThisExpr e
    | ETemplateLiteral(_, exprs) -> exprs |> List.exists usesThisExpr
    | ESpread e -> usesThisExpr e
    | EComma exprs -> exprs |> List.exists usesThisExpr
    | ERegex _ -> false
    | EBuiltinCall(_, args) -> args |> List.exists usesThisExpr

/// Check if a list of statements uses 'this' keyword (top level only, not nested functions)
and usesThisStmts (stmts: Stmt list) : bool =
    stmts |> List.exists usesThisStmt

and usesThisStmt (stmt: Stmt) : bool =
    match stmt with
    | SVar(_, Some e) | SLet(_, Some e) -> usesThisExpr e
    | SVar(_, None) | SLet(_, None) -> false
    | SConst(_, e) -> usesThisExpr e
    | SExpr e -> usesThisExpr e
    | SBlock stmts -> usesThisStmts stmts
    | SIf(c, t, e) -> usesThisExpr c || usesThisStmt t || (match e with Some s -> usesThisStmt s | None -> false)
    | SWhile(c, b) -> usesThisExpr c || usesThisStmt b
    | SDoWhile(b, c) -> usesThisStmt b || usesThisExpr c
    | SFor(init, cond, incr, body) ->
        (match init with Some s -> usesThisStmt s | None -> false) ||
        (match cond with Some e -> usesThisExpr e | None -> false) ||
        (match incr with Some e -> usesThisExpr e | None -> false) ||
        usesThisStmt body
    | SForIn(_, obj, body) -> usesThisExpr obj || usesThisStmt body
    | SReturn(Some e) -> usesThisExpr e
    | SReturn None -> false
    | SBreak _ | SContinue _ | SEmpty -> false
    | SLabel(_, inner) -> usesThisStmt inner
    | SFunction _ | SAsyncFunction _ | SGeneratorFunction _ -> false  // Don't recurse into nested functions
    | STry(tryBody, _, catchBody, finallyBody) ->
        usesThisStmts tryBody || usesThisStmts catchBody ||
        (match finallyBody with Some stmts -> usesThisStmts stmts | None -> false)
    | SThrow e -> usesThisExpr e
    | SForOf(_, iterable, body) -> usesThisExpr iterable || usesThisStmt body
    | SSwitch(expr, cases) ->
        usesThisExpr expr ||
        cases |> List.exists (fun c ->
            (match c.Test with Some e -> usesThisExpr e | None -> false) ||
            usesThisStmts c.Body)

// ============================================================================
// Escape Analysis
// ============================================================================

/// Determines if a function escapes its defining scope.
/// A function escapes if it:
/// - Is returned from a function
/// - Is assigned to an object property
/// - Is assigned to an array element
/// - Is passed to another function (conservative)
/// Non-escaping functions can use lambda lifting (more efficient)
/// Escaping functions need heap-allocated closure objects

type EscapeCtx = {
    /// Functions known to escape
    mutable EscapingFunctions: Set<string>
    /// Current function being analyzed (for detecting returns)
    CurrentFunction: string option
}

/// Check if an expression might cause values to escape
let rec private escapeAnalysisExpr (ctx: EscapeCtx) (expr: Expr) : unit =
    match expr with
    | ENumber _ | EBool _ | ENull | EUndefined | EString _ | EThis -> ()
    | EVar name ->
        // If a variable name is used as a value (not just called), and it's a function,
        // it should be marked as escaping. We mark all variable references conservatively.
        // Non-function names will simply be ignored during compilation.
        ctx.EscapingFunctions <- Set.add name ctx.EscapingFunctions
    | EBinary(_, left, right) ->
        escapeAnalysisExpr ctx left
        escapeAnalysisExpr ctx right
    | EUnary(_, operand) -> escapeAnalysisExpr ctx operand
    | ECall(callee, args) ->
        // Don't mark the callee as escaping if it's a direct function call (EVar)
        // Direct calls like f() don't require f to escape, only value uses do
        match callee with
        | EVar _ -> ()  // Direct call - callee doesn't escape
        | _ -> escapeAnalysisExpr ctx callee
        // Arguments passed to function calls might escape (conservative)
        for arg in args do
            match arg with
            | EFunction(name, _, _) ->
                match name with
                | Some n -> ctx.EscapingFunctions <- Set.add n ctx.EscapingFunctions
                | None -> ()  // Anonymous functions always need closure if captured
            | _ -> ()
            escapeAnalysisExpr ctx arg
    | EProperty(obj, _) -> escapeAnalysisExpr ctx obj
    | EAssign(EProperty(obj, _), value) ->
        // Property assignment - value escapes
        escapeAnalysisExpr ctx obj
        match value with
        | EFunction(Some name, _, _) ->
            ctx.EscapingFunctions <- Set.add name ctx.EscapingFunctions
        | _ -> ()
        escapeAnalysisExpr ctx value
    | EAssign(EIndex(arr, idx), value) ->
        // Array assignment - value escapes
        escapeAnalysisExpr ctx arr
        escapeAnalysisExpr ctx idx
        match value with
        | EFunction(Some name, _, _) ->
            ctx.EscapingFunctions <- Set.add name ctx.EscapingFunctions
        | _ -> ()
        escapeAnalysisExpr ctx value
    | EAssign(target, value) ->
        escapeAnalysisExpr ctx target
        escapeAnalysisExpr ctx value
    | ECompoundAssign(_, target, value) ->
        escapeAnalysisExpr ctx target
        escapeAnalysisExpr ctx value
    | ETernary(cond, thenE, elseE) ->
        escapeAnalysisExpr ctx cond
        escapeAnalysisExpr ctx thenE
        escapeAnalysisExpr ctx elseE
    | EIndex(arr, idx) ->
        escapeAnalysisExpr ctx arr
        escapeAnalysisExpr ctx idx
    | EObject props ->
        // Object properties cause escaping
        for (k, v) in props do
            match k with PropExpr e -> escapeAnalysisExpr ctx e | PropName _ | PropSpread -> ()
            match v with
            | EFunction(Some name, _, _) ->
                ctx.EscapingFunctions <- Set.add name ctx.EscapingFunctions
            | EVar name ->
                // Variable reference in object property - if it's a function, it escapes
                ctx.EscapingFunctions <- Set.add name ctx.EscapingFunctions
            | _ -> ()
            escapeAnalysisExpr ctx v
    | EArray elems ->
        // Array elements cause escaping
        for elem in elems do
            match elem with
            | EFunction(Some name, _, _) ->
                ctx.EscapingFunctions <- Set.add name ctx.EscapingFunctions
            | _ -> ()
            escapeAnalysisExpr ctx elem
    | ENew(EVar _, args) ->
        // Constructor called directly by name - doesn't escape (like ECall)
        for arg in args do escapeAnalysisExpr ctx arg
    | ENew(ctor, args) ->
        escapeAnalysisExpr ctx ctor
        for arg in args do escapeAnalysisExpr ctx arg
    | EFunction(name, params', body) ->
        // Analyze function body
        let innerCtx = { ctx with CurrentFunction = name }
        for stmt in body do escapeAnalysisStmt innerCtx stmt
        ctx.EscapingFunctions <- Set.union ctx.EscapingFunctions innerCtx.EscapingFunctions
    | EAwait expr -> escapeAnalysisExpr ctx expr
    | EAsyncFunction(name, params', body) ->
        // Analyze async function body
        let innerCtx = { ctx with CurrentFunction = name }
        for stmt in body do escapeAnalysisStmt innerCtx stmt
        ctx.EscapingFunctions <- Set.union ctx.EscapingFunctions innerCtx.EscapingFunctions
    | EYield expr -> escapeAnalysisExpr ctx expr
    | EYieldStar expr -> escapeAnalysisExpr ctx expr
    | EGeneratorFunction(name, params', body) ->
        let innerCtx = { ctx with CurrentFunction = name }
        for stmt in body do escapeAnalysisStmt innerCtx stmt
        ctx.EscapingFunctions <- Set.union ctx.EscapingFunctions innerCtx.EscapingFunctions
    | ETemplateLiteral(_, exprs) ->
        for e in exprs do escapeAnalysisExpr ctx e
    | ESpread e -> escapeAnalysisExpr ctx e
    | EComma exprs -> for e in exprs do escapeAnalysisExpr ctx e
    | ERegex _ -> ()
    | EBuiltinCall(_, args) -> for e in args do escapeAnalysisExpr ctx e

/// Check if a statement causes values to escape
and private escapeAnalysisStmt (ctx: EscapeCtx) (stmt: Stmt) : unit =
    match stmt with
    | SVar(_, Some expr) | SLet(_, Some expr) -> escapeAnalysisExpr ctx expr
    | SVar(_, None) | SLet(_, None) -> ()
    | SConst(_, expr) -> escapeAnalysisExpr ctx expr
    | SExpr expr -> escapeAnalysisExpr ctx expr
    | SBlock stmts -> for s in stmts do escapeAnalysisStmt ctx s
    | SIf(cond, thenBr, elseBr) ->
        escapeAnalysisExpr ctx cond
        escapeAnalysisStmt ctx thenBr
        elseBr |> Option.iter (escapeAnalysisStmt ctx)
    | SWhile(cond, body) ->
        escapeAnalysisExpr ctx cond
        escapeAnalysisStmt ctx body
    | SDoWhile(body, cond) ->
        escapeAnalysisExpr ctx cond
        escapeAnalysisStmt ctx body
    | SFor(init, cond, incr, body) ->
        init |> Option.iter (escapeAnalysisStmt ctx)
        cond |> Option.iter (escapeAnalysisExpr ctx)
        incr |> Option.iter (escapeAnalysisExpr ctx)
        escapeAnalysisStmt ctx body
    | SForIn(_, obj, body) ->
        escapeAnalysisExpr ctx obj
        escapeAnalysisStmt ctx body
    | SForOf(_, iterable, body) ->
        escapeAnalysisExpr ctx iterable
        escapeAnalysisStmt ctx body
    | SReturn (Some expr) ->
        // Returned values escape
        match expr with
        | EFunction(Some name, _, _) ->
            ctx.EscapingFunctions <- Set.add name ctx.EscapingFunctions
        | EVar name ->
            // If returning a variable that is a function, it escapes.
            // Conservatively mark any returned variable name as escaping
            // (non-function names will simply not match any SFunction and be harmless).
            ctx.EscapingFunctions <- Set.add name ctx.EscapingFunctions
        | _ -> ()
        escapeAnalysisExpr ctx expr
    | SReturn None -> ()
    | SFunction(name, params', body) ->
        let innerCtx = { ctx with CurrentFunction = Some name }
        for s in body do escapeAnalysisStmt innerCtx s
        // Merge escaping functions found in inner scope back to parent
        ctx.EscapingFunctions <- Set.union ctx.EscapingFunctions innerCtx.EscapingFunctions
    | SAsyncFunction(name, params', body) ->
        let innerCtx = { ctx with CurrentFunction = Some name }
        for s in body do escapeAnalysisStmt innerCtx s
        // Merge escaping functions found in inner scope back to parent
        ctx.EscapingFunctions <- Set.union ctx.EscapingFunctions innerCtx.EscapingFunctions
    | SGeneratorFunction(name, params', body) ->
        let innerCtx = { ctx with CurrentFunction = Some name }
        for s in body do escapeAnalysisStmt innerCtx s
        ctx.EscapingFunctions <- Set.union ctx.EscapingFunctions innerCtx.EscapingFunctions
    | SThrow expr -> escapeAnalysisExpr ctx expr
    | STry(tryBody, _, catchBody, finallyBody) ->
        for s in tryBody do escapeAnalysisStmt ctx s
        for s in catchBody do escapeAnalysisStmt ctx s
        finallyBody |> Option.iter (List.iter (escapeAnalysisStmt ctx))
    | SSwitch(expr, cases) ->
        escapeAnalysisExpr ctx expr
        for case in cases do
            case.Test |> Option.iter (escapeAnalysisExpr ctx)
            for s in case.Body do escapeAnalysisStmt ctx s
    | SBreak _ | SContinue _ | SEmpty -> ()
    | SLabel(_, inner) -> escapeAnalysisStmt ctx inner

/// Analyze a program and return the set of escaping function names
let analyzeEscaping (program: Js.Lang.Ast.Program) : Set<string> =
    let ctx = { EscapingFunctions = Set.empty; CurrentFunction = None }
    for stmt in program do escapeAnalysisStmt ctx stmt
    ctx.EscapingFunctions

// ============================================================================
// Compilation Context
// ============================================================================

/// Property slot mapping: variable name -> (property name -> slot index)
type ObjectLayout = Map<string, Map<string, int>>

/// Shape registry: maps layout hash to shape ID and slot mapping
/// Shape = int64 (used as shape identifier in object header)
type Shape = {
    Id: int64
    Slots: Map<string, int>  // property name -> slot index
}

/// Shape registry adapter - uses global Js.Object.Shape.registry
/// but provides GetOrCreate interface for compiler use
type ShapeRegistryAdapter() =
    /// Get or create a shape for a given property list
    /// Returns the global Shape with proper ID
    member _.GetOrCreate(slots: Map<string, int>) : Shape =
        // Convert map to ordered property list (sorted by slot index)
        let propNames =
            slots
            |> Map.toList
            |> List.sortBy snd  // Sort by slot index
            |> List.map fst     // Get property names in order
        // Use global registry to create/get shape
        let globalShape = Js.Object.Shape.registry.GetOrCreateShape(propNames)
        // printfn "      ShapeRegistryAdapter.GetOrCreate: props=[%s] -> id=%d" (String.concat ", " propNames) globalShape.Id
        // Convert to local Shape type
        { Id = globalShape.Id
          Slots = slots }

    /// Look up shape by ID in global registry
    member _.TryGetById(id: int64) : Shape option =
        match Js.Object.Shape.registry.GetShape(id) with
        | Some gs ->
            // Convert from global Shape to local Shape
            let slots = gs.PropertyMap |> Seq.map (fun kv -> kv.Key, kv.Value) |> Map.ofSeq
            Some { Id = gs.Id; Slots = slots }
        | None -> None

    /// Get all shapes from global registry
    member _.All() : Shape list =
        Js.Object.Shape.registry.AllShapes()
        |> List.map (fun gs ->
            let slots = gs.PropertyMap |> Seq.map (fun kv -> kv.Key, kv.Value) |> Map.ofSeq
            { Id = gs.Id; Slots = slots })

    /// Find the best shape that contains a given property name
    /// Prefers shapes with the most slots (most specific/final shapes)
    member this.FindBestShapeFor(propName: string) : (int64 * int) option =
        this.All()
        |> List.choose (fun shape ->
            match Map.tryFind propName shape.Slots with
            | Some slotIdx -> Some (shape.Id, slotIdx, Map.count shape.Slots)
            | None -> None)
        |> List.sortByDescending (fun (_, _, count) -> count)
        |> List.tryHead
        |> Option.map (fun (id, slot, _) -> (id, slot))

/// Alias for backward compatibility
type ShapeRegistry = ShapeRegistryAdapter

/// Polymorphic IC data entry layout (72 bytes, pinned in memory):
/// [0:4]  = entryCount (int32)
/// [4:4]  = state (int32): 0=uninit, 1=mono, 2=poly, 3=mega
/// [8:16] = entry0: [shapeId:8][byteOffset:4][pad:4]
/// [24:16] = entry1
/// [40:16] = entry2
/// [56:16] = entry3
type ICDataAllocator() =
    // Chunked bump arena for polymorphic IC data.
    // Absolute addresses are baked into compiled code, so old chunks can never move.
    // New chunks (doubled size) are allocated when current fills.
    // All chunks tracked for freeing on VM dispose.
    let slotSize = 72
    let mutable chunkSlots = 1024                 // ~72KB first chunk
    let chunks = System.Collections.Generic.List<nativeint>()
    let allocChunk (slots: int) =
        let size = slots * slotSize
        let p = System.Runtime.InteropServices.Marshal.AllocHGlobal(size)
        for i in 0..size-1 do System.Runtime.InteropServices.Marshal.WriteByte(p + nativeint i, 0uy)
        chunks.Add(p)
        p
    let mutable currentChunk = allocChunk chunkSlots
    let mutable nextSlot = 0

    /// Allocate a polymorphic IC data slot and return its address
    /// Pre-initializes with one entry (monomorphic state)
    /// Slot index is converted to byte offset: 4 + slotIdx * 4 (32-bit slots)
    member _.Allocate(expectedShapeId: int64, expectedSlotIndex: int) : nativeint =
        if nextSlot >= chunkSlots then
            chunkSlots <- chunkSlots * 2          // double chunk size
            currentChunk <- allocChunk chunkSlots
            nextSlot <- 0

        let addr = currentChunk + nativeint (nextSlot * slotSize)
        nextSlot <- nextSlot + 1

        // Pre-initialize as monomorphic (1 entry)
        // EntryCount = 1
        System.Runtime.InteropServices.Marshal.WriteInt32(addr, 1)
        // State = 1 (monomorphic)
        System.Runtime.InteropServices.Marshal.WriteInt32(addr + 4n, 1)
        // Entry0.ShapeId at offset 8 (8 bytes)
        System.Runtime.InteropServices.Marshal.WriteInt64(addr + 8n, expectedShapeId)
        // Entry0.ByteOffset at offset 16 (4 bytes) - 32-bit slot layout
        // Object layout: [0:header(8B)][8:slot0(4B)][12:slot1(4B)]...
        let byteOffset = 8 + expectedSlotIndex * 4
        System.Runtime.InteropServices.Marshal.WriteInt32(addr + 16n, byteOffset)

        addr

    /// Get base address of first IC data chunk
    member _.BaseAddress = if chunks.Count > 0 then chunks.[0] else 0n

    /// Free all chunks (call on dispose)
    member _.Free() =
        for c in chunks do
            System.Runtime.InteropServices.Marshal.FreeHGlobal(c)
        chunks.Clear()

    interface System.IDisposable with
        member this.Dispose() = this.Free()

type CompileCtx = {
    /// Local variables in scope (for closure analysis)
    Locals: Set<string>
    /// Parameters of current function
    Params: Set<string>
    /// Known function names (to distinguish calls)
    KnownFunctions: Set<string>
    /// Captured variables for each function (lambda lifting)
    mutable FunctionCaptures: Map<string, string list>
    /// Object property layouts: var name -> (prop name -> slot index)
    mutable ObjectLayouts: ObjectLayout
    /// Collected function definitions
    mutable Functions: (string * string list * string option * HL.Expr) list
    /// Fresh variable counter
    mutable FreshCounter: int
    /// Shape registry for IC support
    Shapes: ShapeRegistry
    /// IC data allocator
    ICData: ICDataAllocator
    /// Functions that escape their defining scope (need closure objects)
    EscapingFunctions: Set<string>
    /// Closure layouts: function name -> (closure var name -> slot index)
    /// Slot 0 is function pointer, slots 1+ are captured variables
    mutable ClosureLayouts: Map<string, Map<string, int>>
    /// Variables declared with const (immutable)
    mutable ConstVars: Set<string>
    /// Variables that hold closure objects (from function expressions)
    mutable ClosureVars: Set<string>
    /// In async function context: Some(promiseVar) means return should resolve the promise
    AsyncPromiseVar: string option
    /// In generator function context: Some(genStateVar) means yield should suspend
    GeneratorStateVar: string option
    /// Whether we're inside a function that uses 'this' (has __this param)
    InThisFunction: bool
    /// Whether we're inside an escaping function (has __closure param prepended to JsCall args)
    InEscapingFunction: bool
    /// Global values from prelude (Array, Math, Promise, etc.)
    /// Maps global name -> int64 value (heap pointer or immediate)
    Globals: Map<string, int64>
    /// Variables that are captured by a closure and mutated inside it
    /// Maps var name -> box variable name (the box is a heap-allocated cell)
    mutable BoxedVars: Map<string, string>
    /// Variables known to hold JsArray-format arrays (for array method dispatch)
    mutable ArrayVars: Set<string>
    /// Variables known to hold arrays of strings (e.g., from Object.keys)
    mutable StringArrayVars: Set<string>
    /// Variables known to hold string values (for string method dispatch)
    mutable StringVars: Set<string>
    /// Variables known to hold Map objects (for Map method dispatch)
    mutable MapVars: Set<string>
    /// Variables known to hold Set objects (for Set method dispatch)
    mutable SetVars: Set<string>
    /// Variables known to hold WeakMap objects
    mutable WeakMapVars: Set<string>
    /// Variables known to hold WeakSet objects
    mutable WeakSetVars: Set<string>
    /// Variables known to hold RegExp values (for regex method dispatch)
    mutable RegExpVars: Set<string>
    /// Functions that use 'this' keyword (constructors) - need __this as extra param
    mutable ThisFunctions: Set<string>
    /// Constructor name -> final property layout (captured after compiling constructor body)
    mutable ConstructorLayouts: Map<string, Map<string, int>>
    /// Constructor name -> IR variable holding the prototype object
    mutable PrototypeValues: Map<string, string>
    /// Variable name -> constructor name (tracks instances created via new)
    mutable ConstructorInstances: Map<string, string>
    /// Constructor name -> set of prototype method names that use 'this'
    mutable ProtoThisMethods: Map<string, Set<string>>
    /// Function name -> parameter count (for padding missing args with undefined)
    mutable FunctionParamCounts: Map<string, int>
    /// Function name -> rest param start index (for packing trailing args into array)
    mutable RestParamFunctions: Map<string, int>
    /// Current loop nesting depth (for labeled break/continue)
    mutable LoopDepth: int
    /// For-loop increment expression for unlabeled continue (innermost for-loop only)
    mutable ForLoopIncr: HL.Expr option
    /// Label -> (loop depth, optional increment expr for for-loop continue)
    mutable Labels: Map<string, int * HL.Expr option>
    /// Function name -> FuncTable index (pre-allocated, patched after JIT)
    mutable FuncTableIndices: Map<string, int>
    /// Top-level var names that need globalThis assignment (script scope)
    GlobalVars: Set<string>
    /// All declared variable/function names in current scope chain
    /// Used to detect free variable assignments (undeclared → globalThis set)
    mutable DeclaredVars: Set<string>
    /// Function declaration renames (original name → unique name) within function expression bodies
    /// Used to avoid name collisions when multiple function expressions contain same-named function declarations
    mutable FuncRenames: Map<string, string>
    /// Pre-computed captures for function declarations (original name → capture list).
    /// Populated by EFunction handler with transitive closure over call dependencies.
    /// SFunction handler uses these instead of computing captures from scratch.
    mutable PrecomputedCaptures: Map<string, string list>
    /// Pre-allocated closures for escaping function declarations.
    /// Maps original function name -> closure IR variable name.
    /// Set by EFunction handler's two-phase closure creation.
    /// When present, SFunction handler skips allocation and only sets captures.
    mutable PreAllocatedClosures: Map<string, string>
}

let fresh (ctx: CompileCtx) (prefix: string) =
    ctx.FreshCounter <- ctx.FreshCounter + 1
    sprintf "%s_%d" prefix ctx.FreshCounter

/// Get current globals from prelude store
/// Returns a map of global name -> int64 value
let private getPreludeGlobals () : Map<string, int64> =
    getGlobalNames()
    |> List.choose (fun name ->
        match Js.Runtime.NetRuntime.tryGetGlobal name with
        | Some value -> Some (name, value)
        | None -> None)
    |> Map.ofList

let makeCtx (escaping: Set<string>) =
    { Locals = Set.empty
      Params = Set.empty
      KnownFunctions = Set.empty
      FunctionCaptures = Map.empty
      ObjectLayouts = Map.empty
      Functions = []
      FreshCounter = 0
      Shapes = ShapeRegistry()
      ICData = ICDataAllocator()
      EscapingFunctions = escaping
      ClosureLayouts = Map.empty
      ConstVars = Set.empty
      ClosureVars = Set.empty
      AsyncPromiseVar = None
      GeneratorStateVar = None
      InThisFunction = false
      InEscapingFunction = false
      Globals = getPreludeGlobals()
      BoxedVars = Map.empty
      ArrayVars = Set.empty
      StringArrayVars = Set.empty
      StringVars = Set.empty
      MapVars = Set.empty
      SetVars = Set.empty
      WeakMapVars = Set.empty
      WeakSetVars = Set.empty
      RegExpVars = Set.empty
      ThisFunctions = Set.empty
      ConstructorLayouts = Map.empty
      PrototypeValues = Map.empty
      ConstructorInstances = Map.empty
      ProtoThisMethods = Map.empty
      FunctionParamCounts = Map.empty
      RestParamFunctions = Map.empty
      LoopDepth = 0
      ForLoopIncr = None
      Labels = Map.empty
      FuncTableIndices = Map.empty
      GlobalVars = Set.empty
      DeclaredVars = Set.empty
      FuncRenames = Map.empty
      PrecomputedCaptures = Map.empty
      PreAllocatedClosures = Map.empty }

// ============================================================================
// Heap Object Tag Constants
// ============================================================================

// Match HeapTag values from Tagged.fs
module HeapTags =
    let HeapNumber = 0L  // boxed double
    let String = 1L      // string
    let Object = 2L      // object
    let Function = 3L    // function/closure
    let Array = 4L       // array
    let RegExp = 6L      // regexp

    /// Build a uniform 4-byte header: [tag:8][gc:8][slotCount:16]
    let mkHeader (tag: int64) (slotCount: int64) : int64 =
        tag ||| (slotCount <<< 16)

// ============================================================================
// Inlined Object Operations (always available, not user-exposed)
// These emit IR directly without going through the intrinsic mechanism
// ============================================================================

/// Emit IR for string allocation (bump pointer)
/// String layout: [tag:4][len:4][char0:1][char1:1]...
/// Returns: (resultExpr, prefixStmts) where result is tagged pointer
let emitStringAlloc (ctx: CompileCtx) (str: string) : HL.Expr * HL.Expr list =
    let ptrTmp = fresh ctx "strptr"
    let newPtrTmp = fresh ctx "newptr"
    let numChars = int64 str.Length
    // Size = 4 (uniform header) + numChars * 2, rounded up to 8-byte alignment
    let rawSize = 4L + numChars * 2L
    let size = (rawSize + 7L) &&& ~~~7L
    // Uniform header: [tag:8=1][gc:8=0][slotCount:16=numChars]
    let header = HeapTags.mkHeader HeapTags.String numChars

    // Build statements to allocate and initialize
    let allocStmts = [
        // Capture current alloc pointer
        HL.Set(ptrTmp, HL.AllocPtr)
        // Initialize uniform header (4 bytes at offset 0)
        HL.Set(fresh ctx "_", HL.Store(W32, HL.Var ptrTmp, HL.Const header))
        // Bump alloc pointer
        HL.Set(newPtrTmp, HL.AllocPtrSet(HL.Op(IAdd W64, [HL.Var ptrTmp; HL.Const size])))
    ]

    // Generate stores for each character (2 bytes each starting at offset 4)
    let charStmts =
        str.ToCharArray()
        |> Array.mapi (fun i ch ->
            let offset = 4L + int64 i * 2L
            HL.Set(fresh ctx "_", HL.Store(W16, HL.Op(IAdd W64, [HL.Var ptrTmp; HL.Const offset]), HL.Const (int64 (uint16 ch)))))
        |> Array.toList

    // Return offset from heap base (convert absolute address to offset)
    (HL.Op(ISub W64, [HL.Var ptrTmp; HL.HeapBase]), allocStmts @ charStmts)

/// Emit __obj_set_prop(globalThis, name, value) for a single variable.
/// Returns a list of HL.Expr statements to append after the variable's Set.
let emitGlobalVarSet (ctx: CompileCtx) (name: string) : HL.Expr list =
    let (nameStr, namePre) = emitStringAlloc ctx name
    let globalThisOff = NetRuntime.getGlobalThis()
    let tmp = fresh ctx "gs"
    namePre @ [HL.Set(tmp, HL.Builtin("obj_set_prop",
        [HL.Const globalThisOff; nameStr; HL.Var name]))]

/// Emit IR for heap number allocation (for floats and large integers)
/// HeapNumber layout: [header:4][value:8] = 12 bytes (padded to 16)
/// Returns: (resultExpr, prefixStmts) where result is tagged pointer
let emitHeapNumberAlloc (ctx: CompileCtx) (value: float) : HL.Expr * HL.Expr list =
    let ptrTmp = fresh ctx "numptr"
    let newPtrTmp = fresh ctx "newptr"
    // Size = 4 (header) + 8 (float) = 12, rounded to 16
    let size = 16L

    // Convert double to int64 bits
    let valueBits = System.BitConverter.DoubleToInt64Bits(value)

    // Uniform header: [tag:8=0][gc:8=0][slotCount:16=0]
    let header = HeapTags.mkHeader HeapTags.HeapNumber 0L

    let stmts = [
        // Capture current alloc pointer
        HL.Set(ptrTmp, HL.AllocPtr)
        // Initialize uniform header at offset 0 (W32)
        HL.Set(fresh ctx "_", HL.Store(W32, HL.Var ptrTmp, HL.Const header))
        // Store float value at offset 4 (as 64-bit integer bits)
        HL.Set(fresh ctx "_", HL.Store(W64, HL.Op(IAdd W64, [HL.Var ptrTmp; HL.Const 4L]), HL.Const valueBits))
        // Bump alloc pointer
        HL.Set(newPtrTmp, HL.AllocPtrSet(HL.Op(IAdd W64, [HL.Var ptrTmp; HL.Const size])))
    ]

    // Return offset from heap base (convert absolute address to offset)
    (HL.Op(ISub W64, [HL.Var ptrTmp; HL.HeapBase]), stmts)

/// Emit IR for promise allocation
/// Promise layout (uniform header):
/// [header:4][shapeId:4][state:4][value:4][continuation:4] = 24 bytes
/// State: 0=resolved, 1=pending, 2=rejected
/// Returns: (resultExpr, prefixStmts) where result is heap-relative offset
let emitPromiseAlloc (ctx: CompileCtx) : HL.Expr * HL.Expr list =
    let ptrTmp = fresh ctx "promptr"
    let newPtrTmp = fresh ctx "newptr"
    let size = 24L  // header(4) + shapeId(4) + state(4) + value(4) + continuation(4) + pad(4)
    let headerVal = 2L ||| (4L <<< 16)  // tag=2(Object), slotCount=4

    let stmts = [
        // Capture current alloc pointer
        HL.Set(ptrTmp, HL.AllocPtr)
        // Write header at offset 0
        HL.Set(fresh ctx "_", HL.Store(W32, HL.Var ptrTmp, HL.Const headerVal))
        // Write shapeId = 0 at offset 4
        HL.Set(fresh ctx "_", HL.Store(W32, HL.Op(IAdd W64, [HL.Var ptrTmp; HL.Const 4L]), HL.Const 0L))
        // Initialize State = 1 (pending) at offset 8
        HL.Set(fresh ctx "_", HL.Store(W32, HL.Op(IAdd W64, [HL.Var ptrTmp; HL.Const 8L]), HL.Const 1L))
        // Initialize Value = 0 at offset 12
        HL.Set(fresh ctx "_", HL.Store(W32, HL.Op(IAdd W64, [HL.Var ptrTmp; HL.Const 12L]), HL.Const 0L))
        // Initialize Continuation = 0 at offset 16
        HL.Set(fresh ctx "_", HL.Store(W32, HL.Op(IAdd W64, [HL.Var ptrTmp; HL.Const 16L]), HL.Const 0L))
        // Bump alloc pointer
        HL.Set(newPtrTmp, HL.AllocPtrSet(HL.Op(IAdd W64, [HL.Var ptrTmp; HL.Const size])))
    ]

    // Return offset from heap base (convert absolute address to offset)
    (HL.Op(ISub W64, [HL.Var ptrTmp; HL.HeapBase]), stmts)

/// Check if a number can be represented as a Smi (29-bit signed integer with 3-bit tag)
let canBeSmi (n: float) : bool =
    n = System.Math.Floor(n) &&
    n >= -268435456.0 &&  // -2^28
    n <= 268435455.0      // 2^28 - 1

// NOTE: wrapBoolean, unwrapBoolean, and emitStrictEq have been removed.
// With JsOp comparisons flowing through the pipeline, codegen returns tagged
// booleans (4=false, 5=true) and conditions compare against false (4).

/// Emit IR for object allocation (bump pointer)
/// Object layout: [shape:8][slot0:4][slot1:4]... (64-bit shape, 32-bit offset slots)
/// Uses AllocPtr/AllocPtrSet which map to R12 at codegen
/// Returns: (resultExpr, prefixStmts) where result is offset from heap base
let emitObjAlloc (ctx: CompileCtx) (numSlots: SlotIndex) (shapeId: int64) : HL.Expr * HL.Expr list =
    let ptrTmp = fresh ctx "ptr"
    let newPtrTmp = fresh ctx "newptr"
    let addrTmp = fresh ctx "saddr"
    // Size = 4 (header) + 4 (shapeId) + numSlots * 4, rounded up to 8-byte alignment
    // Always allocate at least 32 slots to match managed AllocObject and allow
    // properties to be added after creation without overflowing the backing store.
    let numSlots64 = max (int64 numSlots) 32L
    let rawSize = 8L + numSlots64 * 4L
    let size = (rawSize + 7L) &&& ~~~7L  // Round up to 8
    // slotCount = 1 + numSlots (shapeId is slot 0, properties are slots 1..numSlots)
    let header = HeapTags.mkHeader HeapTags.Object (1L + numSlots64)
    let stmts = [
        // Capture current alloc pointer (reads R12) - absolute address
        HL.Set(ptrTmp, HL.AllocPtr)
        // Store 4-byte uniform header at offset 0: [tag=2][gc=0][slotCount=1+numSlots]
        HL.Set(fresh ctx "_", HL.Store(W32, HL.Var ptrTmp, HL.Const header))
        // Store 4-byte shapeId at offset 4
        HL.Set(addrTmp, HL.Op(IAdd W64, [HL.Var ptrTmp; HL.Const 4L]))
        HL.Set(fresh ctx "_", HL.Store(W32, HL.Var addrTmp, HL.Const shapeId))
        // Bump alloc pointer for next allocation (writes R12)
        HL.Set(newPtrTmp, HL.AllocPtrSet(HL.Op(IAdd W64, [HL.Var ptrTmp; HL.Const size])))
    ]
    // Return offset from heap base (convert absolute address to offset)
    (HL.Op(ISub W64, [HL.Var ptrTmp; HL.HeapBase]), stmts)

/// Emit IR for object slot read (32-bit offset value)
/// obj: 32-bit offset from heap base, slotIdx: slot index
/// Values are 32-bit offsets stored directly in slots, no decompression needed
/// Returns: value from slot
let emitObjGet (ctx: CompileCtx) (objExpr: HL.Expr) (slotIdxExpr: HL.Expr) : HL.Expr * HL.Expr list =
    let ptrTmp = fresh ctx "ptr"
    let addrTmp = fresh ctx "addr"
    let resultTmp = fresh ctx "slotval"
    let stmts = [
        // Convert offset to absolute address: ptr = obj + heapBase
        HL.Set(ptrTmp, HL.Op(IAdd W64, [objExpr; HL.HeapBase]))
        // addr = ptr + 8 + slotIdx * 4 (8-byte header, 4-byte slots)
        HL.Set(addrTmp, HL.Op(IAdd W64, [HL.Var ptrTmp; HL.Op(IAdd W64, [HL.Const 8L; HL.Op(IMul W64, [slotIdxExpr; HL.Const 4L])])]))
        // Load 32-bit value (already an offset, no decompression needed)
        HL.Set(resultTmp, HL.Load(W32, HL.Var addrTmp))
    ]
    (HL.Var resultTmp, stmts)

/// Emit IR for object slot write (32-bit offset value)
/// obj: 32-bit offset from heap base, slotIdx: slot index, value: 32-bit offset value
/// Values are 32-bit offsets stored directly, no compression needed
/// Returns: the original value (for chaining)
let emitObjSet (ctx: CompileCtx) (objExpr: HL.Expr) (slotIdxExpr: HL.Expr) (valueExpr: HL.Expr) : HL.Expr * HL.Expr list =
    let ptrTmp = fresh ctx "ptr"
    let addrTmp = fresh ctx "addr"
    let valTmp = fresh ctx "val"
    let stmts = [
        HL.Set(valTmp, valueExpr)
        // Convert offset to absolute address: ptr = obj + heapBase
        HL.Set(ptrTmp, HL.Op(IAdd W64, [objExpr; HL.HeapBase]))
        // addr = ptr + 8 + slotIdx * 4 (8-byte header, 4-byte slots)
        HL.Set(addrTmp, HL.Op(IAdd W64, [HL.Var ptrTmp; HL.Op(IAdd W64, [HL.Const 8L; HL.Op(IMul W64, [slotIdxExpr; HL.Const 4L])])]))
        // Store 32-bit value directly (no compression needed)
        HL.Set(fresh ctx "_", HL.Store(W32, HL.Var addrTmp, HL.Var valTmp))
    ]
    (HL.Var valTmp, stmts)

/// Emit IR for generic indexed read: checks heap tag at runtime
/// For JsArrays (tag=4): elements at offset 4 + slotIdx*4
/// For Objects (tag=2): slots at offset 8 + slotIdx*4
let emitGenericIndexGet (ctx: CompileCtx) (arrExpr: HL.Expr) (slotIdxExpr: HL.Expr) : HL.Expr * HL.Expr list =
    let ptrTmp = fresh ctx "ptr"
    let tagTmp = fresh ctx "htag"
    let resultTmp = fresh ctx "ixval"
    let addrTmp = fresh ctx "iaddr"
    let stmts = [
        HL.Set(ptrTmp, HL.Op(IAdd W64, [arrExpr; HL.HeapBase]))
        HL.Set(tagTmp, HL.Load(W8, HL.Var ptrTmp))
        // Branchless: base offset is 4 for arrays (tag=4), 8 for objects (tag!=4)
        HL.Set(addrTmp, HL.Op(IAdd W64, [HL.Var ptrTmp;
            HL.Op(IAdd W64, [
                HL.Op(IAdd W64, [HL.Const 4L; HL.Op(IMul W64, [HL.Op(ICmp(W64, Ne), [HL.Var tagTmp; HL.Const 4L]); HL.Const 4L])]);
                HL.Op(IMul W64, [slotIdxExpr; HL.Const 4L])])]))
        HL.Set(resultTmp, HL.Load(W32, HL.Var addrTmp))
    ]
    (HL.Var resultTmp, stmts)

/// Emit IR for generic indexed write: checks heap tag at runtime
let emitGenericIndexSet (ctx: CompileCtx) (arrExpr: HL.Expr) (slotIdxExpr: HL.Expr) (valueExpr: HL.Expr) : HL.Expr * HL.Expr list =
    let ptrTmp = fresh ctx "ptr"
    let tagTmp = fresh ctx "htag"
    let valTmp = fresh ctx "val"
    let addrTmp = fresh ctx "iaddr"
    let stmts = [
        HL.Set(valTmp, valueExpr)
        HL.Set(ptrTmp, HL.Op(IAdd W64, [arrExpr; HL.HeapBase]))
        HL.Set(tagTmp, HL.Load(W8, HL.Var ptrTmp))
        // Branchless: base offset is 4 for arrays (tag=4), 8 for objects (tag!=4)
        // isObj = (tag != 4) → 0 or 1; baseOff = 4 + isObj * 4
        HL.Set(addrTmp, HL.Op(IAdd W64, [HL.Var ptrTmp;
            HL.Op(IAdd W64, [
                HL.Op(IAdd W64, [HL.Const 4L; HL.Op(IMul W64, [HL.Op(ICmp(W64, Ne), [HL.Var tagTmp; HL.Const 4L]); HL.Const 4L])]);
                HL.Op(IMul W64, [slotIdxExpr; HL.Const 4L])])]))
        HL.Set(fresh ctx "_", HL.Store(W32, HL.Var addrTmp, HL.Var valTmp))
    ]
    (HL.Var valTmp, stmts)

/// Get next available slot index for a layout (handles non-contiguous slot assignments)
let nextSlot (layout: Map<string, int>) =
    if layout.IsEmpty then 0
    else (layout |> Map.toSeq |> Seq.map snd |> Seq.max) + 1

// ============================================================================
// Closure Object Operations
// ============================================================================

/// Emit IR for closure allocation (bump pointer)
/// Emit prologue code to build a rest array from frame args.
/// skipCount: number of frame args to skip (non-rest params excluding __this).
/// __this is NOT counted because it comes from the this slot, not from frame args.
/// For escaping functions, __closure IS a frame arg and must be counted.
/// Returns HL statements that initialize restVarName to the rest array.
let emitRestParamPrologue (ctx: CompileCtx) (restVarName: string) (skipCount: int) : HL.Expr list =
    let rawArgc = fresh ctx "rawArgc"
    let argsBase = fresh ctx "argsBase"
    let smiUserArgc = fresh ctx "smiUserArgc"
    let byteOff = fresh ctx "byteOff"
    let smiIdx = fresh ctx "smiIdx"
    let argVal = fresh ctx "argVal"
    let smiMaxOff = fresh ctx "smiMaxOff"
    let smiSkipDelta = int64 (skipCount * 8)
    let byteOffStart = int64 (skipCount * 8)
    let prologue = [
        HL.Set(rawArgc, HL.Builtin("js_arg_count", []))
        HL.Set(argsBase, HL.Builtin("js_args_base", []))
        HL.Set(smiMaxOff, HL.Op(IOr W64, [HL.Op(IShl W64, [HL.Var rawArgc; HL.Const 3L]); HL.Const 1L]))
        HL.Set(smiUserArgc, if smiSkipDelta > 0L then HL.Op(ISub W64, [HL.Var smiMaxOff; HL.Const smiSkipDelta]) else HL.Var smiMaxOff)
        HL.Set(restVarName, HL.Builtin("arr_alloc", [HL.Var smiUserArgc]))
        HL.Set(byteOff, HL.Const byteOffStart)
        HL.Set(smiIdx, HL.Const 1L)
    ]
    let loopBody = HL.seqList [
        HL.Set(argVal, HL.Load(W64, HL.Op(IAdd W64, [HL.Var argsBase; HL.Var byteOff])))
        HL.Set(fresh ctx "_", HL.Builtin("arr_set", [HL.Var restVarName; HL.Var smiIdx; HL.Var argVal]))
        HL.Set(byteOff, HL.Op(IAdd W64, [HL.Var byteOff; HL.Const 8L]))
        HL.Set(smiIdx, HL.Op(IAdd W64, [HL.Var smiIdx; HL.Const 8L]))
    ]
    let loopCond = HL.JsOp(JsLt, [HL.Var smiIdx; HL.Var smiUserArgc])
    ctx.ArrayVars <- Set.add restVarName ctx.ArrayVars
    prologue @ [HL.While(loopCond, loopBody)]

/// Closure layout: [header:4][funcIdx:4][companion:4][cap0:4][cap1:4]...
/// header: tag=3 (Function), slotCount = 2 + numCaptures
/// funcIdx is an SMI function-table index (stored at offset 4)
/// companion is a heap offset to a companion object for function properties (offset 8), initially undefined (3)
/// Returns: (resultExpr, prefixStmts) where result is offset from heap base
let emitClosureAlloc (ctx: CompileCtx) (numCaptures: int) : HL.Expr * HL.Expr list =
    let ptrTmp = fresh ctx "closptr"
    let newPtrTmp = fresh ctx "newptr"
    let slotCount = 2L + int64 numCaptures  // funcIdx + companion + captures
    // Size = 4 (header) + slotCount * 4, rounded up to 8
    let rawSize = 4L + slotCount * 4L
    let size = (rawSize + 7L) &&& ~~~7L
    let header = HeapTags.mkHeader HeapTags.Function slotCount
    let stmts = [
        HL.Set(ptrTmp, HL.AllocPtr)
        // Write uniform 4-byte header at offset 0
        HL.Set(fresh ctx "_", HL.Store(W32, HL.Var ptrTmp, HL.Const header))
        // Bump alloc pointer
        HL.Set(newPtrTmp, HL.AllocPtrSet(HL.Op(IAdd W64, [HL.Var ptrTmp; HL.Const size])))
    ]
    // Return offset from heap base (convert absolute address to offset)
    (HL.Op(ISub W64, [HL.Var ptrTmp; HL.HeapBase]), stmts)

/// Get or allocate a FuncTable index for a function name.
/// Returns an SMI-encoded index constant.
let getFuncTableSmi (ctx: CompileCtx) (funcName: string) : int64 =
    let idx =
        match Map.tryFind funcName ctx.FuncTableIndices with
        | Some i -> i
        | None ->
            let i = Js.Runtime.FuncTable.allocSlot()
            ctx.FuncTableIndices <- Map.add funcName i ctx.FuncTableIndices
            i
    // SMI encode: (idx << 3) | 1
    (int64 idx <<< 3) ||| 1L

/// Emit IR to set closure function index (SMI at offset 4, 32-bit)
/// funcName is the function label — used to allocate a FuncTable slot.
/// The actual address is patched after JIT.
let emitClosureSetFunc (ctx: CompileCtx) (closureExpr: HL.Expr) (funcName: string) : HL.Expr list =
    let smiIdx = getFuncTableSmi ctx funcName
    let lengthValue =
        match Map.tryFind funcName ctx.FunctionParamCounts with
        | Some arity -> (int64 arity <<< 3) ||| 1L
        | None -> SpecialValues.undefinedValue()
    let ptrTmp = fresh ctx "cptr"
    let addrTmp = fresh ctx "faddr"
    let compTmp = fresh ctx "ccomp"
    [
        // Convert closure offset to absolute address
        HL.Set(ptrTmp, HL.Op(IAdd W64, [closureExpr; HL.HeapBase]))
        HL.Set(addrTmp, HL.Op(IAdd W64, [HL.Var ptrTmp; HL.Const 4L]))
        // Store SMI funcIdx at offset 4 (32-bit constant)
        HL.Set(fresh ctx "_", HL.Store(W32, HL.Var addrTmp, HL.Const smiIdx))
        // Initialize companion slot with Smi arity for function.length.
        // setprop on a function promotes this slot to a companion object.
        HL.Set(compTmp, HL.Op(IAdd W64, [HL.Var ptrTmp; HL.Const 8L]))
        HL.Set(fresh ctx "_", HL.Store(W32, HL.Var compTmp, HL.Const lengthValue))
    ]

/// Emit IR to set closure captured variable (captures start at offset 12)
let emitClosureSetCapture (ctx: CompileCtx) (closureExpr: HL.Expr) (captureIdx: int) (valueExpr: HL.Expr) : HL.Expr list =
    let ptrTmp = fresh ctx "cptr"
    let addrTmp = fresh ctx "caddr"
    let valTmp = fresh ctx "cval"
    let offset = 12L + (int64 captureIdx) * 4L
    [
        HL.Set(valTmp, valueExpr)
        // Convert offset to absolute address
        HL.Set(ptrTmp, HL.Op(IAdd W64, [closureExpr; HL.HeapBase]))
        HL.Set(addrTmp, HL.Op(IAdd W64, [HL.Var ptrTmp; HL.Const offset]))
        // Store 32-bit value directly (no compression needed)
        HL.Set(fresh ctx "_", HL.Store(W32, HL.Var addrTmp, HL.Var valTmp))
    ]

/// Emit IR to get closure function pointer (load SMI funcIdx at offset 4, lookup in FuncTable)
/// Resolve a value to a callable: if it's an object (tag 2), look up __call__
/// and overwrite closureVar with the resulting function closure.
/// This allows objects like Array and Object to be callable via __call__ convention.
let emitResolveCallable (ctx: CompileCtx) (closureVar: string) : HL.Expr list =
    let absPtrTmp = fresh ctx "rcAbs"
    let tagTmp = fresh ctx "rcTag"
    let callTmp = fresh ctx "rcCall"
    let propHash = Builtins.hashPropertyName "__call__"
    let emptyShape = ctx.Shapes.GetOrCreate(Map.empty)
    let icAddr = ctx.ICData.Allocate(emptyShape.Id, 0)
    [
        // Load heap tag byte (low byte of the 32-bit header at offset 0)
        HL.Set(absPtrTmp, HL.Op(IAdd W64, [HL.Var closureVar; HL.HeapBase]))
        HL.Set(tagTmp, HL.Op(IAnd W64, [HL.Load(W32, HL.Var absPtrTmp); HL.Const 0xFFL]))
        // If tag == 2 (object), resolve __call__ via IC; otherwise already a function
        HL.If(HL.Op(ICmp(W64, Eq), [HL.Var tagTmp; HL.Const 2L]),
            HL.seqList [
                HL.Set(callTmp, HL.ICGet(HL.Var closureVar, propHash, int64 icAddr))
                HL.Set(closureVar, HL.Var callTmp)
            ],
            HL.seqList [])
    ]

let emitClosureGetFunc (ctx: CompileCtx) (closureExpr: HL.Expr) : HL.Expr * HL.Expr list =
    let ptrTmp = fresh ctx "cptr"
    let addrTmp = fresh ctx "faddr"
    let smiTmp = fresh ctx "smi"
    let idxTmp = fresh ctx "fidx"
    let ftAddrTmp = fresh ctx "ftaddr"
    let resultTmp = fresh ctx "funcptr"
    let funcTableBase = int64 (Js.Runtime.FuncTable.baseAddress())
    let stmts = [
        // Convert closure offset to absolute address
        HL.Set(ptrTmp, HL.Op(IAdd W64, [closureExpr; HL.HeapBase]))
        HL.Set(addrTmp, HL.Op(IAdd W64, [HL.Var ptrTmp; HL.Const 4L]))
        // Load 32-bit SMI funcIdx
        HL.Set(smiTmp, HL.Load(W32, HL.Var addrTmp))
        // Decode SMI: idx = smi >> 3 (arithmetic shift), then multiply by 8 for byte offset
        // (smi >> 3) * 8 = smi & ~7 (clear low 3 bits) — equivalent and simpler
        HL.Set(idxTmp, HL.Op(IAnd W64, [HL.Var smiTmp; HL.Const ~~~7L]))
        // funcTableBase + idx*8 → load W64
        HL.Set(ftAddrTmp, HL.Op(IAdd W64, [HL.Const funcTableBase; HL.Var idxTmp]))
        // Load 64-bit code address from func table
        HL.Set(resultTmp, HL.Load(W64, HL.Var ftAddrTmp))
    ]
    (HL.Var resultTmp, stmts)

/// Emit IR to get closure captured variable (captures start at offset 12)
let emitClosureGetCapture (ctx: CompileCtx) (closureExpr: HL.Expr) (captureIdx: int) : HL.Expr * HL.Expr list =
    let ptrTmp = fresh ctx "cptr"
    let addrTmp = fresh ctx "caddr"
    let resultTmp = fresh ctx "capval"
    let offset = 12L + (int64 captureIdx) * 4L
    let stmts = [
        // Convert offset to absolute address
        HL.Set(ptrTmp, HL.Op(IAdd W64, [closureExpr; HL.HeapBase]))
        HL.Set(addrTmp, HL.Op(IAdd W64, [HL.Var ptrTmp; HL.Const offset]))
        // Load 32-bit value (already an offset, no decompression needed)
        HL.Set(resultTmp, HL.Load(W32, HL.Var addrTmp))
    ]
    (HL.Var resultTmp, stmts)

// ============================================================================
// Mutable Capture Analysis
// ============================================================================

/// Find all variables that are assigned in an expression
let rec private assignedVarsExpr (expr: Expr) : Set<string> =
    match expr with
    | ENumber _ | EBool _ | ENull | EUndefined | EString _ | EThis -> Set.empty
    | EVar _ -> Set.empty
    | EBinary(_, left, right) -> Set.union (assignedVarsExpr left) (assignedVarsExpr right)
    | EUnary(op, EVar name) when (match op with PreInc | PostInc | PreDec | PostDec -> true | _ -> false) ->
        Set.singleton name
    | EUnary(_, operand) -> assignedVarsExpr operand
    | ECall(callee, args) ->
        let calleeVars = assignedVarsExpr callee
        let argVars = args |> List.map assignedVarsExpr |> Set.unionMany
        Set.union calleeVars argVars
    | EProperty(obj, _) -> assignedVarsExpr obj
    | EAssign(EVar name, value) -> Set.add name (assignedVarsExpr value)
    | EAssign(target, value) -> Set.union (assignedVarsExpr target) (assignedVarsExpr value)
    | ECompoundAssign(_, EVar name, value) -> Set.add name (assignedVarsExpr value)
    | ECompoundAssign(_, target, value) -> Set.union (assignedVarsExpr target) (assignedVarsExpr value)
    | ETernary(cond, thenE, elseE) ->
        Set.unionMany [assignedVarsExpr cond; assignedVarsExpr thenE; assignedVarsExpr elseE]
    | EIndex(arr, idx) -> Set.union (assignedVarsExpr arr) (assignedVarsExpr idx)
    | EObject props -> props |> List.map (fun (k, v) ->
        let kVars = match k with PropExpr e -> assignedVarsExpr e | PropName _ | PropSpread -> Set.empty
        Set.union kVars (assignedVarsExpr v)) |> Set.unionMany
    | EArray elems -> elems |> List.map assignedVarsExpr |> Set.unionMany
    | ENew(ctor, args) ->
        Set.union (assignedVarsExpr ctor) (args |> List.map assignedVarsExpr |> Set.unionMany)
    | EFunction(_, _, body) -> assignedVarsStmts body
    | EAwait expr -> assignedVarsExpr expr
    | EAsyncFunction(_, _, body) -> assignedVarsStmts body
    | EYield expr -> assignedVarsExpr expr
    | EYieldStar expr -> assignedVarsExpr expr
    | EGeneratorFunction(_, _, body) -> assignedVarsStmts body
    | ETemplateLiteral(_, exprs) -> exprs |> List.map assignedVarsExpr |> Set.unionMany
    | ESpread e -> assignedVarsExpr e
    | EComma exprs -> exprs |> List.map assignedVarsExpr |> Set.unionMany
    | ERegex _ -> Set.empty
    | EBuiltinCall(_, args) -> args |> List.map assignedVarsExpr |> Set.unionMany

/// Find all variables that are assigned in a list of statements
and private assignedVarsStmt (stmt: Stmt) : Set<string> =
    match stmt with
    | SVar(_, Some expr) | SLet(_, Some expr) -> assignedVarsExpr expr
    | SVar(_, None) | SLet(_, None) -> Set.empty
    | SConst(_, expr) -> assignedVarsExpr expr
    | SExpr expr -> assignedVarsExpr expr
    | SBlock stmts -> assignedVarsStmts stmts
    | SIf(cond, thenBr, elseBr) ->
        let condVars = assignedVarsExpr cond
        let thenVars = assignedVarsStmt thenBr
        let elseVars = match elseBr with Some s -> assignedVarsStmt s | None -> Set.empty
        Set.unionMany [condVars; thenVars; elseVars]
    | SWhile(cond, body) -> Set.union (assignedVarsExpr cond) (assignedVarsStmt body)
    | SDoWhile(body, cond) -> Set.union (assignedVarsStmt body) (assignedVarsExpr cond)
    | SFor(init, cond, incr, body) ->
        let initVars = match init with Some s -> assignedVarsStmt s | None -> Set.empty
        let condVars = match cond with Some e -> assignedVarsExpr e | None -> Set.empty
        let incrVars = match incr with Some e -> assignedVarsExpr e | None -> Set.empty
        Set.unionMany [initVars; condVars; incrVars; assignedVarsStmt body]
    | SReturn (Some expr) -> assignedVarsExpr expr
    | SReturn None -> Set.empty
    | SFunction(_, _, body) -> assignedVarsStmts body
    | SAsyncFunction(_, _, body) -> assignedVarsStmts body
    | SGeneratorFunction(_, _, body) -> assignedVarsStmts body
    | SBreak _ | SContinue _ | SEmpty -> Set.empty
    | SLabel(_, inner) -> assignedVarsStmt inner
    | SForIn(_, obj, body) -> Set.union (assignedVarsExpr obj) (assignedVarsStmt body)
    | SForOf(_, iter, body) -> Set.union (assignedVarsExpr iter) (assignedVarsStmt body)
    | SThrow expr -> assignedVarsExpr expr
    | STry(tryBody, _, catchBody, finallyBody) ->
        let tryVars = assignedVarsStmts tryBody
        let catchVars = assignedVarsStmts catchBody
        let finallyVars = match finallyBody with Some stmts -> assignedVarsStmts stmts | None -> Set.empty
        Set.unionMany [tryVars; catchVars; finallyVars]
    | SSwitch(expr, cases) ->
        let exprVars = assignedVarsExpr expr
        let caseVars = cases |> List.map (fun c -> assignedVarsStmts c.Body) |> Set.unionMany
        Set.union exprVars caseVars

and private assignedVarsStmts (stmts: Stmt list) : Set<string> =
    stmts |> List.map assignedVarsStmt |> Set.unionMany

// ============================================================================
// JS AST to Expr/Expr
// ============================================================================

/// Check if an expression is known to produce a string value at compile time
let isStringExpr (ctx: CompileCtx) (expr: Expr) =
    match expr with
    | EString _ -> true
    | EVar k -> Set.contains k ctx.StringVars
    | EIndex(EVar arr, _) -> Set.contains arr ctx.StringArrayVars
    | _ -> false

/// Resolve a variable name through FuncRenames (for direct HL.Var/HL.Set usage).
/// Use this when a handler bypasses compileExpr for EVar and constructs HL.Var directly.
let private resolveVarName (ctx: CompileCtx) (name: string) =
    let isShadowed = Set.contains name ctx.Params || Set.contains name ctx.Locals
    if isShadowed then name
    else
        match Map.tryFind name ctx.BoxedVars with
        | Some _ -> name  // boxed vars handled separately via box pointer
        | None ->
            match Map.tryFind name ctx.FuncRenames with
            | Some renamed -> renamed
            | None -> name

/// Returns true when compileExpr can resolve `name` directly as a lexical or global value.
let private canResolveVarName (ctx: CompileCtx) (name: string) =
    Set.contains name ctx.DeclaredVars
    || Map.containsKey name ctx.BoxedVars
    || Map.containsKey name ctx.Globals

/// Check if an AST expression produces a tagged boolean (4=false, 5=true)
/// Used to determine if a condition needs !! wrapping for correct truthiness
let private isBooleanExpr (expr: Expr) =
    match expr with
    | EBinary(op, _, _) ->
        match op with
        | BinOp.Lt | BinOp.Gt | BinOp.Le | BinOp.Ge
        | BinOp.Eq | BinOp.Ne | BinOp.StrictEq | BinOp.StrictNe
        | BinOp.In | BinOp.InstanceOf -> true
        | _ -> false
    | EUnary(UnaryOp.Not, _) -> true
    | EBool _ -> true
    | _ -> false

/// Wrap a condition expression with !! (double-not) to ensure proper JS truthiness
/// The codegen If check uses `or 4; cmp 4` which only catches false(4) and untagged-false(0).
/// Raw values like Smi(0)=1, null=2, undefined=3 need conversion via !!.
let private ensureBoolCond (condExpr: Expr) (c: HL.Expr) =
    if isBooleanExpr condExpr then c
    else HL.Builtin("js_not", [HL.Builtin("js_not", [c])])

/// Compile JS expression to Expr
/// Returns (expr, prefix_stmts) where prefix_stmts are statements that must execute before
let rec compileExpr (ctx: CompileCtx) (expr: Expr) : HL.Expr * HL.Expr list =
    match expr with
    | ENumber n ->
        // Check if it can be represented as Smi (29-bit signed integer with 3-bit tag)
        if canBeSmi n then
            // Convert to Smi representation: (n << 3) | 1 (tag = 001)
            let smi = (int64 n <<< 3) ||| Js.Value.Tagged.Tag.Smi
            (HL.Const smi, [])
        else
            // Allocate HeapNumber for float or large integer
            emitHeapNumberAlloc ctx n

    | EBool true -> (HL.Const(SpecialValues.trueValue()), [])
    | EBool false -> (HL.Const(SpecialValues.falseValue()), [])
    | ENull -> (HL.Const(SpecialValues.nullValue()), [])
    | EUndefined -> (HL.Const(SpecialValues.undefinedValue()), [])

    | EString str ->
        // Allocate string on heap with [tag:4][len:4][chars...]
        emitStringAlloc ctx str

    | EVar name ->
        // Check if it's a global from prelude (Array, Math, Promise, etc.)
        match Map.tryFind name ctx.Globals with
        | Some value ->
            // Global found - value is already a tagged 32-bit heap offset (stored as int64)
            (HL.Const value, [])
        | None ->
            // Check if variable is boxed (mutable capture)
            match Map.tryFind name ctx.BoxedVars with
            | Some boxVar ->
                // Load value through box pointer (boxVar is offset, convert to absolute)
                let valTmp = fresh ctx "boxval"
                let boxAddr = HL.Op(IAdd W64, [HL.Var boxVar; HL.HeapBase])
                (HL.Var valTmp, [HL.Set(valTmp, HL.Load(W64, boxAddr))])
            | None ->
                if Set.contains name ctx.DeclaredVars then
                    // Regular declared variable — apply FuncRenames for value-position references
                    // (calls are handled by ECall, but passing a function as a value needs renaming too)
                    let isShadowed = Set.contains name ctx.Params || Set.contains name ctx.Locals
                    let resolvedName =
                        if isShadowed then name
                        else
                            match Map.tryFind name ctx.FuncRenames with
                            | Some uniqueName -> uniqueName
                            | None -> name
                    (HL.Var resolvedName, [])
                else
                    // Free variable: read from globalThis via IC
                    let propHash = Builtins.hashPropertyName name
                    let emptyShape = ctx.Shapes.GetOrCreate(Map.empty)
                    let icAddr = ctx.ICData.Allocate(emptyShape.Id, 0)
                    let globalThisOff = NetRuntime.getGlobalThis()
                    let objTmp = fresh ctx "gobj"
                    (HL.ICGet(HL.Var objTmp, propHash, int64 icAddr), [HL.Set(objTmp, HL.Const globalThisOff)])

    | EBinary(BinOp.Add, left, right)
        when (let rec isStr = function
                | EString _ -> true
                | EVar v -> Set.contains v ctx.StringVars
                | EBinary(BinOp.Add, l, r) -> isStr l || isStr r
                | ECall(EProperty(_, "toString"), _) -> true
                | ECall(EProperty(_, "join"), _) -> true
                | _ -> false
             isStr left || isStr right) ->
        // String concatenation — convert non-string side to string first
        let rec isStrExpr = function
            | EString _ -> true
            | EVar v -> Set.contains v ctx.StringVars
            | EBinary(BinOp.Add, l, r) -> isStrExpr l || isStrExpr r
            | ECall(EProperty(_, "toString"), _) -> true
            | ECall(EProperty(_, "join"), _) -> true
            | _ -> false
        let isLeftString = isStrExpr left
        let isRightString = isStrExpr right
        let (l, lPre) = compileExpr ctx left
        let (r, rPre) = compileExpr ctx right
        let lTmp = fresh ctx "concatL"
        let rTmp = fresh ctx "concatR"
        // Convert non-string operands to strings
        let toStringStmts = ResizeArray<HL.Expr>()
        let lStrTmp =
            if isLeftString then
                toStringStmts.Add(HL.Set(lTmp, l))
                HL.Var lTmp
            else
                let strTmp = fresh ctx "toStr"
                let tag = HL.Op(IAnd W64, [HL.Var lTmp; HL.Const 7L])
                let isSmi = HL.Op(ICmp(W64, Eq), [tag; HL.Const Js.Value.Tagged.Tag.Smi])
                toStringStmts.Add(HL.Set(lTmp, l))
                toStringStmts.Add(HL.Set(strTmp,
                    HL.If(isSmi,
                        HL.Builtin("smi_to_string", [HL.Var lTmp]),
                        HL.Builtin("to_string", [HL.Var lTmp]))))
                ctx.StringVars <- Set.add strTmp ctx.StringVars
                HL.Var strTmp
        let rStrTmp =
            if isRightString then
                toStringStmts.Add(HL.Set(rTmp, r))
                HL.Var rTmp
            else
                let strTmp = fresh ctx "toStr"
                let tag = HL.Op(IAnd W64, [HL.Var rTmp; HL.Const 7L])
                let isSmi = HL.Op(ICmp(W64, Eq), [tag; HL.Const Js.Value.Tagged.Tag.Smi])
                toStringStmts.Add(HL.Set(rTmp, r))
                toStringStmts.Add(HL.Set(strTmp,
                    HL.If(isSmi,
                        HL.Builtin("smi_to_string", [HL.Var rTmp]),
                        HL.Builtin("to_string", [HL.Var rTmp]))))
                ctx.StringVars <- Set.add strTmp ctx.StringVars
                HL.Var strTmp
        let resultExpr = HL.Builtin("str_concat", [lStrTmp; rStrTmp])
        let resultTmp = fresh ctx "concatResult"
        ctx.StringVars <- Set.add resultTmp ctx.StringVars
        (HL.Var resultTmp, lPre @ rPre @ (toStringStmts |> Seq.toList) @ [HL.Set(resultTmp, resultExpr)])

    | EBinary((BinOp.StrictEq | BinOp.Eq) as op, EUnary(UnaryOp.TypeOf, operand), EString typeName)
    | EBinary((BinOp.StrictEq | BinOp.Eq) as op, EString typeName, EUnary(UnaryOp.TypeOf, operand)) ->
        // typeof x === "string" -> compare typeof Smi result directly
        let typeCode =
            match typeName with
            | "undefined" -> 1L  // (0 << 3) | 1
            | "boolean"   -> 9L  // (1 << 3) | 1
            | "number"    -> 17L // (2 << 3) | 1
            | "string"    -> 25L // (3 << 3) | 1
            | "object"    -> 33L // (4 << 3) | 1
            | "function"  -> 41L // (5 << 3) | 1
            | "symbol"    -> 49L // (6 << 3) | 1
            | _ -> -1L
        let (e, pre) = compileTypeofToCode ctx operand
        let cmpResult = HL.Op(ICmp(W64, Eq), [e; HL.Const typeCode])
        let toBool = HL.Op(IAdd W64, [cmpResult; HL.Const 4L])
        (toBool, pre)

    | EBinary((BinOp.StrictNe | BinOp.Ne), EUnary(UnaryOp.TypeOf, operand), EString typeName)
    | EBinary((BinOp.StrictNe | BinOp.Ne), EString typeName, EUnary(UnaryOp.TypeOf, operand)) ->
        let typeCode =
            match typeName with
            | "undefined" -> 1L
            | "boolean"   -> 9L
            | "number"    -> 17L
            | "string"    -> 25L
            | "object"    -> 33L
            | "function"  -> 41L
            | "symbol"    -> 49L
            | _ -> -1L
        let (e, pre) = compileTypeofToCode ctx operand
        let cmpResult = HL.Op(ICmp(W64, Ne), [e; HL.Const typeCode])
        let toBool = HL.Op(IAdd W64, [cmpResult; HL.Const 4L])
        (toBool, pre)

    // Strict string equality: when one side is a known string, check type first
    | EBinary((BinOp.StrictEq | BinOp.StrictNe) as op, left, right)
        when (match left with EString _ -> true | EVar v -> Set.contains v ctx.StringVars | _ -> false) ||
             (match right with EString _ -> true | EVar v -> Set.contains v ctx.StringVars | _ -> false) ->
        let leftIsStr = isStringExpr ctx left
        let rightIsStr = isStringExpr ctx right
        let (l, lPre) = compileExpr ctx left
        let (r, rPre) = compileExpr ctx right
        let lTmp = fresh ctx "eqL"
        let rTmp = fresh ctx "eqR"
        let resultTmp = fresh ctx "eqRes"

        if leftIsStr && rightIsStr then
            // Both sides known to be strings — just call str_eq directly
            let eqResult = HL.Builtin("str_eq", [HL.Var lTmp; HL.Var rTmp])
            match op with
            | BinOp.StrictNe ->
                let eqTmp = fresh ctx "eqTmp"
                let flipped = HL.Op(IXor W64, [HL.Var eqTmp; HL.Const 1L])
                (flipped, lPre @ rPre @ [HL.Set(lTmp, l); HL.Set(rTmp, r); HL.Set(eqTmp, eqResult)])
            | _ ->
                (eqResult, lPre @ rPre @ [HL.Set(lTmp, l); HL.Set(rTmp, r)])
        else
            // One side is known string, other is unknown — check type at runtime
            // For strict eq/ne, different types always return false/true
            let unknownTmp = if leftIsStr then rTmp else lTmp
            // Check: tag bits = 0 (heap ptr), non-null, heap byte = 1 (string)
            let tagBits = HL.Op(IAnd W64, [HL.Var unknownTmp; HL.Const 7L])
            let isHeap = HL.Op(IAnd W64, [
                HL.Op(ICmp(W64, Eq), [tagBits; HL.Const 0L]);
                HL.Op(ICmp(W64, Ne), [HL.Var unknownTmp; HL.Const 0L])])
            let isHeapTmp = fresh ctx "eqIsHeap"
            let heapTag = HL.Load(W8, HL.Op(IAdd W64, [HL.Var unknownTmp; HL.HeapBase]))
            let isStrTag = HL.Op(ICmp(W64, Eq), [heapTag; HL.Const 1L])
            let isStrTmp = fresh ctx "eqIsStr"
            let bothStrTmp = fresh ctx "eqBothStr"
            let bothStr = HL.Op(IAnd W64, [HL.Var isHeapTmp; HL.Var isStrTmp])
            let eqCall = HL.Builtin("str_eq", [HL.Var lTmp; HL.Var rTmp])
            let falseVal = HL.Const(SpecialValues.falseValue())
            let trueVal = HL.Const(SpecialValues.trueValue())
            let mismatchResult = match op with BinOp.StrictNe -> trueVal | _ -> falseVal
            let matchResult =
                match op with
                | BinOp.StrictNe ->
                    let eqTmp = fresh ctx "eqFlip"
                    HL.Seq(HL.Set(eqTmp, eqCall), HL.Set(resultTmp, HL.Op(IXor W64, [HL.Var eqTmp; HL.Const 1L])))
                | _ ->
                    HL.Set(resultTmp, eqCall)
            let typeCheck = HL.If(HL.Var bothStrTmp, matchResult, HL.Set(resultTmp, mismatchResult))
            let stmts = lPre @ rPre @
                        [HL.Set(lTmp, l); HL.Set(rTmp, r)
                         HL.Set(isHeapTmp, isHeap)
                         HL.If(HL.Var isHeapTmp,
                             HL.Set(isStrTmp, isStrTag),
                             HL.Set(isStrTmp, HL.Const 0L))
                         HL.Set(bothStrTmp, bothStr)
                         typeCheck]
            (HL.Var resultTmp, stmts)

    // Loose string equality (==, !=): only safe when BOTH sides are known strings
    | EBinary((BinOp.Eq | BinOp.Ne) as op, left, right)
        when (match left with EString _ -> true | EVar v -> Set.contains v ctx.StringVars | _ -> false) &&
             (match right with EString _ -> true | EVar v -> Set.contains v ctx.StringVars | _ -> false) ->
        let (l, lPre) = compileExpr ctx left
        let (r, rPre) = compileExpr ctx right
        let lTmp = fresh ctx "eqL"
        let rTmp = fresh ctx "eqR"
        let eqResult = HL.Builtin("str_eq", [HL.Var lTmp; HL.Var rTmp])
        match op with
        | BinOp.Ne ->
            let eqTmp = fresh ctx "eqTmp"
            let flipped = HL.Op(IXor W64, [HL.Var eqTmp; HL.Const 1L])
            (flipped, lPre @ rPre @ [HL.Set(lTmp, l); HL.Set(rTmp, r); HL.Set(eqTmp, eqResult)])
        | _ ->
            (eqResult, lPre @ rPre @ [HL.Set(lTmp, l); HL.Set(rTmp, r)])

    // Short-circuit logical operators: right side evaluated only when needed
    | EBinary(BinOp.And, left, right) ->
        // a && b → if (a >= 5) then b else a
        let (l, lPre) = compileExpr ctx left
        let lTmp = fresh ctx "andL"
        let resultTmp = fresh ctx "andR"
        let isTruthyTmp = fresh ctx "andT"
        let isTruthy = HL.Op(ICmp(W64, Ge), [HL.Var lTmp; HL.Const 5L])
        let (r, rPre) = compileExpr ctx right
        let ifExpr = HL.If(HL.Var isTruthyTmp,
            HL.seqList(rPre @ [HL.Set(resultTmp, r)]),
            HL.Set(resultTmp, HL.Var lTmp))
        (HL.Var resultTmp, lPre @ [HL.Set(lTmp, l); HL.Set(isTruthyTmp, isTruthy); ifExpr])

    | EBinary(BinOp.Or, left, right) ->
        // a || b → if (a >= 5) then a else b
        let (l, lPre) = compileExpr ctx left
        let lTmp = fresh ctx "orL"
        let resultTmp = fresh ctx "orR"
        let isTruthyTmp = fresh ctx "orT"
        let isTruthy = HL.Op(ICmp(W64, Ge), [HL.Var lTmp; HL.Const 5L])
        let (r, rPre) = compileExpr ctx right
        let ifExpr = HL.If(HL.Var isTruthyTmp,
            HL.Set(resultTmp, HL.Var lTmp),
            HL.seqList(rPre @ [HL.Set(resultTmp, r)]))
        (HL.Var resultTmp, lPre @ [HL.Set(lTmp, l); HL.Set(isTruthyTmp, isTruthy); ifExpr])

    | EBinary(BinOp.NullCoalesce, left, right) ->
        // a ?? b → if (a is not null/undefined) then a else b
        let (l, lPre) = compileExpr ctx left
        let lTmp = fresh ctx "ncL"
        let resultTmp = fresh ctx "ncR"
        let isNotNullTmp = fresh ctx "ncNN"
        let isNotNull = HL.Op(ICmp(W64, Ne), [HL.Var lTmp; HL.Const 2L])
        let isNotUndefTmp = fresh ctx "ncNU"
        let isNotUndef = HL.Op(ICmp(W64, Ne), [HL.Var lTmp; HL.Const 3L])
        let bothTmp = fresh ctx "ncB"
        let both = HL.Op(IAnd W64, [HL.Var isNotNullTmp; HL.Var isNotUndefTmp])
        let (r, rPre) = compileExpr ctx right
        let ifExpr = HL.If(HL.Var bothTmp,
            HL.Set(resultTmp, HL.Var lTmp),
            HL.seqList(rPre @ [HL.Set(resultTmp, r)]))
        (HL.Var resultTmp, lPre @ [HL.Set(lTmp, l); HL.Set(isNotNullTmp, isNotNull); HL.Set(isNotUndefTmp, isNotUndef); HL.Set(bothTmp, both); ifExpr])

    | EBinary(op, left, right) ->
        let (l, lPre) = compileExpr ctx left
        let (r, rPre) = compileExpr ctx right

        // JS operations flow through the pipeline as JsOp nodes.
        // Codegen handles the implementation details (Smi fast paths, runtime calls).
        let result =
            match op with
            // Arithmetic - codegen handles Smi fast path
            | BinOp.Add -> HL.Const 0L  // placeholder, handled below with runtime type dispatch
            | BinOp.Sub -> HL.JsOp(JsSub, [l; r])
            | BinOp.Mul -> HL.JsOp(JsMul, [l; r])
            | BinOp.Div -> HL.JsOp(JsDiv, [l; r])
            | BinOp.Mod -> HL.JsOp(JsMod, [l; r])
            | BinOp.Lt -> HL.JsOp(JsLt, [l; r])
            | BinOp.Le -> HL.JsOp(JsLe, [l; r])
            | BinOp.Gt -> HL.JsOp(JsGt, [l; r])
            | BinOp.Ge -> HL.JsOp(JsGe, [l; r])
            | BinOp.Eq | BinOp.Ne
            | BinOp.StrictEq | BinOp.StrictNe ->
                HL.Const 0L  // placeholder, handled below with temp binding
            // Bitwise operators with 3-bit tagging (Smi = (n << 3) | 1)
            // Need to untag, perform operation, retag
            | BinOp.BitAnd ->
                // Untag both, AND, retag
                let untagL = HL.Op(IShr W64, [l; HL.Const 3L])
                let untagR = HL.Op(IShr W64, [r; HL.Const 3L])
                let result = HL.Op(IAnd W64, [untagL; untagR])
                HL.Op(IOr W64, [HL.Op(IShl W64, [result; HL.Const 3L]); HL.Const Js.Value.Tagged.Tag.Smi])
            | BinOp.BitOr ->
                // Untag both, OR, retag
                let untagL = HL.Op(IShr W64, [l; HL.Const 3L])
                let untagR = HL.Op(IShr W64, [r; HL.Const 3L])
                let result = HL.Op(IOr W64, [untagL; untagR])
                HL.Op(IOr W64, [HL.Op(IShl W64, [result; HL.Const 3L]); HL.Const Js.Value.Tagged.Tag.Smi])
            | BinOp.BitXor ->
                // Untag both, XOR, retag
                let untagL = HL.Op(IShr W64, [l; HL.Const 3L])
                let untagR = HL.Op(IShr W64, [r; HL.Const 3L])
                let result = HL.Op(IXor W64, [untagL; untagR])
                HL.Op(IOr W64, [HL.Op(IShl W64, [result; HL.Const 3L]); HL.Const Js.Value.Tagged.Tag.Smi])
            | BinOp.Shl ->
                // Untag both, shift left, retag
                let untagL = HL.Op(IShr W64, [l; HL.Const 3L])
                let untagR = HL.Op(IShr W64, [r; HL.Const 3L])
                let result = HL.Op(IShl W64, [untagL; untagR])
                HL.Op(IOr W64, [HL.Op(IShl W64, [result; HL.Const 3L]); HL.Const Js.Value.Tagged.Tag.Smi])
            | BinOp.Shr ->
                // Untag both, shift right, retag
                let untagL = HL.Op(IShr W64, [l; HL.Const 3L])
                let untagR = HL.Op(IShr W64, [r; HL.Const 3L])
                let result = HL.Op(IShr W64, [untagL; untagR])
                HL.Op(IOr W64, [HL.Op(IShl W64, [result; HL.Const 3L]); HL.Const Js.Value.Tagged.Tag.Smi])
            | BinOp.UShr ->
                // Unsigned right shift: untag, mask to 32-bit unsigned, shift, retag
                let untagL = HL.Op(IShr W64, [l; HL.Const 3L])
                let untagR = HL.Op(IShr W64, [r; HL.Const 3L])
                // Mask to 32-bit unsigned: AND with 0xFFFFFFFF
                let masked = HL.Op(IAnd W64, [untagL; HL.Const 0xFFFFFFFFL])
                let result = HL.Op(IShrU W64, [masked; untagR])
                HL.Op(IOr W64, [HL.Op(IShl W64, [result; HL.Const 3L]); HL.Const Js.Value.Tagged.Tag.Smi])
            | BinOp.Exp ->
                // Handled separately below (needs extra statements)
                HL.Const 0L  // placeholder, not used
            | BinOp.In ->
                // Handled separately below (needs builtin call)
                HL.Const 0L  // placeholder, not used
            | BinOp.InstanceOf ->
                // Handled separately below
                HL.Const 0L  // placeholder, not used

        if op = BinOp.InstanceOf then
            // x instanceof Foo -> check if obj.__ctor__ === hash(Foo)
            match right with
            | EVar ctorName ->
                let ctorHash = Builtins.hashPropertyName ctorName
                let ctorSmi = ((ctorHash <<< 3) ||| 1L) &&& 0xFFFFFFFFL
                let resTmp = fresh ctx "_inst_res"
                let objTmp = fresh ctx "_inst_obj"
                let valTmp = fresh ctx "_inst_val"
                // Check if left is a heap object (tag bits = 000)
                let tagCheck = HL.Op(IAnd W64, [HL.Var objTmp; HL.Const 7L])
                let isHeap = HL.Op(ICmp(W64, Eq), [tagCheck; HL.Const 0L])
                // Read __ctor__ via IC
                let propHash = Builtins.hashPropertyName "__ctor__"
                let emptyShape = ctx.Shapes.GetOrCreate(Map.empty)
                let icAddr = ctx.ICData.Allocate(emptyShape.Id, 0)
                let getExpr = HL.ICGet(HL.Var objTmp, propHash, int64 icAddr)
                // Compare: valTmp == ctorSmi -> true(5), else false(4)
                let cmpResult = HL.Op(ICmp(W64, Eq), [HL.Var valTmp; HL.Const ctorSmi])
                let boolResult = HL.Op(IAdd W64, [cmpResult; HL.Const 4L])
                (HL.Var resTmp, lPre @ rPre @ [
                    HL.Set(objTmp, l)
                    HL.If(isHeap,
                        HL.seqList [
                            HL.Set(valTmp, getExpr)
                            HL.Set(resTmp, boolResult)
                        ],
                        HL.Set(resTmp, HL.Const(SpecialValues.falseValue())))
                ])
            | _ ->
                (HL.Const(SpecialValues.falseValue()), lPre @ rPre)
        elif op = BinOp.In then
            // "prop" in obj -> check if object has property with given name
            // l = property name (string), r = object
            match left, right with
            | EString propName, EVar objName ->
                // Check compile-time object layout
                match Map.tryFind objName ctx.ObjectLayouts with
                | Some layout ->
                    let found = Map.containsKey propName layout
                    let result = if found then SpecialValues.trueValue() else SpecialValues.falseValue()
                    (HL.Const result, lPre @ rPre)
                | None ->
                    // Object layout not known at compile time - use IC to check
                    let propHash = Builtins.hashPropertyName propName
                    // Try to get any shape for this property
                    let newShape = ctx.Shapes.GetOrCreate(Map.ofList [(propName, 0)])
                    let icAddr = ctx.ICData.Allocate(newShape.Id, 0)
                    let resTmp = fresh ctx "_in_res"
                    let valTmp = fresh ctx "_in_val"
                    // Use IC get: if result !== undefined, property exists
                    let getExpr = HL.ICGet(r, propHash, int64 icAddr)
                    let isUndef = HL.Op(ICmp(W64, Eq), [HL.Var valTmp; HL.Const(SpecialValues.undefinedValue())])
                    let boolResult = HL.If(isUndef, HL.Const(SpecialValues.falseValue()), HL.Const(SpecialValues.trueValue()))
                    (HL.Var resTmp, lPre @ rPre @ [HL.Set(valTmp, getExpr); HL.Set(resTmp, boolResult)])
            | EString propName, _ ->
                // Non-variable object - evaluate, then check
                let propHash = Builtins.hashPropertyName propName
                let newShape = ctx.Shapes.GetOrCreate(Map.ofList [(propName, 0)])
                let icAddr = ctx.ICData.Allocate(newShape.Id, 0)
                let resTmp = fresh ctx "_in_res"
                let valTmp = fresh ctx "_in_val"
                let getExpr = HL.ICGet(r, propHash, int64 icAddr)
                let isUndef = HL.Op(ICmp(W64, Eq), [HL.Var valTmp; HL.Const(SpecialValues.undefinedValue())])
                let boolResult = HL.If(isUndef, HL.Const(SpecialValues.falseValue()), HL.Const(SpecialValues.trueValue()))
                (HL.Var resTmp, lPre @ rPre @ [HL.Set(valTmp, getExpr); HL.Set(resTmp, boolResult)])
            | _ ->
                // General case: key is a runtime value (variable, expression)
                // Use obj_get_by_name to check if property exists
                let keyTmp = fresh ctx "_in_key"
                let objTmp = fresh ctx "_in_obj"
                let resTmp = fresh ctx "_in_res"
                let valTmp = fresh ctx "_in_val"
                let getExpr = HL.Builtin("obj_get_by_name", [HL.Var objTmp; HL.Var keyTmp])
                let isUndef = HL.Op(ICmp(W64, Eq), [HL.Var valTmp; HL.Const(SpecialValues.undefinedValue())])
                let boolResult = HL.If(isUndef, HL.Const(SpecialValues.falseValue()), HL.Const(SpecialValues.trueValue()))
                (HL.Var resTmp, lPre @ rPre @ [HL.Set(keyTmp, l); HL.Set(objTmp, r); HL.Set(valTmp, getExpr); HL.Set(resTmp, boolResult)])
        elif op = BinOp.Exp then
            // Exponentiation: compute base ** exponent using loop
            // Untag both operands, loop multiply, retag result
            let baseTmp = fresh ctx "_expbase"
            let expTmp = fresh ctx "_exp"
            let resTmp = fresh ctx "_expres"
            let untagBase = HL.Op(IShr W64, [l; HL.Const 3L])
            let untagExp = HL.Op(IShr W64, [r; HL.Const 3L])
            let loop = HL.While(
                HL.Op(ICmp(W64, Gt), [HL.Var expTmp; HL.Const 0L]),
                HL.seqList [
                    HL.Set(resTmp, HL.Op(IMul W64, [HL.Var resTmp; HL.Var baseTmp]))
                    HL.Set(expTmp, HL.Op(ISub W64, [HL.Var expTmp; HL.Const 1L]))
                ])
            let tagged = HL.Op(IOr W64, [HL.Op(IShl W64, [HL.Var resTmp; HL.Const 3L]); HL.Const Js.Value.Tagged.Tag.Smi])
            let stmts = [
                HL.Set(baseTmp, untagBase)
                HL.Set(expTmp, untagExp)
                HL.Set(resTmp, HL.Const 1L)
                loop
            ]
            (tagged, lPre @ rPre @ stmts)
        elif op = BinOp.Add then
            // Runtime type dispatch for JS + operator:
            // If either operand is a string, convert both to strings and concatenate.
            // Otherwise, do numeric addition (Smi fast path).
            let lTmp = fresh ctx "addL"
            let rTmp = fresh ctx "addR"
            let resultTmp = fresh ctx "addRes"
            let isStrTmp = fresh ctx "addIsStr"

            // String concat path: convert both to strings, concat
            let lStr = fresh ctx "addLStr"
            let rStr = fresh ctx "addRStr"
            let concatPath = HL.seqList [
                HL.Set(lStr, HL.Builtin("to_string", [HL.Var lTmp]))
                HL.Set(rStr, HL.Builtin("to_string", [HL.Var rTmp]))
                HL.Set(resultTmp, HL.Builtin("str_concat", [HL.Var lStr; HL.Var rStr]))
            ]

            // Numeric add path
            let numericPath = HL.Set(resultTmp, HL.JsOp(JsAdd, [HL.Var lTmp; HL.Var rTmp]))

            // Check if left is a heap pointer (tag bits = 000, non-null)
            let lTagBits = HL.Op(IAnd W64, [HL.Var lTmp; HL.Const 7L])
            let lIsHeap = HL.Op(IAnd W64, [
                HL.Op(ICmp(W64, Eq), [lTagBits; HL.Const 0L]);
                HL.Op(ICmp(W64, Ne), [HL.Var lTmp; HL.Const 0L])])

            // Check if right is a heap pointer (tag bits = 000, non-null)
            let rTagBits = HL.Op(IAnd W64, [HL.Var rTmp; HL.Const 7L])
            let rIsHeap = HL.Op(IAnd W64, [
                HL.Op(ICmp(W64, Eq), [rTagBits; HL.Const 0L]);
                HL.Op(ICmp(W64, Ne), [HL.Var rTmp; HL.Const 0L])])

            let stmts = [
                HL.Set(lTmp, l)
                HL.Set(rTmp, r)
                HL.Set(isStrTmp, HL.Const 0L)
                // Check left: heap pointer with string tag (1)?
                HL.If(lIsHeap,
                    HL.If(HL.Op(ICmp(W64, Eq), [
                            HL.Load(W8, HL.Op(IAdd W64, [HL.Var lTmp; HL.HeapBase]));
                            HL.Const 1L]),
                        HL.Set(isStrTmp, HL.Const 1L),
                        HL.Lit(HL.LInt 0L)),
                    HL.Lit(HL.LInt 0L))
                // Check right: heap pointer with string tag (1)?
                HL.If(rIsHeap,
                    HL.If(HL.Op(ICmp(W64, Eq), [
                            HL.Load(W8, HL.Op(IAdd W64, [HL.Var rTmp; HL.HeapBase]));
                            HL.Const 1L]),
                        HL.Set(isStrTmp, HL.Const 1L),
                        HL.Lit(HL.LInt 0L)),
                    HL.Lit(HL.LInt 0L))
                // Dispatch: string concat or numeric add
                HL.If(HL.Op(ICmp(W64, Ne), [HL.Var isStrTmp; HL.Const 0L]),
                    concatPath,
                    numericPath)
            ]
            (HL.Var resultTmp, lPre @ rPre @ stmts)
        elif op = BinOp.StrictEq || op = BinOp.StrictNe then
            let lTmp = fresh ctx "seqL"
            let rTmp = fresh ctx "seqR"
            let resTmp = fresh ctx "seqRes"
            let expr =
                if op = BinOp.StrictEq then
                    HL.If(HL.Op(ICmp(W64, Eq), [HL.Var lTmp; HL.Var rTmp]),
                        HL.Builtin("strict_eq_same", [HL.Var lTmp]),
                        HL.Builtin("strict_eq_slow", [HL.Var lTmp; HL.Var rTmp]))
                else
                    HL.If(HL.Op(ICmp(W64, Eq), [HL.Var lTmp; HL.Var rTmp]),
                        HL.If(HL.Op(ICmp(W64, Eq), [HL.Builtin("strict_eq_same", [HL.Var lTmp]); HL.Const 5L]),
                            HL.Const 4L, HL.Const 5L),
                        HL.If(HL.Op(ICmp(W64, Eq), [HL.Builtin("strict_eq_slow", [HL.Var lTmp; HL.Var rTmp]); HL.Const 5L]),
                            HL.Const 4L, HL.Const 5L))
            (HL.Var resTmp, lPre @ rPre @ [HL.Set(lTmp, l); HL.Set(rTmp, r); HL.Set(resTmp, expr)])
        elif op = BinOp.Eq || op = BinOp.Ne then
            let lTmp = fresh ctx "eqL"
            let rTmp = fresh ctx "eqR"
            let resTmp = fresh ctx "eqRes"
            let eqResult = HL.Builtin("loose_eq", [HL.Var lTmp; HL.Var rTmp])
            let expr =
                if op = BinOp.Eq then eqResult
                else
                    // != is the inverse of ==
                    HL.If(HL.Op(ICmp(W64, Eq), [eqResult; HL.Const 5L]),
                        HL.Const 4L, HL.Const 5L)
            (HL.Var resTmp, lPre @ rPre @ [HL.Set(lTmp, l); HL.Set(rTmp, r); HL.Set(resTmp, expr)])
        else
            (result, lPre @ rPre)

    | EUnary(UnaryOp.Delete, EProperty(obj, prop)) ->
        // delete obj.prop -> set property to undefined, mark non-enumerable, return true
        let (objExpr, objPre) = compileExpr ctx obj
        let objTmp = fresh ctx "delObj"
        // Use runtime __obj_set_prop to set to undefined
        let (propStrExpr, propStrPre) = emitStringAlloc ctx prop
        let propTmp = fresh ctx "delProp"
        let delTmp = fresh ctx "delRes"
        let flagsTmp = fresh ctx "delFlags"
        // Also update compile-time layout if known
        match obj with
        | EVar objName ->
            match Map.tryFind objName ctx.ObjectLayouts with
            | Some layout ->
                ctx.ObjectLayouts <- Map.add objName (Map.remove prop layout) ctx.ObjectLayouts
            | None -> ()
        | _ -> ()
        (HL.Const(SpecialValues.trueValue()),
         objPre @ [HL.Set(objTmp, objExpr)] @
         propStrPre @
         [HL.Set(propTmp, propStrExpr);
          HL.Set(delTmp, HL.Builtin("obj_set_prop", [HL.Var objTmp; HL.Var propTmp; HL.Const(SpecialValues.undefinedValue())]));
          HL.Set(flagsTmp, HL.Builtin("obj_set_prop_flags", [HL.Var objTmp; HL.Var propTmp; HL.Const(1L)]))])

    | EUnary(UnaryOp.Delete, EIndex(obj, idx)) ->
        // delete obj[idx] -> set property to undefined, mark non-enumerable, return true
        let (objExpr, objPre) = compileExpr ctx obj
        let objTmp = fresh ctx "delObj"
        let (idxExpr, idxPre) = compileExpr ctx idx
        let idxTmp = fresh ctx "delIdx"
        let delTmp = fresh ctx "delRes"
        let flagsTmp = fresh ctx "delFlags"
        (HL.Const(SpecialValues.trueValue()),
         objPre @ [HL.Set(objTmp, objExpr)] @
         idxPre @
         [HL.Set(idxTmp, idxExpr);
          HL.Set(delTmp, HL.Builtin("obj_set_prop", [HL.Var objTmp; HL.Var idxTmp; HL.Const(SpecialValues.undefinedValue())]));
          HL.Set(flagsTmp, HL.Builtin("obj_set_prop_flags", [HL.Var objTmp; HL.Var idxTmp; HL.Const(1L)]))])

    | EUnary(UnaryOp.Delete, _) ->
        // delete on non-property returns true in non-strict mode
        (HL.Const(SpecialValues.trueValue()), [])

    | EUnary(UnaryOp.Void, operand) ->
        // void expr: evaluate operand for side effects, return undefined
        let (e, pre) = compileExpr ctx operand
        let tmp = fresh ctx "_void"
        (HL.Const 3L, pre @ [HL.Set(tmp, e)])  // 3L = undefined

    | EUnary(UnaryOp.Pos, operand) ->
        let (e, pre) = compileExpr ctx operand
        // Unary + converts to number
        (HL.Builtin("to_number", [e]), pre)

    | EUnary(UnaryOp.Neg, ENumber n) ->
        // Constant fold: -n at compile time
        compileExpr ctx (ENumber(-n))

    | EUnary(UnaryOp.Neg, operand) ->
        let (e, pre) = compileExpr ctx operand
        // Negation - codegen handles Smi fast path
        (HL.JsOp(JsNeg, [e]), pre)

    | EUnary(UnaryOp.Not, operand) ->
        let (e, pre) = compileExpr ctx operand
        // Logical not via builtin for proper falsy semantics (empty string, etc.)
        (HL.Builtin("js_not", [e]), pre)

    | EUnary(UnaryOp.TypeOf, operand) ->
        // typeof returns a type name string via builtin
        let (e, pre) = compileExpr ctx operand
        (HL.Builtin("typeof_to_str", [e]), pre)

    | EUnary(UnaryOp.BitNot, operand) ->
        let (e, pre) = compileExpr ctx operand
        // ~x for Smi with 3-bit tag: untag (>>3), bitwise not, retag (<<3 | 1)
        let untagged = HL.Op(IShr W64, [e; HL.Const 3L])
        let notted = HL.Op(IXor W64, [untagged; HL.Const -1L])  // XOR with -1 is bitwise NOT
        let retagged = HL.Op(IOr W64, [HL.Op(IShl W64, [notted; HL.Const 3L]); HL.Const Js.Value.Tagged.Tag.Smi])
        (retagged, pre)

    | EUnary(UnaryOp.PreInc, operand) ->
        // ++x: x = x + 1; return x
        // For Smi with 3-bit tag, +1 means +8 (because values are shifted by 3)
        match operand with
        | EVar name ->
            if Set.contains name ctx.ConstVars then
                failwithf "Cannot assign to const variable '%s'" name
            match Map.tryFind name ctx.BoxedVars with
            | Some boxVar ->
                let boxAddr = HL.Op(IAdd W64, [HL.Var boxVar; HL.HeapBase])
                let oldVal = fresh ctx "preinc_old"
                let newVal = fresh ctx "preinc_new"
                (HL.Var newVal, [HL.Set(oldVal, HL.Load(W64, boxAddr))
                                 HL.Set(newVal, HL.Op(IAdd W64, [HL.Var oldVal; HL.Const 8L]))
                                 HL.Set(fresh ctx "_", HL.Store(W64, boxAddr, HL.Var newVal))])
            | None ->
            let rn = resolveVarName ctx name
            let incr = HL.Op(IAdd W64, [HL.Var rn; HL.Const 8L])
            // Return Var rn (which holds the new value after the Set), NOT incr
            // (incr would re-evaluate rn+8 after rn was already incremented → double increment)
            (HL.Var rn, [HL.Set(rn, incr)])
        | EProperty(EVar objName, prop) ->
            // ++obj.prop with known layout
            let resolvedObj = resolveVarName ctx objName
            match Map.tryFind objName ctx.ObjectLayouts with
            | Some layout ->
                match Map.tryFind prop layout with
                | Some slotIdx ->
                    let oldVal = fresh ctx "oldval"
                    let newVal = fresh ctx "newval"
                    let slotConst = HL.Const (int64 slotIdx)
                    let (getExpr, getStmts) = emitObjGet ctx (HL.Var resolvedObj) slotConst
                    let (_, setStmts) = emitObjSet ctx (HL.Var resolvedObj) slotConst (HL.Var newVal)
                    (HL.Var newVal, getStmts @
                        [HL.Set(oldVal, getExpr); HL.Set(newVal, HL.Op(IAdd W64, [HL.Var oldVal; HL.Const 8L]))] @
                        setStmts)
                | None -> (HL.Const 0L, [])
            | None -> (HL.Const 0L, [])
        | EProperty(EThis, prop) ->
            // ++this.prop: read via IC, add 1, write via obj_set_prop, return new
            let (readExpr, readPre) = compileExpr ctx (EProperty(EThis, prop))
            let oldVal = fresh ctx "oldval"
            let newVal = fresh ctx "newval"
            let (nameStr, namePre) = emitStringAlloc ctx prop
            let resultTmp = fresh ctx "thisIncResult"
            (HL.Var newVal, readPre @
                [HL.Set(oldVal, readExpr); HL.Set(newVal, HL.Op(IAdd W64, [HL.Var oldVal; HL.Const 8L]))] @
                namePre @ [HL.Set(resultTmp, HL.Builtin("obj_set_prop", [HL.Var "__this"; nameStr; HL.Var newVal]))])
        | EIndex(arr, idx) ->
            // ++arr[i]: get value, add 1, set value, return new value
            let (arrExpr, arrPre) = compileExpr ctx arr
            let (idxExpr, idxPre) = compileExpr ctx idx
            let arrTmp = fresh ctx "arr"
            let idxTmp = fresh ctx "idx"
            let oldVal = fresh ctx "oldval"
            let newVal = fresh ctx "newval"

            // For array access, use direct slot operations
            // Index needs to be converted: Smi idx >> 3 (untag), then +1 for slot offset (slot 0 is length)
            let slotIdx = HL.Op(IAdd W64, [HL.Op(IShr W64, [HL.Var idxTmp; HL.Const 3L]); HL.Const 1L])

            let (getExpr, getStmts) = emitObjGet ctx (HL.Var arrTmp) slotIdx
            let (_, setStmts) = emitObjSet ctx (HL.Var arrTmp) slotIdx (HL.Var newVal)

            (HL.Var newVal, arrPre @ idxPre @
                [HL.Set(arrTmp, arrExpr); HL.Set(idxTmp, idxExpr)] @
                getStmts @ [HL.Set(oldVal, getExpr); HL.Set(newVal, HL.Op(IAdd W64, [HL.Var oldVal; HL.Const 8L]))] @
                setStmts)
        | _ ->
            (HL.Const 0L, [])

    | EUnary(UnaryOp.PreDec, operand) ->
        // --x: x = x - 1; return x
        match operand with
        | EVar name ->
            if Set.contains name ctx.ConstVars then
                failwithf "Cannot assign to const variable '%s'" name
            match Map.tryFind name ctx.BoxedVars with
            | Some boxVar ->
                let boxAddr = HL.Op(IAdd W64, [HL.Var boxVar; HL.HeapBase])
                let oldVal = fresh ctx "predec_old"
                let newVal = fresh ctx "predec_new"
                (HL.Var newVal, [HL.Set(oldVal, HL.Load(W64, boxAddr))
                                 HL.Set(newVal, HL.Op(ISub W64, [HL.Var oldVal; HL.Const 8L]))
                                 HL.Set(fresh ctx "_", HL.Store(W64, boxAddr, HL.Var newVal))])
            | None ->
            let rn = resolveVarName ctx name
            let decr = HL.Op(ISub W64, [HL.Var rn; HL.Const 8L])
            // Return Var rn (which holds the new value after the Set), NOT decr
            (HL.Var rn, [HL.Set(rn, decr)])
        | EProperty(EVar objName, prop) ->
            // --obj.prop with known layout
            let resolvedObj = resolveVarName ctx objName
            match Map.tryFind objName ctx.ObjectLayouts with
            | Some layout ->
                match Map.tryFind prop layout with
                | Some slotIdx ->
                    let oldVal = fresh ctx "oldval"
                    let newVal = fresh ctx "newval"
                    let slotConst = HL.Const (int64 slotIdx)
                    let (getExpr, getStmts) = emitObjGet ctx (HL.Var resolvedObj) slotConst
                    let (_, setStmts) = emitObjSet ctx (HL.Var resolvedObj) slotConst (HL.Var newVal)
                    (HL.Var newVal, getStmts @
                        [HL.Set(oldVal, getExpr); HL.Set(newVal, HL.Op(ISub W64, [HL.Var oldVal; HL.Const 8L]))] @
                        setStmts)
                | None -> (HL.Const 0L, [])
            | None -> (HL.Const 0L, [])
        | EProperty(EThis, prop) ->
            // --this.prop: read via IC, sub 1, write via obj_set_prop, return new
            let (readExpr, readPre) = compileExpr ctx (EProperty(EThis, prop))
            let oldVal = fresh ctx "oldval"
            let newVal = fresh ctx "newval"
            let (nameStr, namePre) = emitStringAlloc ctx prop
            let resultTmp = fresh ctx "thisDecResult"
            (HL.Var newVal, readPre @
                [HL.Set(oldVal, readExpr); HL.Set(newVal, HL.Op(ISub W64, [HL.Var oldVal; HL.Const 8L]))] @
                namePre @ [HL.Set(resultTmp, HL.Builtin("obj_set_prop", [HL.Var "__this"; nameStr; HL.Var newVal]))])
        | EIndex(arr, idx) ->
            // --arr[i]
            let (arrExpr, arrPre) = compileExpr ctx arr
            let (idxExpr, idxPre) = compileExpr ctx idx
            let arrTmp = fresh ctx "arr"
            let idxTmp = fresh ctx "idx"
            let oldVal = fresh ctx "oldval"
            let newVal = fresh ctx "newval"
            let slotIdx = HL.Op(IAdd W64, [HL.Op(IShr W64, [HL.Var idxTmp; HL.Const 3L]); HL.Const 1L])
            let (getExpr, getStmts) = emitObjGet ctx (HL.Var arrTmp) slotIdx
            let (_, setStmts) = emitObjSet ctx (HL.Var arrTmp) slotIdx (HL.Var newVal)
            (HL.Var newVal, arrPre @ idxPre @
                [HL.Set(arrTmp, arrExpr); HL.Set(idxTmp, idxExpr)] @
                getStmts @ [HL.Set(oldVal, getExpr); HL.Set(newVal, HL.Op(ISub W64, [HL.Var oldVal; HL.Const 8L]))] @
                setStmts)
        | _ ->
            (HL.Const 0L, [])

    | EUnary(UnaryOp.PostInc, operand) ->
        // x++: tmp = x; x = x + 1; return tmp
        match operand with
        | EVar name ->
            if Set.contains name ctx.ConstVars then
                failwithf "Cannot assign to const variable '%s'" name
            match Map.tryFind name ctx.BoxedVars with
            | Some boxVar ->
                let boxAddr = HL.Op(IAdd W64, [HL.Var boxVar; HL.HeapBase])
                let oldVal = fresh ctx "postinc_old"
                let newVal = fresh ctx "postinc_new"
                (HL.Var oldVal, [HL.Set(oldVal, HL.Load(W64, boxAddr))
                                 HL.Set(newVal, HL.Op(IAdd W64, [HL.Var oldVal; HL.Const 8L]))
                                 HL.Set(fresh ctx "_", HL.Store(W64, boxAddr, HL.Var newVal))])
            | None ->
            let rn = resolveVarName ctx name
            let tmp = fresh ctx "postinc"
            let incr = HL.Op(IAdd W64, [HL.Var rn; HL.Const 8L])
            (HL.Var tmp, [HL.Set(tmp, HL.Var rn); HL.Set(rn, incr)])
        | EProperty(EVar objName, prop) ->
            // obj.prop++ with known layout: return old value, store new value
            let resolvedObj = resolveVarName ctx objName
            match Map.tryFind objName ctx.ObjectLayouts with
            | Some layout ->
                match Map.tryFind prop layout with
                | Some slotIdx ->
                    let oldVal = fresh ctx "oldval"
                    let newVal = fresh ctx "newval"
                    let slotConst = HL.Const (int64 slotIdx)
                    let (getExpr, getStmts) = emitObjGet ctx (HL.Var resolvedObj) slotConst
                    let (_, setStmts) = emitObjSet ctx (HL.Var resolvedObj) slotConst (HL.Var newVal)
                    (HL.Var oldVal, getStmts @
                        [HL.Set(oldVal, getExpr); HL.Set(newVal, HL.Op(IAdd W64, [HL.Var oldVal; HL.Const 8L]))] @
                        setStmts)
                | None -> (HL.Const 0L, [])
            | None -> (HL.Const 0L, [])
        | EProperty(EThis, prop) ->
            // this.prop++: read via IC, add 1, write via obj_set_prop, return OLD value
            let (readExpr, readPre) = compileExpr ctx (EProperty(EThis, prop))
            let oldVal = fresh ctx "oldval"
            let newVal = fresh ctx "newval"
            let (nameStr, namePre) = emitStringAlloc ctx prop
            let resultTmp = fresh ctx "thisPostIncResult"
            (HL.Var oldVal, readPre @
                [HL.Set(oldVal, readExpr); HL.Set(newVal, HL.Op(IAdd W64, [HL.Var oldVal; HL.Const 8L]))] @
                namePre @ [HL.Set(resultTmp, HL.Builtin("obj_set_prop", [HL.Var "__this"; nameStr; HL.Var newVal]))])
        | EIndex(arr, idx) ->
            // arr[i]++: return old value, store new value
            let (arrExpr, arrPre) = compileExpr ctx arr
            let (idxExpr, idxPre) = compileExpr ctx idx
            let arrTmp = fresh ctx "arr"
            let idxTmp = fresh ctx "idx"
            let oldVal = fresh ctx "oldval"
            let newVal = fresh ctx "newval"
            let slotIdx = HL.Op(IAdd W64, [HL.Op(IShr W64, [HL.Var idxTmp; HL.Const 3L]); HL.Const 1L])
            let (getExpr, getStmts) = emitObjGet ctx (HL.Var arrTmp) slotIdx
            let (_, setStmts) = emitObjSet ctx (HL.Var arrTmp) slotIdx (HL.Var newVal)
            (HL.Var oldVal, arrPre @ idxPre @
                [HL.Set(arrTmp, arrExpr); HL.Set(idxTmp, idxExpr)] @
                getStmts @ [HL.Set(oldVal, getExpr); HL.Set(newVal, HL.Op(IAdd W64, [HL.Var oldVal; HL.Const 8L]))] @
                setStmts)
        | _ ->
            (HL.Const 0L, [])

    | EUnary(UnaryOp.PostDec, operand) ->
        // x--: tmp = x; x = x - 1; return tmp
        match operand with
        | EVar name ->
            if Set.contains name ctx.ConstVars then
                failwithf "Cannot assign to const variable '%s'" name
            match Map.tryFind name ctx.BoxedVars with
            | Some boxVar ->
                let boxAddr = HL.Op(IAdd W64, [HL.Var boxVar; HL.HeapBase])
                let oldVal = fresh ctx "postdec_old"
                let newVal = fresh ctx "postdec_new"
                (HL.Var oldVal, [HL.Set(oldVal, HL.Load(W64, boxAddr))
                                 HL.Set(newVal, HL.Op(ISub W64, [HL.Var oldVal; HL.Const 8L]))
                                 HL.Set(fresh ctx "_", HL.Store(W64, boxAddr, HL.Var newVal))])
            | None ->
            let rn = resolveVarName ctx name
            let tmp = fresh ctx "postdec"
            let decr = HL.Op(ISub W64, [HL.Var rn; HL.Const 8L])
            (HL.Var tmp, [HL.Set(tmp, HL.Var rn); HL.Set(rn, decr)])
        | EProperty(EVar objName, prop) ->
            // obj.prop-- with known layout: return old value, store new value
            let resolvedObj = resolveVarName ctx objName
            match Map.tryFind objName ctx.ObjectLayouts with
            | Some layout ->
                match Map.tryFind prop layout with
                | Some slotIdx ->
                    let oldVal = fresh ctx "oldval"
                    let newVal = fresh ctx "newval"
                    let slotConst = HL.Const (int64 slotIdx)
                    let (getExpr, getStmts) = emitObjGet ctx (HL.Var resolvedObj) slotConst
                    let (_, setStmts) = emitObjSet ctx (HL.Var resolvedObj) slotConst (HL.Var newVal)
                    (HL.Var oldVal, getStmts @
                        [HL.Set(oldVal, getExpr); HL.Set(newVal, HL.Op(ISub W64, [HL.Var oldVal; HL.Const 8L]))] @
                        setStmts)
                | None -> (HL.Const 0L, [])
            | None -> (HL.Const 0L, [])
        | EProperty(EThis, prop) ->
            // this.prop--: read via IC, sub 1, write via obj_set_prop, return OLD value
            let (readExpr, readPre) = compileExpr ctx (EProperty(EThis, prop))
            let oldVal = fresh ctx "oldval"
            let newVal = fresh ctx "newval"
            let (nameStr, namePre) = emitStringAlloc ctx prop
            let resultTmp = fresh ctx "thisPostDecResult"
            (HL.Var oldVal, readPre @
                [HL.Set(oldVal, readExpr); HL.Set(newVal, HL.Op(ISub W64, [HL.Var oldVal; HL.Const 8L]))] @
                namePre @ [HL.Set(resultTmp, HL.Builtin("obj_set_prop", [HL.Var "__this"; nameStr; HL.Var newVal]))])
        | EIndex(arr, idx) ->
            // arr[i]--: return old value, store new value
            let (arrExpr, arrPre) = compileExpr ctx arr
            let (idxExpr, idxPre) = compileExpr ctx idx
            let arrTmp = fresh ctx "arr"
            let idxTmp = fresh ctx "idx"
            let oldVal = fresh ctx "oldval"
            let newVal = fresh ctx "newval"
            let slotIdx = HL.Op(IAdd W64, [HL.Op(IShr W64, [HL.Var idxTmp; HL.Const 3L]); HL.Const 1L])
            let (getExpr, getStmts) = emitObjGet ctx (HL.Var arrTmp) slotIdx
            let (_, setStmts) = emitObjSet ctx (HL.Var arrTmp) slotIdx (HL.Var newVal)
            (HL.Var oldVal, arrPre @ idxPre @
                [HL.Set(arrTmp, arrExpr); HL.Set(idxTmp, idxExpr)] @
                getStmts @ [HL.Set(oldVal, getExpr); HL.Set(newVal, HL.Op(ISub W64, [HL.Var oldVal; HL.Const 8L]))] @
                setStmts)
        | _ ->
            (HL.Const 0L, [])

    | EBuiltinCall("this_arg", []) ->
        (HL.Var "__this", [])

    | EBuiltinCall(name, args) ->
        // Registered builtin call — $name in prelude maps to builtin
        let (argExprs, argPres) =
            args |> List.map (compileExpr ctx) |> List.unzip
        let allPre = List.concat argPres
        (HL.Builtin(name, argExprs), allPre)

    // RegExp(pattern) or RegExp(pattern, flags) — same as new RegExp per spec
    | ECall(EVar "RegExp", args) when args.Length >= 1 && args.Length <= 2
        && not (Set.contains "RegExp" ctx.Params || Set.contains "RegExp" ctx.Locals) ->
        compileExpr ctx (ENew(EVar "RegExp", args))

    | ECall(EVar origCallName, args) ->
        // Apply function rename (for function declarations inside function expression bodies)
        // Only apply rename if the name is NOT shadowed by a local parameter/variable
        // (e.g., function n(n) {...} - inner 'n' is a parameter, not the function declaration)
        let isShadowed = Set.contains origCallName ctx.Params || Set.contains origCallName ctx.Locals
        let funcName =
            if isShadowed then origCallName
            else
                match Map.tryFind origCallName ctx.FuncRenames with
                | Some uniqueName -> uniqueName
                | None -> origCallName
        // Check if this is a global function (parseInt, isNaN, etc.)
        match Map.tryFind origCallName ctx.Globals with
        | Some globalAddr ->
            // Global function call: use constant address as closure
            let (argExprs, argPres) = args |> List.map (compileExpr ctx) |> List.unzip
            let closureTmp = fresh ctx "gclosure"
            let resolveStmts = emitResolveCallable ctx closureTmp
            let (funcPtr, funcPtrStmts) = emitClosureGetFunc ctx (HL.Var closureTmp)
            let allStmts = List.concat argPres @ [HL.Set(closureTmp, HL.Const globalAddr)] @ resolveStmts @ funcPtrStmts
            (HL.Call(funcPtr, jsUndefined :: HL.Var closureTmp :: argExprs), allStmts)
        | None ->
        let name = funcName
        // Check if this is a known function (direct call) or a closure variable
        // Use origCallName for escape/closure/known checks (all use original names)
        // If name is shadowed by a local param/var, treat as closure call (not direct)
        let isClosure = Set.contains origCallName ctx.EscapingFunctions || Set.contains origCallName ctx.ClosureVars
        let isKnownFunction = not isShadowed && (Set.contains origCallName ctx.KnownFunctions || Map.containsKey name ctx.FunctionCaptures)
        if isClosure || not isKnownFunction then
            // Closure call: variable holds a closure object (e.g., var c = makeCounter(); c())
            // Load function pointer from closure, then call with closure as first arg
            let (argExprs, argPres) = args |> List.map (compileExpr ctx) |> List.unzip
            // Pad missing arguments with undefined
            let paddedArgs =
                match Map.tryFind name ctx.FunctionParamCounts with
                | Some paramCount when argExprs.Length < paramCount ->
                    let undefinedVal = HL.Const(SpecialValues.undefinedValue())
                    argExprs @ List.replicate (paramCount - argExprs.Length) undefinedVal
                | _ -> argExprs
            let closureTmp = fresh ctx "closure"
            let resolveStmts = emitResolveCallable ctx closureTmp
            let (funcPtr, funcPtrStmts) = emitClosureGetFunc ctx (HL.Var closureTmp)
            let closureArg = HL.Var closureTmp  // Closure is passed as first arg (resolved)
            // Use compileExpr for the callee to properly handle globals (ICGet)
            // Use origCallName since the closure variable is stored under the original name
            let (calleeExpr, calleePre) = compileExpr ctx (EVar origCallName)
            let allStmts = List.concat argPres @ calleePre @ [HL.Set(closureTmp, calleeExpr)] @ resolveStmts @ funcPtrStmts
            (HL.Call(funcPtr, jsUndefined :: closureArg :: paddedArgs), allStmts)
        else
            // Pack rest arguments into array if callee has rest param
            let args =
                match Map.tryFind name ctx.RestParamFunctions with
                | Some restIdx when args.Length >= restIdx ->
                    let normalArgs = args |> List.take restIdx
                    let restArgs = args |> List.skip restIdx
                    // Optimization: f(...arr) passes arr directly instead of creating [..arr]
                    match restArgs with
                    | [ESpread(expr)] -> normalArgs @ [expr]
                    | _ -> normalArgs @ [EArray restArgs]
                | _ -> args

            // Regular function call (lambda lifted)
            let (argExprs, argPres) = args |> List.map (compileExpr ctx) |> List.unzip

            // Pad missing arguments with undefined
            let paddedArgs =
                match Map.tryFind name ctx.FunctionParamCounts with
                | Some paramCount when argExprs.Length < paramCount ->
                    let undefinedVal = HL.Const(SpecialValues.undefinedValue())
                    argExprs @ List.replicate (paramCount - argExprs.Length) undefinedVal
                | _ -> argExprs

            // Check for lambda-lifted captures
            let (capturedArgs, capturePreStmts) =
                match Map.tryFind name ctx.FunctionCaptures with
                | Some captures ->
                    let results = captures |> List.map (fun c ->
                        match Map.tryFind c ctx.BoxedVars with
                        | Some boxPtr ->
                            // Pass box pointer directly (not the value inside the box)
                            (HL.Var boxPtr, [])
                        | None ->
                            compileExpr ctx (EVar c))
                    let exprs = results |> List.map fst
                    let stmts = results |> List.collect snd
                    (exprs, stmts)
                | None -> ([], [])

            // ALL functions have __this as first param (JsCall this slot)
            // For super calls, pass __this from current context in the JsCall this position
            let isSuperCall = Set.contains name ctx.ThisFunctions && ctx.InThisFunction
            let finalArgs = paddedArgs @ capturedArgs
            // After super call, merge parent's constructor layout into __this__ layout
            // so child constructor assigns properties at correct slots
            if isSuperCall then
                match Map.tryFind name ctx.ConstructorLayouts with
                | Some parentLayout ->
                    let thisKey = "__this__"
                    let currentLayout =
                        match Map.tryFind thisKey ctx.ObjectLayouts with
                        | Some l -> l
                        | None -> Map.empty
                    let mergedLayout = Map.foldBack Map.add parentLayout currentLayout
                    ctx.ObjectLayouts <- Map.add thisKey mergedLayout ctx.ObjectLayouts
                | None -> ()
            let thisArg = if isSuperCall then HL.Var "__this" else jsUndefined
            (HL.Call(HL.Var name, thisArg :: finalArgs), List.concat argPres @ capturePreStmts)

    // ========================================================================
    // Math methods: compile-time constant folding only
    // Non-constant args fall through to generic global method handler
    // which dispatches through prelude builtins (__math_sqrt, etc.)
    // ========================================================================
    | ECall(EProperty(EVar "Math", "pow"), [ENumber xn; ENumber yn]) ->
        emitHeapNumberAlloc ctx (System.Math.Pow(xn, yn))

    | ECall(EProperty(EVar "Math", mathFn), [arg])
        when (match mathFn with
              | "log" | "log2" | "log10" | "exp"
              | "sin" | "cos" | "tan" | "cbrt" | "sqrt" -> true
              | _ -> false) &&
             (match arg with ENumber _ | EUnary(Neg, ENumber _) -> true | _ -> false) ->
        let v = match arg with
                | ENumber n -> n
                | EUnary(Neg, ENumber n) -> -n
                | _ -> 0.0
        let result = match mathFn with
                     | "log" -> System.Math.Log(v)
                     | "log2" -> System.Math.Log(v, 2.0)
                     | "log10" -> System.Math.Log10(v)
                     | "exp" -> System.Math.Exp(v)
                     | "sin" -> System.Math.Sin(v)
                     | "cos" -> System.Math.Cos(v)
                     | "tan" -> System.Math.Tan(v)
                     | "cbrt" -> System.Math.Cbrt(v)
                     | "sqrt" -> System.Math.Sqrt(v)
                     | _ -> v
        if result = System.Math.Floor(result) && result >= -268435456.0 && result <= 268435455.0 && not (System.Double.IsNaN result) && not (System.Double.IsInfinity result) then
            let smi = ((int64 result) <<< 3) ||| 1L
            (HL.Const smi, [])
        else
            emitHeapNumberAlloc ctx result

    | ECall(EProperty(EVar "Math", "atan2"), [ENumber yn; ENumber xn]) ->
        emitHeapNumberAlloc ctx (System.Math.Atan2(yn, xn))

    | ECall(EProperty(EVar "Math", "hypot"), [ENumber an; ENumber bn]) ->
        emitHeapNumberAlloc ctx (System.Math.Sqrt(an * an + bn * bn))

    // Math.max/min variadic: expand >2 args to nested 2-arg calls
    | ECall(EProperty(EVar "Math", "max"), args) when args.Length > 2 ->
        let rec nest = function
            | [a; b] -> ECall(EProperty(EVar "Math", "max"), [a; b])
            | a :: rest -> ECall(EProperty(EVar "Math", "max"), [a; nest rest])
            | _ -> ENumber(-infinity)
        compileExpr ctx (nest args)

    | ECall(EProperty(EVar "Math", "min"), args) when args.Length > 2 ->
        let rec nest = function
            | [a; b] -> ECall(EProperty(EVar "Math", "min"), [a; b])
            | a :: rest -> ECall(EProperty(EVar "Math", "min"), [a; nest rest])
            | _ -> ENumber(infinity)
        compileExpr ctx (nest args)

    // (Number static methods & constants removed — handled by prelude globals)
    // ========================================================================
    // Object.keys / Object.values / Object.entries (compile-time layout analysis)
    // ========================================================================
    | ECall(EProperty(EVar "Object", "keys"), [objArg]) ->
        // Object.keys(obj) -> array of enumerable property names
        // Always use runtime builtin to respect defineProperty flags
        let (objE, objPre) = compileExpr ctx objArg
        let arrTmp = fresh ctx "objKeys"
        ctx.ArrayVars <- Set.add arrTmp ctx.ArrayVars
        ctx.StringArrayVars <- Set.add arrTmp ctx.StringArrayVars
        (HL.Var arrTmp, objPre @ [HL.Set(arrTmp, HL.Builtin("obj_keys_enum", [objE]))])

    | ECall(EProperty(EVar "Object", "values"), [objArg]) ->
        // Object.values(obj) -> array of property values
        match objArg with
        | EVar objName ->
            match Map.tryFind objName ctx.ObjectLayouts with
            | Some layout ->
                let sortedSlots = layout |> Map.toList |> List.sortBy snd |> List.filter (fun (k, _) -> k <> "__proto__")
                let values = sortedSlots |> List.map (fun (k, _) -> EProperty(EVar objName, k))
                let arrTmp = fresh ctx "objVals"
                ctx.ArrayVars <- Set.add arrTmp ctx.ArrayVars
                let (arrE, arrPre) = compileExpr ctx (EArray values)
                (HL.Var arrTmp, arrPre @ [HL.Set(arrTmp, arrE)])
            | None ->
                let (objE, objPre) = compileExpr ctx (EVar objName)
                let arrTmp = fresh ctx "objVals"
                ctx.ArrayVars <- Set.add arrTmp ctx.ArrayVars
                (HL.Var arrTmp, objPre @ [HL.Set(arrTmp, HL.Builtin("obj_values", [objE]))])
        | _ ->
            let (objE, objPre) = compileExpr ctx objArg
            let arrTmp = fresh ctx "objVals"
            ctx.ArrayVars <- Set.add arrTmp ctx.ArrayVars
            (HL.Var arrTmp, objPre @ [HL.Set(arrTmp, HL.Builtin("obj_values", [objE]))])

    | ECall(EProperty(EVar "Object", "entries"), [objArg]) ->
        // Object.entries(obj) -> array of [key, value] pairs
        match objArg with
        | EVar objName ->
            match Map.tryFind objName ctx.ObjectLayouts with
            | Some layout ->
                let sortedSlots = layout |> Map.toList |> List.sortBy snd |> List.filter (fun (k, _) -> k <> "__proto__")
                let entries = sortedSlots |> List.map (fun (k, _) ->
                    EArray [EString k; EProperty(EVar objName, k)])
                let arrTmp = fresh ctx "objEntries"
                ctx.ArrayVars <- Set.add arrTmp ctx.ArrayVars
                let (arrE, arrPre) = compileExpr ctx (EArray entries)
                (HL.Var arrTmp, arrPre @ [HL.Set(arrTmp, arrE)])
            | None ->
                let (objE, objPre) = compileExpr ctx (EVar objName)
                let arrTmp = fresh ctx "objEntries"
                ctx.ArrayVars <- Set.add arrTmp ctx.ArrayVars
                (HL.Var arrTmp, objPre @ [HL.Set(arrTmp, HL.Builtin("obj_entries", [objE]))])
        | _ ->
            let (objE, objPre) = compileExpr ctx objArg
            let arrTmp = fresh ctx "objEntries"
            ctx.ArrayVars <- Set.add arrTmp ctx.ArrayVars
            (HL.Var arrTmp, objPre @ [HL.Set(arrTmp, HL.Builtin("obj_entries", [objE]))])

    // Object.assign removed: handled by prelude JS implementation

    | ECall(EProperty(EVar "Object", "create"), [ENull])
    | ECall(EProperty(EVar "Object", "create"), [ENull; _])
        when not (Set.contains "Object" ctx.Params || Set.contains "Object" ctx.Locals) ->
        // Object.create(null) -> empty object (no prototype, used for clean dictionaries)
        compileExpr ctx (EObject [])

    | ECall(EProperty(EVar "Object", "create"), [proto])
    | ECall(EProperty(EVar "Object", "create"), [proto; _])
        when not (Set.contains "Object" ctx.Params || Set.contains "Object" ctx.Locals) ->
        // Object.create(proto) -> new object with __proto__ = proto
        let objTmp = fresh ctx "crobj"
        let emptyShape = ctx.Shapes.GetOrCreate(Map.empty)
        let (allocExpr, allocPre) = emitObjAlloc ctx 8 emptyShape.Id
        let (protoExpr, protoPre) = compileExpr ctx proto
        let protoTmp = fresh ctx "crproto"
        let (nameStr, namePre) = emitStringAlloc ctx "__proto__"
        let setTmp = fresh ctx "crset"
        (HL.Var objTmp,
         allocPre @ [HL.Set(objTmp, allocExpr)] @
         protoPre @ [HL.Set(protoTmp, protoExpr)] @
         namePre @ [HL.Set(setTmp, HL.Builtin("obj_set_prop", [HL.Var objTmp; nameStr; HL.Var protoTmp]))])

    | ECall(EProperty(EVar "Array", "of"), args) ->
        // Array.of(a, b, c) -> [a, b, c]
        compileExpr ctx (EArray args)

    | ECall(EProperty(EVar "Array", "from"), [arrArg]) ->
        // Array.from(arr) -> arr.slice() (shallow copy)
        let (arrE, arrPre) = compileExpr ctx arrArg
        let tmpName = fresh ctx "fromArr"
        ctx.ArrayVars <- Set.add tmpName ctx.ArrayVars
        let (resultE, resultPre) = compileExpr ctx (ECall(EProperty(EVar tmpName, "slice"), []))
        (resultE, arrPre @ [HL.Set(tmpName, arrE)] @ resultPre)

    | ECall(EProperty(EVar "Array", "from"), [arrArg; mapFn]) ->
        // Array.from(arr, mapFn) -> arr.map(mapFn)
        // Compile as: var tmp = arr; tmp.map(mapFn)
        let (arrE, arrPre) = compileExpr ctx arrArg
        let tmpName = fresh ctx "fromArr"
        ctx.ArrayVars <- Set.add tmpName ctx.ArrayVars
        let (resultE, resultPre) = compileExpr ctx (ECall(EProperty(EVar tmpName, "map"), [mapFn]))
        (resultE, arrPre @ [HL.Set(tmpName, arrE)] @ resultPre)

    | ECall(EProperty(EVar "Date", "now"), []) ->
        // Date.now() -> current timestamp in milliseconds (compile-time constant)
        let ms = System.DateTimeOffset.UtcNow.ToUnixTimeMilliseconds()
        emitHeapNumberAlloc ctx (float ms)

    | ECall(EProperty(objExpr, "hasOwnProperty"), [propArg]) ->
        // obj.hasOwnProperty(prop) -> check if property exists via __obj_get_by_name
        let (objE, objPre) = compileExpr ctx objExpr
        let (propE, propPre) = compileExpr ctx propArg
        let valTmp = fresh ctx "hasPropVal"
        let resultTmp = fresh ctx "hasProp"
        // Check if get result is not undefined (tag 011 = 3)
        let check = HL.Op(ICmp(W64, Ne), [HL.Var valTmp; HL.Const Js.Value.Tagged.jsUndefined])
        let boolResult = HL.If(check, HL.Const(Js.Value.Tagged.Tag.True), HL.Const(Js.Value.Tagged.Tag.False))
        (HL.Var resultTmp, objPre @ propPre @ [
            HL.Set(valTmp, HL.Builtin("obj_get_by_name", [objE; propE]))
            HL.Set(resultTmp, boolResult)
        ])

    | ECall(EProperty(EVar objName, methodName), args) when Map.containsKey objName ctx.Globals ->
        // Method call on known global (Math.min, etc.)
        // Direct slot access with shape guard: if shape matches compile-time expectation,
        // use fast direct slot read; otherwise fall back to IC lookup
        let globalAddr = ctx.Globals.[objName]
        let objPtr = nativeint (Js.Value.Tagged.heapAbsolute (int32 globalAddr))
        let shapeId = Js.Object.JsObject.readShapeId objPtr
        match Js.Object.Shape.registry.GetShape(int64 shapeId) with
        | Some shape ->
            match shape.PropertyMap.TryGetValue(methodName) with
            | true, slotIdx ->
                // Compile arguments
                let (argExprs, argPres) = args |> List.map (compileExpr ctx) |> List.unzip

                let methodTmp = fresh ctx "method"

                // Fast path: direct slot read (compile-time known slot index)
                let slotConst = HL.Const (int64 slotIdx)
                let (fastGetExpr, fastGetStmts) = emitObjGet ctx (HL.Const globalAddr) slotConst

                // Slow path: IC lookup (handles shape mutation at runtime)
                let propHash = Builtins.hashPropertyName methodName
                let icAddr = ctx.ICData.Allocate(shapeId, slotIdx)
                let slowGetExpr = HL.ICGet(HL.Const globalAddr, propHash, int64 icAddr)

                // Shape guard: load runtime shape, compare to expected
                let shapeTmp = fresh ctx "gshape"
                let shapeAddr = HL.Op(IAdd W64, [HL.Const globalAddr; HL.Op(IAdd W64, [HL.HeapBase; HL.Const 4L])])
                let shapeGuard =
                    HL.If(
                        HL.Op(ICmp(W32, Eq), [HL.Load(W32, shapeAddr); HL.Const(int64 shapeId)]),
                        // Fast: direct slot read
                        HL.seqList (fastGetStmts @ [HL.Set(methodTmp, fastGetExpr)]),
                        // Slow: IC fallback
                        HL.Set(methodTmp, slowGetExpr)
                    )

                // Extract function pointer from closure
                let (funcPtr, funcPtrStmts) = emitClosureGetFunc ctx (HL.Var methodTmp)

                let allPre =
                    List.concat argPres @
                    [shapeGuard] @
                    funcPtrStmts

                // Call with closure as first argument; pass global as this
                let objTmp = fresh ctx "gthis"
                let allPre' = [HL.Set(objTmp, HL.Const globalAddr)] @ allPre
                (HL.Call(funcPtr, HL.Var objTmp :: HL.Var methodTmp :: argExprs), allPre')
            | false, _ ->
                // Method not found on global at compile time - fall back to IC
                let propHash = Builtins.hashPropertyName methodName
                let emptyShape = ctx.Shapes.GetOrCreate(Map.empty)
                let icAddr = ctx.ICData.Allocate(emptyShape.Id, 0)
                let (argExprs, argPres) = args |> List.map (compileExpr ctx) |> List.unzip
                let methodTmp = fresh ctx "method"
                let getMethodStmt = HL.Set(methodTmp, HL.ICGet(HL.Const globalAddr, propHash, int64 icAddr))
                let (funcPtr, funcPtrStmts) = emitClosureGetFunc ctx (HL.Var methodTmp)
                let objTmp = fresh ctx "gthis"
                let allPre = [HL.Set(objTmp, HL.Const globalAddr)] @ List.concat argPres @ [getMethodStmt] @ funcPtrStmts
                (HL.Call(funcPtr, HL.Var objTmp :: HL.Var methodTmp :: argExprs), allPre)
        | None ->
            // Shape not in registry - use IC lookup
            let propHash = Builtins.hashPropertyName methodName
            let emptyShape = ctx.Shapes.GetOrCreate(Map.empty)
            let icAddr = ctx.ICData.Allocate(emptyShape.Id, 0)
            let (argExprs, argPres) = args |> List.map (compileExpr ctx) |> List.unzip
            let methodTmp = fresh ctx "method"
            let getMethodStmt = HL.Set(methodTmp, HL.ICGet(HL.Const globalAddr, propHash, int64 icAddr))
            let (funcPtr, funcPtrStmts) = emitClosureGetFunc ctx (HL.Var methodTmp)
            let objTmp = fresh ctx "gthis"
            let allPre = [HL.Set(objTmp, HL.Const globalAddr)] @ List.concat argPres @ [getMethodStmt] @ funcPtrStmts
            (HL.Call(funcPtr, HL.Var objTmp :: HL.Var methodTmp :: argExprs), allPre)

    | ECall(EProperty(EArray _ as arrExpr, methodName), args)
        when (match methodName with
              | "push" | "pop" | "shift" | "unshift" | "indexOf"
              | "includes" | "reverse" | "slice" | "join" | "concat" | "fill" | "splice" | "sort" | "flat" | "flatMap"
              | "forEach" | "map" | "filter" | "reduce"
              | "find" | "findIndex" | "some" | "every"
              | "at" | "reduceRight" | "findLast" | "findLastIndex"
              | "entries" | "keys" | "values" -> true
              | _ -> false) ->
        // Array literal method call: store in temp, then dispatch as array method
        let arrTmp = fresh ctx "arrlit"
        ctx.ArrayVars <- Set.add arrTmp ctx.ArrayVars
        let (arrE, arrPre) = compileExpr ctx arrExpr
        let (resultExpr, resultPre) = compileExpr ctx (ECall(EProperty(EVar arrTmp, methodName), args))
        (resultExpr, arrPre @ [HL.Set(arrTmp, arrE)] @ resultPre)

    // ========================================================================
    // Map method dispatch
    // ========================================================================
    | ECall(EProperty(EVar mapName, "set"), [keyExpr; valExpr])
        when Set.contains mapName ctx.MapVars ->
        // map.set(key, value) -> __obj_set_prop(map, toString(key), value); increment __size; return map
        let (kE, kPre) = compileExpr ctx keyExpr
        let (vE, vPre) = compileExpr ctx valExpr
        let keyStrTmp = fresh ctx "mapkey"
        let setTmp = fresh ctx "mapset"
        // Read current __size from slot 0, increment by 1 (Smi add 8)
        let sizeTmp = fresh ctx "mapsize"
        let newSizeTmp = fresh ctx "newmapsize"
        let (sizeExpr, sizeStmts) = emitObjGet ctx (HL.Var mapName) (HL.Const 0L)
        let incrSize = HL.Op(IAdd W64, [HL.Var sizeTmp; HL.Const 8L])  // Smi increment: add (1<<3)
        let (_, setSizeStmts) = emitObjSet ctx (HL.Var mapName) (HL.Const 0L) (HL.Var newSizeTmp)
        (HL.Var mapName, kPre @ vPre @ [
            HL.Set(keyStrTmp, HL.Builtin("to_string", [kE]))
            HL.Set(setTmp, HL.Builtin("obj_set_prop", [HL.Var mapName; HL.Var keyStrTmp; vE]))
        ] @ sizeStmts @ [HL.Set(sizeTmp, sizeExpr); HL.Set(newSizeTmp, incrSize)] @ setSizeStmts)

    | ECall(EProperty(EVar mapName, "get"), [keyExpr])
        when Set.contains mapName ctx.MapVars ->
        // map.get(key) -> IC read of property named toString(key)
        // For string keys: direct IC lookup
        let (kE, kPre) = compileExpr ctx keyExpr
        match keyExpr with
        | EString keyStr ->
            // Known string key: use IC with hash
            let propHash = Builtins.hashPropertyName keyStr
            let emptyShape = ctx.Shapes.GetOrCreate(Map.empty)
            let icAddr = ctx.ICData.Allocate(emptyShape.Id, 0)
            let mapTmp = fresh ctx "mapObj"
            (HL.ICGet(HL.Var mapTmp, propHash, int64 icAddr), kPre @ [HL.Set(mapTmp, HL.Var mapName)])
        | _ ->
            // Dynamic key: convert to string and use __to_string + IC slow path
            let keyStrTmp = fresh ctx "mapkey"
            let propHash = Builtins.hashPropertyName "a"  // dummy hash, IC will miss and slow path will look up
            let emptyShape = ctx.Shapes.GetOrCreate(Map.empty)
            let icAddr = ctx.ICData.Allocate(emptyShape.Id, 0)
            let mapTmp = fresh ctx "mapObj"
            (HL.ICGet(HL.Var mapTmp, propHash, int64 icAddr), kPre @ [HL.Set(keyStrTmp, HL.Builtin("to_string", [kE])); HL.Set(mapTmp, HL.Var mapName)])

    | ECall(EProperty(EVar mapName, "has"), [keyExpr])
        when Set.contains mapName ctx.MapVars ->
        // map.has(key) -> check if property exists (IC get != undefined)
        let (kE, kPre) = compileExpr ctx keyExpr
        match keyExpr with
        | EString keyStr ->
            let propHash = Builtins.hashPropertyName keyStr
            let emptyShape = ctx.Shapes.GetOrCreate(Map.empty)
            let icAddr = ctx.ICData.Allocate(emptyShape.Id, 0)
            let mapTmp = fresh ctx "mapObj"
            let valTmp = fresh ctx "mapHasVal"
            let cmpTmp = fresh ctx "mapHasCmp"
            let resultTmp = fresh ctx "mapHasRes"
            // Read property; if undefined -> false, else -> true
            let isUndefined = HL.Op(ICmp(W64, Eq), [HL.Var valTmp; HL.Const(SpecialValues.undefinedValue())])
            (HL.Var resultTmp, kPre @ [
                HL.Set(mapTmp, HL.Var mapName)
                HL.Set(valTmp, HL.ICGet(HL.Var mapTmp, propHash, int64 icAddr))
                HL.Set(cmpTmp, isUndefined)
                // NOT: if undefined -> false(4), else true(5)
                HL.If(HL.Var cmpTmp,
                    HL.Set(resultTmp, HL.Const(SpecialValues.falseValue())),
                    HL.Set(resultTmp, HL.Const(SpecialValues.trueValue())))
            ])
        | _ ->
            // Dynamic key: for simplicity, return false
            (HL.Const(SpecialValues.falseValue()), kPre)

    | ECall(EProperty(EVar mapName, "delete"), [keyExpr])
        when Set.contains mapName ctx.MapVars ->
        // map.delete(key) -> set property to undefined, decrement __size, return true
        let (kE, kPre) = compileExpr ctx keyExpr
        let keyStrTmp = fresh ctx "mapDelKey"
        let delTmp = fresh ctx "mapDel"
        let sizeTmp = fresh ctx "mapDelSize"
        let newSizeTmp = fresh ctx "mapDelNewSize"
        let (sizeExpr, sizeStmts) = emitObjGet ctx (HL.Var mapName) (HL.Const 0L)
        let decrSize = HL.Op(IAdd W64, [HL.Var sizeTmp; HL.Const -8L])  // Smi decrement: subtract (1<<3)
        let (_, setSizeStmts) = emitObjSet ctx (HL.Var mapName) (HL.Const 0L) (HL.Var newSizeTmp)
        (HL.Const(SpecialValues.trueValue()), kPre @ [
            HL.Set(keyStrTmp, HL.Builtin("to_string", [kE]))
            HL.Set(delTmp, HL.Builtin("obj_set_prop", [HL.Var mapName; HL.Var keyStrTmp; HL.Const(SpecialValues.undefinedValue())]))
        ] @ sizeStmts @ [HL.Set(sizeTmp, sizeExpr); HL.Set(newSizeTmp, decrSize)] @ setSizeStmts)

    // ========================================================================
    // Set method dispatch
    // ========================================================================
    | ECall(EProperty(EVar setName, "add"), [valExpr])
        when Set.contains setName ctx.SetVars ->
        // set.add(value) -> __obj_set_prop(set, smiToString(value), true); increment __size
        let (vE, vPre) = compileExpr ctx valExpr
        let keyStrTmp = fresh ctx "setkey"
        let setTmp = fresh ctx "setadd"
        let sizeTmp = fresh ctx "setsize"
        let newSizeTmp = fresh ctx "newsetsize"
        let (sizeExpr, sizeStmts) = emitObjGet ctx (HL.Var setName) (HL.Const 0L)
        let incrSize = HL.Op(IAdd W64, [HL.Var sizeTmp; HL.Const 8L])
        let (_, setSizeStmts) = emitObjSet ctx (HL.Var setName) (HL.Const 0L) (HL.Var newSizeTmp)
        // Use __smi_to_string for numeric keys (most common case)
        (HL.Var setName, vPre @ [
            HL.Set(keyStrTmp, HL.Builtin("smi_to_string", [vE]))
            HL.Set(setTmp, HL.Builtin("obj_set_prop", [HL.Var setName; HL.Var keyStrTmp; HL.Const(SpecialValues.trueValue())]))
        ] @ sizeStmts @ [HL.Set(sizeTmp, sizeExpr); HL.Set(newSizeTmp, incrSize)] @ setSizeStmts)

    | ECall(EProperty(EVar setName, "has"), [valExpr])
        when Set.contains setName ctx.SetVars ->
        // set.has(value) -> check if property with key toString(value) exists
        let (vE, vPre) = compileExpr ctx valExpr
        // For numeric values, compute the key string and its hash
        let keyStr = match valExpr with ENumber n -> string (int n) | _ -> "0"
        let propHash = Builtins.hashPropertyName keyStr
        let emptyShape = ctx.Shapes.GetOrCreate(Map.empty)
        let icAddr = ctx.ICData.Allocate(emptyShape.Id, 0)
        let mapTmp = fresh ctx "setObj"
        let valTmp = fresh ctx "setHasVal"
        let cmpTmp = fresh ctx "setHasCmp"
        let resultTmp = fresh ctx "setHasRes"
        let isUndefined = HL.Op(ICmp(W64, Eq), [HL.Var valTmp; HL.Const(SpecialValues.undefinedValue())])
        (HL.Var resultTmp, vPre @ [
            HL.Set(mapTmp, HL.Var setName)
            HL.Set(valTmp, HL.ICGet(HL.Var mapTmp, propHash, int64 icAddr))
            HL.Set(cmpTmp, isUndefined)
            HL.If(HL.Var cmpTmp,
                HL.Set(resultTmp, HL.Const(SpecialValues.falseValue())),
                HL.Set(resultTmp, HL.Const(SpecialValues.trueValue())))
        ])

    | ECall(EProperty(EVar setName, "delete"), [valExpr])
        when Set.contains setName ctx.SetVars ->
        // set.delete(value) -> set property to undefined, decrement __size, return true
        let (vE, vPre) = compileExpr ctx valExpr
        let keyStrTmp = fresh ctx "setDelKey"
        let delTmp = fresh ctx "setDel"
        let sizeTmp = fresh ctx "setDelSize"
        let newSizeTmp = fresh ctx "setDelNewSize"
        let (sizeExpr, sizeStmts) = emitObjGet ctx (HL.Var setName) (HL.Const 0L)
        let decrSize = HL.Op(IAdd W64, [HL.Var sizeTmp; HL.Const -8L])
        let (_, setSizeStmts) = emitObjSet ctx (HL.Var setName) (HL.Const 0L) (HL.Var newSizeTmp)
        (HL.Const(SpecialValues.trueValue()), vPre @ [
            HL.Set(keyStrTmp, HL.Builtin("smi_to_string", [vE]))
            HL.Set(delTmp, HL.Builtin("obj_set_prop", [HL.Var setName; HL.Var keyStrTmp; HL.Const(SpecialValues.undefinedValue())]))
        ] @ sizeStmts @ [HL.Set(sizeTmp, sizeExpr); HL.Set(newSizeTmp, decrSize)] @ setSizeStmts)

    | ECall(EProperty(EVar mapName, "forEach"), [callbackExpr])
        when Set.contains mapName ctx.MapVars ->
        // map.forEach(fn) -> get keys, iterate (skip __size at index 0), call fn(value, key, map)
        let (fnE, fnPre) = compileExpr ctx callbackExpr
        let fnTmp = fresh ctx "mapForEachFn"
        let (fnPtr, fnPtrStmts) = emitClosureGetFunc ctx (HL.Var fnTmp)
        let keysTmp = fresh ctx "mapKeys"
        let lenTmp = fresh ctx "mapKeysLen"
        let iTmp = fresh ctx "mapForEachI"
        let keyTmp = fresh ctx "mapForEachKey"
        let valTmp = fresh ctx "mapForEachVal"
        let callTmp = fresh ctx "mapForEachCall"
        ctx.ArrayVars <- Set.add keysTmp ctx.ArrayVars
        let cond = HL.JsOp(JsLt, [HL.Var iTmp; HL.Var lenTmp])
        let loopBody = HL.seqList [
            HL.Set(keyTmp, HL.Builtin("arr_get", [HL.Var keysTmp; HL.Var iTmp]))
            // Get value by key name via obj_get_by_name
            HL.Set(valTmp, HL.Builtin("obj_get_by_name", [HL.Var mapName; HL.Var keyTmp]))
            HL.Set(callTmp, HL.Call(fnPtr, HL.Const(SpecialValues.undefinedValue()) :: [HL.Var valTmp; HL.Var keyTmp; HL.Var mapName]))
            HL.Set(iTmp, HL.Op(IAdd W64, [HL.Var iTmp; HL.Const 8L]))  // Smi increment
        ]
        // Start at index 1 (Smi(1) = 9) to skip __size at index 0
        let allPre = fnPre @ [HL.Set(fnTmp, fnE)] @ fnPtrStmts @
                     [HL.Set(keysTmp, HL.Builtin("obj_keys_enum", [HL.Var mapName]))] @
                     [HL.Set(lenTmp, HL.Builtin("arr_len_smi", [HL.Var keysTmp]))] @
                     [HL.Set(iTmp, HL.Const 9L)]  // Smi(1) = (1<<3)|1 = 9 — skip __size
        (HL.Const(SpecialValues.undefinedValue()), allPre @ [HL.While(cond, loopBody)])

    | ECall(EProperty(EVar setName, "forEach"), [callbackExpr])
        when Set.contains setName ctx.SetVars ->
        // set.forEach(fn) -> get keys, iterate (skip __size), call fn(value, value, set)
        let (fnE, fnPre) = compileExpr ctx callbackExpr
        let fnTmp = fresh ctx "setForEachFn"
        let (fnPtr, fnPtrStmts) = emitClosureGetFunc ctx (HL.Var fnTmp)
        let keysTmp = fresh ctx "setKeys"
        let lenTmp = fresh ctx "setKeysLen"
        let iTmp = fresh ctx "setForEachI"
        let keyTmp = fresh ctx "setForEachKey"
        let callTmp = fresh ctx "setForEachCall"
        ctx.ArrayVars <- Set.add keysTmp ctx.ArrayVars
        let cond = HL.JsOp(JsLt, [HL.Var iTmp; HL.Var lenTmp])
        let loopBody = HL.seqList [
            HL.Set(keyTmp, HL.Builtin("arr_get", [HL.Var keysTmp; HL.Var iTmp]))
            HL.Set(callTmp, HL.Call(fnPtr, HL.Const(SpecialValues.undefinedValue()) :: [HL.Var keyTmp; HL.Var keyTmp; HL.Var setName]))
            HL.Set(iTmp, HL.Op(IAdd W64, [HL.Var iTmp; HL.Const 8L]))
        ]
        // Start at index 1 (Smi(1) = 9) to skip __size at index 0
        let allPre = fnPre @ [HL.Set(fnTmp, fnE)] @ fnPtrStmts @
                     [HL.Set(keysTmp, HL.Builtin("obj_keys_enum", [HL.Var setName]))] @
                     [HL.Set(lenTmp, HL.Builtin("arr_len_smi", [HL.Var keysTmp]))] @
                     [HL.Set(iTmp, HL.Const 9L)]  // Smi(1) = 9 — skip __size
        (HL.Const(SpecialValues.undefinedValue()), allPre @ [HL.While(cond, loopBody)])

    | ECall(EProperty(EVar mapName, "clear"), [])
        when Set.contains mapName ctx.MapVars ->
        // map.clear() -> reallocate empty map object, reassign variable
        let layout = Map.ofList [("__size", 0)]
        let shape = ctx.Shapes.GetOrCreate(layout)
        let (allocExpr, allocPre) = emitObjAlloc ctx 16 shape.Id
        let smiZero = HL.Const 1L  // Smi(0)
        let (_, setStmts) = emitObjSet ctx (HL.Var mapName) (HL.Const 0L) smiZero
        (HL.Const(SpecialValues.undefinedValue()),
         allocPre @ [HL.Set(mapName, allocExpr)] @ setStmts)

    | ECall(EProperty(EVar setName, "clear"), [])
        when Set.contains setName ctx.SetVars ->
        // set.clear() -> reallocate empty set object, reassign variable
        let layout = Map.ofList [("__size", 0)]
        let shape = ctx.Shapes.GetOrCreate(layout)
        let (allocExpr, allocPre) = emitObjAlloc ctx 16 shape.Id
        let smiZero = HL.Const 1L  // Smi(0)
        let (_, setStmts) = emitObjSet ctx (HL.Var setName) (HL.Const 0L) smiZero
        (HL.Const(SpecialValues.undefinedValue()),
         allocPre @ [HL.Set(setName, allocExpr)] @ setStmts)

    // ========================================================================
    // WeakMap method dispatch
    // ========================================================================
    | ECall(EProperty(EVar wmName, "set"), [keyExpr; valExpr])
        when Set.contains wmName ctx.WeakMapVars ->
        // weakmap.set(key, value) -> convert key ptr to string, __obj_set_prop
        let (kE, kPre) = compileExpr ctx keyExpr
        let (vE, vPre) = compileExpr ctx valExpr
        let keyStrTmp = fresh ctx "wmkey"
        let setTmp = fresh ctx "wmset"
        (HL.Var wmName, kPre @ vPre @ [
            HL.Set(keyStrTmp, HL.Builtin("ptr_to_string", [kE]))
            HL.Set(setTmp, HL.Builtin("obj_set_prop", [HL.Var wmName; HL.Var keyStrTmp; vE]))
        ])

    | ECall(EProperty(EVar wmName, "get"), [keyExpr])
        when Set.contains wmName ctx.WeakMapVars ->
        // weakmap.get(key) -> convert key ptr to string, lookup
        let (kE, kPre) = compileExpr ctx keyExpr
        let keyStrTmp = fresh ctx "wmkey"
        let resultTmp = fresh ctx "wmget"
        (HL.Var resultTmp, kPre @ [
            HL.Set(keyStrTmp, HL.Builtin("ptr_to_string", [kE]))
            HL.Set(resultTmp, HL.Builtin("obj_get_by_name", [HL.Var wmName; HL.Var keyStrTmp]))
        ])

    | ECall(EProperty(EVar wmName, "has"), [keyExpr])
        when Set.contains wmName ctx.WeakMapVars ->
        // weakmap.has(key) -> convert key to string, check if not undefined
        let (kE, kPre) = compileExpr ctx keyExpr
        let keyStrTmp = fresh ctx "wmkey"
        let valTmp = fresh ctx "wmhas"
        let resultTmp = fresh ctx "wmhasRes"
        let isUndefined = HL.Op(ICmp(W64, Eq), [HL.Var valTmp; HL.Const(SpecialValues.undefinedValue())])
        (HL.Var resultTmp, kPre @ [
            HL.Set(keyStrTmp, HL.Builtin("ptr_to_string", [kE]))
            HL.Set(valTmp, HL.Builtin("obj_get_by_name", [HL.Var wmName; HL.Var keyStrTmp]))
            HL.If(isUndefined,
                HL.Set(resultTmp, HL.Const(SpecialValues.falseValue())),
                HL.Set(resultTmp, HL.Const(SpecialValues.trueValue())))
        ])

    | ECall(EProperty(EVar wmName, "delete"), [keyExpr])
        when Set.contains wmName ctx.WeakMapVars ->
        // weakmap.delete(key) -> set to undefined
        let (kE, kPre) = compileExpr ctx keyExpr
        let keyStrTmp = fresh ctx "wmkey"
        let delTmp = fresh ctx "wmdel"
        (HL.Const(SpecialValues.trueValue()), kPre @ [
            HL.Set(keyStrTmp, HL.Builtin("ptr_to_string", [kE]))
            HL.Set(delTmp, HL.Builtin("obj_set_prop", [HL.Var wmName; HL.Var keyStrTmp; HL.Const(SpecialValues.undefinedValue())]))
        ])

    // ========================================================================
    // WeakSet method dispatch
    // ========================================================================
    | ECall(EProperty(EVar wsName, "add"), [valExpr])
        when Set.contains wsName ctx.WeakSetVars ->
        // weakset.add(value) -> convert ptr to string, set to true
        let (vE, vPre) = compileExpr ctx valExpr
        let keyStrTmp = fresh ctx "wskey"
        let addTmp = fresh ctx "wsadd"
        (HL.Var wsName, vPre @ [
            HL.Set(keyStrTmp, HL.Builtin("ptr_to_string", [vE]))
            HL.Set(addTmp, HL.Builtin("obj_set_prop", [HL.Var wsName; HL.Var keyStrTmp; HL.Const(SpecialValues.trueValue())]))
        ])

    | ECall(EProperty(EVar wsName, "has"), [valExpr])
        when Set.contains wsName ctx.WeakSetVars ->
        // weakset.has(value) -> check if property exists
        let (vE, vPre) = compileExpr ctx valExpr
        let keyStrTmp = fresh ctx "wskey"
        let valTmp = fresh ctx "wshas"
        let resultTmp = fresh ctx "wshasRes"
        let isUndefined = HL.Op(ICmp(W64, Eq), [HL.Var valTmp; HL.Const(SpecialValues.undefinedValue())])
        (HL.Var resultTmp, vPre @ [
            HL.Set(keyStrTmp, HL.Builtin("ptr_to_string", [vE]))
            HL.Set(valTmp, HL.Builtin("obj_get_by_name", [HL.Var wsName; HL.Var keyStrTmp]))
            HL.If(isUndefined,
                HL.Set(resultTmp, HL.Const(SpecialValues.falseValue())),
                HL.Set(resultTmp, HL.Const(SpecialValues.trueValue())))
        ])

    | ECall(EProperty(EVar wsName, "delete"), [valExpr])
        when Set.contains wsName ctx.WeakSetVars ->
        // weakset.delete(value) -> set to undefined
        let (vE, vPre) = compileExpr ctx valExpr
        let keyStrTmp = fresh ctx "wskey"
        let delTmp = fresh ctx "wsdel"
        (HL.Const(SpecialValues.trueValue()), vPre @ [
            HL.Set(keyStrTmp, HL.Builtin("ptr_to_string", [vE]))
            HL.Set(delTmp, HL.Builtin("obj_set_prop", [HL.Var wsName; HL.Var keyStrTmp; HL.Const(SpecialValues.undefinedValue())]))
        ])

    | ECall(EProperty(EVar arrName, methodName), args)
        when Set.contains arrName ctx.ArrayVars &&
             (match methodName with
              | "push" | "pop" | "shift" | "unshift" | "indexOf"
              | "includes" | "reverse" | "slice" | "join" | "concat" | "fill" | "splice" | "sort" | "flat" | "flatMap"
              | "forEach" | "map" | "filter" | "reduce"
              | "find" | "findIndex" | "some" | "every"
              | "at" | "reduceRight" | "findLast" | "findLastIndex"
              | "entries" | "keys" | "values" -> true
              | _ -> false) ->
        // Array method dispatch: arr.method(args) using builtins
        let arrName = resolveVarName ctx arrName
        let (argExprs, argPres) = args |> List.map (compileExpr ctx) |> List.unzip
        let builtinName = sprintf "method_arr_%s" methodName
        match methodName with
        | "push" when args.Length > 1 ->
            // Multiple push: push each arg sequentially, return last result
            let pushStmts =
                argExprs |> List.mapi (fun i arg ->
                    let pre = argPres.[i]
                    let resultTmp = fresh ctx "pushret"
                    pre @ [HL.Set(resultTmp, HL.Builtin("method_arr_push", [HL.Var arrName; arg]))])
                |> List.concat
            let lastResult = fresh ctx "lastpush"
            // The last push call's result is already in the last resultTmp
            // But we need to extract it. Simplify: call push for each
            let stmts = ref []
            let lastTmp = ref ""
            for i in 0 .. argExprs.Length - 1 do
                let tmp = fresh ctx "pushret"
                stmts.Value <- stmts.Value @ argPres.[i] @ [HL.Set(tmp, HL.Builtin("method_arr_push", [HL.Var arrName; argExprs.[i]]))]
                lastTmp.Value <- tmp
            (HL.Var lastTmp.Value, stmts.Value)
        | "unshift" when args.Length > 1 ->
            // Multiple unshift: need to insert all args at position 0 in order
            // Simplest: unshift them in reverse order (so first arg ends up first)
            let stmts = ref []
            let lastTmp = ref ""
            for i in (argExprs.Length - 1) .. -1 .. 0 do
                let tmp = fresh ctx "unshiftret"
                stmts.Value <- stmts.Value @ argPres.[i] @ [HL.Set(tmp, HL.Builtin("method_arr_unshift", [HL.Var arrName; argExprs.[i]]))]
                lastTmp.Value <- tmp
            (HL.Var lastTmp.Value, stmts.Value)
        | "slice" when args.Length = 0 ->
            // slice() with no args = slice(0, length)
            let lenTmp = fresh ctx "sliceLen"
            let smiZero = HL.Const 1L  // Smi(0) = (0 << 3) | 1 = 1
            (HL.Builtin("method_arr_slice", [HL.Var arrName; smiZero; HL.Var lenTmp]),
             [HL.Set(lenTmp, HL.Builtin("arr_len_smi", [HL.Var arrName]))])
        | "slice" when args.Length = 1 ->
            // slice(start) = slice(start, length)
            let lenTmp = fresh ctx "sliceLen"
            (HL.Builtin("method_arr_slice", [HL.Var arrName; argExprs.[0]; HL.Var lenTmp]),
             List.concat argPres @ [HL.Set(lenTmp, HL.Builtin("arr_len_smi", [HL.Var arrName]))])
        | "slice" ->
            // slice(start, end)
            (HL.Builtin(builtinName, HL.Var arrName :: argExprs), List.concat argPres)
        | "join" when args.Length = 0 ->
            // join() with no args = join with undefined (default comma)
            (HL.Builtin("method_arr_join", [HL.Var arrName; HL.Const Js.Value.Tagged.jsUndefined]), [])
        | "join" ->
            // join(separator)
            (HL.Builtin("method_arr_join", [HL.Var arrName; argExprs.[0]]), List.concat argPres)
        | "concat" ->
            // concat(a, b, ...) - chain pairwise concat for array arguments
            if argExprs.Length = 0 then
                let lenTmp = fresh ctx "concatLen"
                let smiZero = HL.Const 1L
                (HL.Builtin("method_arr_slice", [HL.Var arrName; smiZero; HL.Var lenTmp]),
                 [HL.Set(lenTmp, HL.Builtin("arr_len_smi", [HL.Var arrName]))])
            else
                let allPre = List.concat argPres
                let accTmp = fresh ctx "concatAcc"
                let mutable pre = allPre @ [HL.Set(accTmp, HL.Var arrName)]
                for argE in argExprs do
                    pre <- pre @ [HL.Set(accTmp, HL.Builtin("method_arr_concat", [HL.Var accTmp; argE]))]
                (HL.Var accTmp, pre)
        | "fill" ->
            // fill(value) - fill array with value, returns array
            (HL.Builtin("method_arr_fill", [HL.Var arrName; argExprs.[0]]), List.concat argPres)
        | "splice" when args.Length >= 2 ->
            // splice(start, deleteCount) - remove elements, return removed array
            (HL.Builtin("method_arr_splice", [HL.Var arrName; argExprs.[0]; argExprs.[1]]), List.concat argPres)
        | "splice" when args.Length = 1 ->
            // splice(start) - remove from start to end
            let lenTmp = fresh ctx "spliceLen"
            (HL.Builtin("method_arr_splice", [HL.Var arrName; argExprs.[0]; HL.Var lenTmp]),
             List.concat argPres @ [HL.Set(lenTmp, HL.Builtin("arr_len_smi", [HL.Var arrName]))])
        | "sort" ->
            // sort() - numeric sort in-place (no comparator support yet)
            (HL.Builtin("method_arr_sort_numeric", [HL.Var arrName]), List.concat argPres)
        | "flat" ->
            // flat() - flatten one level of nested arrays
            (HL.Builtin("method_arr_flat", [HL.Var arrName]), List.concat argPres)

        | "flatMap" ->
            // arr.flatMap(fn) -> for each elem, call fn(elem) which returns array, flatten one level
            let fnTmp = fresh ctx "fmFn"
            let (fnPtr, fnPtrStmts) = emitClosureGetFunc ctx (HL.Var fnTmp)
            let lenTmp = fresh ctx "len"
            let resultArr = fresh ctx "fmResult"
            let iTmp = fresh ctx "i"
            let elemTmp = fresh ctx "elem"
            let subArrTmp = fresh ctx "sub"
            let subLenTmp = fresh ctx "subLen"
            let jTmp = fresh ctx "j"
            let subElemTmp = fresh ctx "subElem"
            let innerBody = HL.seqList [
                HL.Set(subElemTmp, HL.Builtin("arr_get", [HL.Var subArrTmp; HL.Var jTmp]))
                HL.Set(fresh ctx "_", HL.Builtin("method_arr_push", [HL.Var resultArr; HL.Var subElemTmp]))
                HL.Set(jTmp, HL.Op(IAdd W64, [HL.Var jTmp; HL.Const 8L]))
            ]
            let outerBody = HL.seqList [
                HL.Set(elemTmp, HL.Builtin("arr_get", [HL.Var arrName; HL.Var iTmp]))
                HL.Set(subArrTmp, HL.Call(fnPtr, jsUndefined :: [HL.Var fnTmp; HL.Var elemTmp]))
                HL.Set(subLenTmp, HL.Builtin("arr_len_smi", [HL.Var subArrTmp]))
                HL.Set(jTmp, HL.Const 1L)  // Smi(0)
                HL.While(HL.JsOp(JsLt, [HL.Var jTmp; HL.Var subLenTmp]), innerBody)
                HL.Set(iTmp, HL.Op(IAdd W64, [HL.Var iTmp; HL.Const 8L]))
            ]
            let allPre =
                List.concat argPres @
                [HL.Set(fnTmp, argExprs.[0])] @
                fnPtrStmts @
                [HL.Set(lenTmp, HL.Builtin("arr_len_smi", [HL.Var arrName]))] @
                [HL.Set(resultArr, HL.Builtin("arr_alloc", [HL.Var lenTmp]))] @
                [HL.Set(fresh ctx "_", HL.Builtin("small_arr_set_len", [HL.Var resultArr; HL.Const 0L]))] @
                [HL.Set(iTmp, HL.Const 1L)]
            ctx.ArrayVars <- Set.add resultArr ctx.ArrayVars
            (HL.Var resultArr, allPre @ [HL.While(HL.JsOp(JsLt, [HL.Var iTmp; HL.Var lenTmp]), outerBody)])

        // =====================================================================
        // Higher-order array methods: inline expansion with CallIndirect
        // =====================================================================

        | "forEach" ->
            // arr.forEach(fn) → loop calling fn(elem) for each element
            let fnTmp = fresh ctx "forEachFn"
            let (fnPtr, fnPtrStmts) = emitClosureGetFunc ctx (HL.Var fnTmp)
            let lenTmp = fresh ctx "len"
            let iTmp = fresh ctx "i"
            let elemTmp = fresh ctx "elem"
            let callRes = fresh ctx "feres"
            let loopBody = HL.seqList [
                HL.Set(elemTmp, HL.Builtin("arr_get", [HL.Var arrName; HL.Var iTmp]))
                HL.Set(callRes, HL.Call(fnPtr, jsUndefined :: [HL.Var fnTmp; HL.Var elemTmp]))
                HL.Set(iTmp, HL.Op(IAdd W64, [HL.Var iTmp; HL.Const 8L]))
            ]
            let cond = HL.JsOp(JsLt, [HL.Var iTmp; HL.Var lenTmp])
            let allPre =
                List.concat argPres @
                [HL.Set(fnTmp, argExprs.[0])] @
                fnPtrStmts @
                [HL.Set(lenTmp, HL.Builtin("arr_len_smi", [HL.Var arrName]))] @
                [HL.Set(iTmp, HL.Const 1L)]  // Smi(0) = 1
            (HL.Const Js.Value.Tagged.jsUndefined, allPre @ [HL.While(cond, loopBody)])

        | "map" ->
            // arr.map(fn) → new array with fn(elem) for each element
            let fnTmp = fresh ctx "mapFn"
            let (fnPtr, fnPtrStmts) = emitClosureGetFunc ctx (HL.Var fnTmp)
            let lenTmp = fresh ctx "len"
            let resultArr = fresh ctx "mapResult"
            let iTmp = fresh ctx "i"
            let elemTmp = fresh ctx "elem"
            let mappedTmp = fresh ctx "mapped"
            let loopBody = HL.seqList [
                HL.Set(elemTmp, HL.Builtin("arr_get", [HL.Var arrName; HL.Var iTmp]))
                HL.Set(mappedTmp, HL.Call(fnPtr, jsUndefined :: [HL.Var fnTmp; HL.Var elemTmp]))
                HL.Set(fresh ctx "_", HL.Builtin("arr_set", [HL.Var resultArr; HL.Var iTmp; HL.Var mappedTmp]))
                HL.Set(iTmp, HL.Op(IAdd W64, [HL.Var iTmp; HL.Const 8L]))
            ]
            let cond = HL.JsOp(JsLt, [HL.Var iTmp; HL.Var lenTmp])
            let allPre =
                List.concat argPres @
                [HL.Set(fnTmp, argExprs.[0])] @
                fnPtrStmts @
                [HL.Set(lenTmp, HL.Builtin("arr_len_smi", [HL.Var arrName]))] @
                [HL.Set(resultArr, HL.Builtin("arr_alloc", [HL.Var lenTmp]))] @
                [HL.Set(iTmp, HL.Const 1L)]
            // Track result as array var for chaining
            ctx.ArrayVars <- Set.add resultArr ctx.ArrayVars
            (HL.Var resultArr, allPre @ [HL.While(cond, loopBody)])

        | "filter" ->
            // arr.filter(fn) → new array with elements where fn(elem) is truthy
            let fnTmp = fresh ctx "filterFn"
            let (fnPtr, fnPtrStmts) = emitClosureGetFunc ctx (HL.Var fnTmp)
            let lenTmp = fresh ctx "len"
            let resultArr = fresh ctx "filterResult"
            let iTmp = fresh ctx "i"
            let elemTmp = fresh ctx "elem"
            let testTmp = fresh ctx "test"
            let loopBody = HL.seqList [
                HL.Set(elemTmp, HL.Builtin("arr_get", [HL.Var arrName; HL.Var iTmp]))
                HL.Set(testTmp, HL.Call(fnPtr, jsUndefined :: [HL.Var fnTmp; HL.Var elemTmp]))
                // If test is truthy (not false=4, not undefined=3, not null=2, not 0=Smi(0)=1)
                // Simple check: test != false(4) and test != Smi(0)=1
                HL.If(HL.Builtin("js_not", [HL.Builtin("js_not", [HL.Var testTmp])]),
                    HL.Set(fresh ctx "_", HL.Builtin("method_arr_push", [HL.Var resultArr; HL.Var elemTmp])),
                    HL.seqList [])
                HL.Set(iTmp, HL.Op(IAdd W64, [HL.Var iTmp; HL.Const 8L]))
            ]
            let cond = HL.JsOp(JsLt, [HL.Var iTmp; HL.Var lenTmp])
            // Allocate result array with same capacity as input (length set to 0)
            // This prevents push from writing beyond allocated space
            let allPre =
                List.concat argPres @
                [HL.Set(fnTmp, argExprs.[0])] @
                fnPtrStmts @
                [HL.Set(lenTmp, HL.Builtin("arr_len_smi", [HL.Var arrName]))] @
                [HL.Set(resultArr, HL.Builtin("arr_alloc", [HL.Var lenTmp]))] @
                [HL.Set(fresh ctx "_", HL.Builtin("small_arr_set_len", [HL.Var resultArr; HL.Const 0L]))] @
                [HL.Set(iTmp, HL.Const 1L)]
            ctx.ArrayVars <- Set.add resultArr ctx.ArrayVars
            (HL.Var resultArr, allPre @ [HL.While(cond, loopBody)])

        | "reduce" ->
            // arr.reduce(fn, init) → accumulated result
            let fnTmp = fresh ctx "reduceFn"
            let (fnPtr, fnPtrStmts) = emitClosureGetFunc ctx (HL.Var fnTmp)
            let lenTmp = fresh ctx "len"
            let accTmp = fresh ctx "acc"
            let iTmp = fresh ctx "i"
            let elemTmp = fresh ctx "elem"
            let loopBody = HL.seqList [
                HL.Set(elemTmp, HL.Builtin("arr_get", [HL.Var arrName; HL.Var iTmp]))
                HL.Set(accTmp, HL.Call(fnPtr, jsUndefined :: [HL.Var fnTmp; HL.Var accTmp; HL.Var elemTmp]))
                HL.Set(iTmp, HL.Op(IAdd W64, [HL.Var iTmp; HL.Const 8L]))
            ]
            let cond = HL.JsOp(JsLt, [HL.Var iTmp; HL.Var lenTmp])
            // Initial value is second argument
            let initVal = if argExprs.Length > 1 then argExprs.[1] else HL.Const Js.Value.Tagged.jsUndefined
            let allPre =
                List.concat argPres @
                [HL.Set(fnTmp, argExprs.[0])] @
                fnPtrStmts @
                [HL.Set(lenTmp, HL.Builtin("arr_len_smi", [HL.Var arrName]))] @
                [HL.Set(accTmp, initVal)] @
                [HL.Set(iTmp, HL.Const 1L)]
            (HL.Var accTmp, allPre @ [HL.While(cond, loopBody)])

        | "find" ->
            // arr.find(fn) → first element where fn(elem) is truthy, or undefined
            let fnTmp = fresh ctx "findFn"
            let (fnPtr, fnPtrStmts) = emitClosureGetFunc ctx (HL.Var fnTmp)
            let lenTmp = fresh ctx "len"
            let resultTmp = fresh ctx "findResult"
            let iTmp = fresh ctx "i"
            let elemTmp = fresh ctx "elem"
            let testTmp = fresh ctx "test"
            let loopBody = HL.seqList [
                HL.Set(elemTmp, HL.Builtin("arr_get", [HL.Var arrName; HL.Var iTmp]))
                HL.Set(testTmp, HL.Call(fnPtr, jsUndefined :: [HL.Var fnTmp; HL.Var elemTmp]))
                HL.If(HL.Builtin("js_not", [HL.Builtin("js_not", [HL.Var testTmp])]),
                    HL.seqList [
                        HL.Set(resultTmp, HL.Var elemTmp)
                        HL.Set(iTmp, HL.Var lenTmp)  // Break out of loop by setting i = len
                    ],
                    HL.seqList [])
                HL.Set(iTmp, HL.Op(IAdd W64, [HL.Var iTmp; HL.Const 8L]))
            ]
            let cond = HL.JsOp(JsLt, [HL.Var iTmp; HL.Var lenTmp])
            let allPre =
                List.concat argPres @
                [HL.Set(fnTmp, argExprs.[0])] @
                fnPtrStmts @
                [HL.Set(lenTmp, HL.Builtin("arr_len_smi", [HL.Var arrName]))] @
                [HL.Set(resultTmp, HL.Const Js.Value.Tagged.jsUndefined)] @
                [HL.Set(iTmp, HL.Const 1L)]
            (HL.Var resultTmp, allPre @ [HL.While(cond, loopBody)])

        | "findIndex" ->
            // arr.findIndex(fn) → index of first element where fn(elem) is truthy, or -1
            let fnTmp = fresh ctx "findIdxFn"
            let (fnPtr, fnPtrStmts) = emitClosureGetFunc ctx (HL.Var fnTmp)
            let lenTmp = fresh ctx "len"
            let resultTmp = fresh ctx "findIdxResult"
            let iTmp = fresh ctx "i"
            let elemTmp = fresh ctx "elem"
            let testTmp = fresh ctx "test"
            let smiNeg1 = HL.Const ((-1L <<< 3) ||| 1L)  // Smi(-1)
            let loopBody = HL.seqList [
                HL.Set(elemTmp, HL.Builtin("arr_get", [HL.Var arrName; HL.Var iTmp]))
                HL.Set(testTmp, HL.Call(fnPtr, jsUndefined :: [HL.Var fnTmp; HL.Var elemTmp]))
                HL.If(HL.Builtin("js_not", [HL.Builtin("js_not", [HL.Var testTmp])]),
                    HL.seqList [
                        // Convert loop index (Smi) to 0-based: idx = (i - 1) / 8 then Smi encode
                        // Actually i is already a Smi loop index. Convert: (i >> 3) is raw index, then re-encode
                        // Simpler: i is the Smi index directly, with offset.
                        // i starts at Smi(0)=1, increments by 8 (Smi step).
                        // To get the element index as Smi: i itself IS the Smi for that index.
                        // Wait: Smi(0)=1, Smi(1)=9, Smi(2)=17...
                        // The index value we want as Smi: subtract 1 from i to get Smi(0) for first, etc.
                        // No: Smi(n) = (n << 3) | 1. So Smi(0)=1, Smi(1)=9. i starts at 1 (Smi 0).
                        // The raw index = (i - 1) / 8 = (i >>> 3). Then Smi encode: ((i>>>3) << 3) | 1 = i.
                        // So i IS already the correct Smi index. We just use i directly.
                        HL.Set(resultTmp, HL.Var iTmp)
                        HL.Set(iTmp, HL.Var lenTmp)  // Break
                    ],
                    HL.seqList [])
                HL.Set(iTmp, HL.Op(IAdd W64, [HL.Var iTmp; HL.Const 8L]))
            ]
            let cond = HL.JsOp(JsLt, [HL.Var iTmp; HL.Var lenTmp])
            let allPre =
                List.concat argPres @
                [HL.Set(fnTmp, argExprs.[0])] @
                fnPtrStmts @
                [HL.Set(lenTmp, HL.Builtin("arr_len_smi", [HL.Var arrName]))] @
                [HL.Set(resultTmp, smiNeg1)] @
                [HL.Set(iTmp, HL.Const 1L)]
            (HL.Var resultTmp, allPre @ [HL.While(cond, loopBody)])

        | "some" ->
            // arr.some(fn) → true if fn(elem) is truthy for any element
            let fnTmp = fresh ctx "someFn"
            let (fnPtr, fnPtrStmts) = emitClosureGetFunc ctx (HL.Var fnTmp)
            let lenTmp = fresh ctx "len"
            let resultTmp = fresh ctx "someResult"
            let iTmp = fresh ctx "i"
            let elemTmp = fresh ctx "elem"
            let testTmp = fresh ctx "test"
            let loopBody = HL.seqList [
                HL.Set(elemTmp, HL.Builtin("arr_get", [HL.Var arrName; HL.Var iTmp]))
                HL.Set(testTmp, HL.Call(fnPtr, jsUndefined :: [HL.Var fnTmp; HL.Var elemTmp]))
                HL.If(HL.Builtin("js_not", [HL.Builtin("js_not", [HL.Var testTmp])]),
                    HL.seqList [
                        HL.Set(resultTmp, HL.Const(SpecialValues.trueValue()))
                        HL.Set(iTmp, HL.Var lenTmp)  // Break
                    ],
                    HL.seqList [])
                HL.Set(iTmp, HL.Op(IAdd W64, [HL.Var iTmp; HL.Const 8L]))
            ]
            let cond = HL.JsOp(JsLt, [HL.Var iTmp; HL.Var lenTmp])
            let allPre =
                List.concat argPres @
                [HL.Set(fnTmp, argExprs.[0])] @
                fnPtrStmts @
                [HL.Set(lenTmp, HL.Builtin("arr_len_smi", [HL.Var arrName]))] @
                [HL.Set(resultTmp, HL.Const(SpecialValues.falseValue()))] @
                [HL.Set(iTmp, HL.Const 1L)]
            (HL.Var resultTmp, allPre @ [HL.While(cond, loopBody)])

        | "every" ->
            // arr.every(fn) → true if fn(elem) is truthy for all elements
            let fnTmp = fresh ctx "everyFn"
            let (fnPtr, fnPtrStmts) = emitClosureGetFunc ctx (HL.Var fnTmp)
            let lenTmp = fresh ctx "len"
            let resultTmp = fresh ctx "everyResult"
            let iTmp = fresh ctx "i"
            let elemTmp = fresh ctx "elem"
            let testTmp = fresh ctx "test"
            let loopBody = HL.seqList [
                HL.Set(elemTmp, HL.Builtin("arr_get", [HL.Var arrName; HL.Var iTmp]))
                HL.Set(testTmp, HL.Call(fnPtr, jsUndefined :: [HL.Var fnTmp; HL.Var elemTmp]))
                HL.If(HL.Builtin("js_not", [HL.Builtin("js_not", [HL.Var testTmp])]),
                    HL.seqList [],  // truthy - continue
                    HL.seqList [
                        HL.Set(resultTmp, HL.Const(SpecialValues.falseValue()))
                        HL.Set(iTmp, HL.Var lenTmp)  // Break
                    ])
                HL.Set(iTmp, HL.Op(IAdd W64, [HL.Var iTmp; HL.Const 8L]))
            ]
            let cond = HL.JsOp(JsLt, [HL.Var iTmp; HL.Var lenTmp])
            let allPre =
                List.concat argPres @
                [HL.Set(fnTmp, argExprs.[0])] @
                fnPtrStmts @
                [HL.Set(lenTmp, HL.Builtin("arr_len_smi", [HL.Var arrName]))] @
                [HL.Set(resultTmp, HL.Const(SpecialValues.trueValue()))] @
                [HL.Set(iTmp, HL.Const 1L)]
            (HL.Var resultTmp, allPre @ [HL.While(cond, loopBody)])

        | "at" ->
            // arr.at(idx) -> negative index support
            let (idxExpr, idxPre) = if argExprs.Length > 0 then (argExprs.[0], List.concat argPres) else (HL.Const 1L, [])
            let idxTmp = fresh ctx "atIdx"
            let lenTmp = fresh ctx "atLen"
            let resultTmp = fresh ctx "atResult"
            let adjTmp = fresh ctx "atAdj"
            let negCheck = fresh ctx "atNeg"
            // Check if idx is negative: compute adjusted = idx + len
            let allPre = idxPre @ [
                HL.Set(idxTmp, idxExpr)
                HL.Set(lenTmp, HL.Builtin("arr_len_smi", [HL.Var arrName]))
                // If idx < 0, use idx + len, else use idx
                HL.Set(negCheck, HL.JsOp(JsOp.JsLt, [HL.Var idxTmp; HL.Const 1L]))  // idx < Smi(0)
                HL.Set(adjTmp, HL.Op(IAdd W64, [HL.Var idxTmp; HL.Op(ISub W64, [HL.Var lenTmp; HL.Const 1L])]))  // Smi add: idx + len
                HL.Set(idxTmp, HL.If(HL.Var negCheck, HL.Var adjTmp, HL.Var idxTmp))
                HL.Set(resultTmp, HL.Builtin("arr_get", [HL.Var arrName; HL.Var idxTmp]))
            ]
            (HL.Var resultTmp, allPre)

        | "reduceRight" ->
            // arr.reduceRight(fn, init) -> iterate from end to start
            let fnTmp = fresh ctx "reduceRFn"
            let (fnPtr, fnPtrStmts) = emitClosureGetFunc ctx (HL.Var fnTmp)
            let lenTmp = fresh ctx "len"
            let accTmp = fresh ctx "acc"
            let iTmp = fresh ctx "i"
            let elemTmp = fresh ctx "elem"
            let loopBody = HL.seqList [
                HL.Set(iTmp, HL.Op(ISub W64, [HL.Var iTmp; HL.Const 8L]))  // decrement Smi
                HL.Set(elemTmp, HL.Builtin("arr_get", [HL.Var arrName; HL.Var iTmp]))
                HL.Set(accTmp, HL.Call(fnPtr, jsUndefined :: [HL.Var fnTmp; HL.Var accTmp; HL.Var elemTmp]))
            ]
            // Loop while i > 0 (Smi 0 = 1), i.e. i >= Smi(1) = 9
            let cond = HL.JsOp(JsOp.JsGt, [HL.Var iTmp; HL.Const 1L])
            let initVal = if argExprs.Length > 1 then argExprs.[1] else HL.Const Js.Value.Tagged.jsUndefined
            let allPre =
                List.concat argPres @
                [HL.Set(fnTmp, argExprs.[0])] @
                fnPtrStmts @
                [HL.Set(lenTmp, HL.Builtin("arr_len_smi", [HL.Var arrName]))] @
                [HL.Set(accTmp, initVal)] @
                [HL.Set(iTmp, HL.Var lenTmp)]  // start at len, will decrement before first access
            (HL.Var accTmp, allPre @ [HL.While(cond, loopBody)])

        | "findLast" ->
            // arr.findLast(fn) -> last element where fn(elem) is truthy
            let fnTmp = fresh ctx "findLastFn"
            let (fnPtr, fnPtrStmts) = emitClosureGetFunc ctx (HL.Var fnTmp)
            let lenTmp = fresh ctx "len"
            let resultTmp = fresh ctx "findLastResult"
            let iTmp = fresh ctx "i"
            let elemTmp = fresh ctx "elem"
            let testTmp = fresh ctx "test"
            let loopBody = HL.seqList [
                HL.Set(iTmp, HL.Op(ISub W64, [HL.Var iTmp; HL.Const 8L]))
                HL.Set(elemTmp, HL.Builtin("arr_get", [HL.Var arrName; HL.Var iTmp]))
                HL.Set(testTmp, HL.Call(fnPtr, jsUndefined :: [HL.Var fnTmp; HL.Var elemTmp]))
                HL.If(HL.Builtin("js_not", [HL.Builtin("js_not", [HL.Var testTmp])]),
                    HL.seqList [
                        HL.Set(resultTmp, HL.Var elemTmp)
                        HL.Set(iTmp, HL.Const 1L)  // Break by setting i to Smi(0)
                    ],
                    HL.seqList [])
            ]
            let cond = HL.JsOp(JsOp.JsGt, [HL.Var iTmp; HL.Const 1L])
            let allPre =
                List.concat argPres @
                [HL.Set(fnTmp, argExprs.[0])] @
                fnPtrStmts @
                [HL.Set(lenTmp, HL.Builtin("arr_len_smi", [HL.Var arrName]))] @
                [HL.Set(resultTmp, HL.Const Js.Value.Tagged.jsUndefined)] @
                [HL.Set(iTmp, HL.Var lenTmp)]
            (HL.Var resultTmp, allPre @ [HL.While(cond, loopBody)])

        | "findLastIndex" ->
            // arr.findLastIndex(fn) -> index of last element where fn(elem) is truthy
            let fnTmp = fresh ctx "findLastIdxFn"
            let (fnPtr, fnPtrStmts) = emitClosureGetFunc ctx (HL.Var fnTmp)
            let lenTmp = fresh ctx "len"
            let resultTmp = fresh ctx "findLastIdxResult"
            let iTmp = fresh ctx "i"
            let elemTmp = fresh ctx "elem"
            let testTmp = fresh ctx "test"
            let smiNeg1 = HL.Const ((-1L <<< 3) ||| 1L)
            let loopBody = HL.seqList [
                HL.Set(iTmp, HL.Op(ISub W64, [HL.Var iTmp; HL.Const 8L]))
                HL.Set(elemTmp, HL.Builtin("arr_get", [HL.Var arrName; HL.Var iTmp]))
                HL.Set(testTmp, HL.Call(fnPtr, jsUndefined :: [HL.Var fnTmp; HL.Var elemTmp]))
                HL.If(HL.Builtin("js_not", [HL.Builtin("js_not", [HL.Var testTmp])]),
                    HL.seqList [
                        HL.Set(resultTmp, HL.Var iTmp)  // i IS the Smi index
                        HL.Set(iTmp, HL.Const 1L)  // Break
                    ],
                    HL.seqList [])
            ]
            let cond = HL.JsOp(JsOp.JsGt, [HL.Var iTmp; HL.Const 1L])
            let allPre =
                List.concat argPres @
                [HL.Set(fnTmp, argExprs.[0])] @
                fnPtrStmts @
                [HL.Set(lenTmp, HL.Builtin("arr_len_smi", [HL.Var arrName]))] @
                [HL.Set(resultTmp, smiNeg1)] @
                [HL.Set(iTmp, HL.Var lenTmp)]
            (HL.Var resultTmp, allPre @ [HL.While(cond, loopBody)])

        | "keys" ->
            // arr.keys() -> new array [0, 1, 2, ..., len-1] as Smis
            let lenTmp = fresh ctx "len"
            let resultArr = fresh ctx "keysResult"
            let iTmp = fresh ctx "i"
            let elemTmp = fresh ctx "keyElem"
            let cond = HL.JsOp(JsLt, [HL.Var iTmp; HL.Var lenTmp])
            let loopBody = HL.seqList [
                HL.Set(elemTmp, HL.Builtin("method_arr_push", [HL.Var resultArr; HL.Var iTmp]))
                HL.Set(iTmp, HL.Op(IAdd W64, [HL.Var iTmp; HL.Const 8L]))
            ]
            let allPre =
                List.concat argPres @
                [HL.Set(lenTmp, HL.Builtin("arr_len_smi", [HL.Var arrName]))] @
                [HL.Set(resultArr, HL.Builtin("arr_alloc", [HL.Const 1L]))] @
                [HL.Set(iTmp, HL.Const 1L)]
            ctx.ArrayVars <- Set.add resultArr ctx.ArrayVars
            (HL.Var resultArr, allPre @ [HL.While(cond, loopBody)])

        | "values" ->
            // arr.values() -> copy of array elements
            let lenTmp = fresh ctx "len"
            let resultArr = fresh ctx "valuesResult"
            let iTmp = fresh ctx "i"
            let elemTmp = fresh ctx "valElem"
            let pushTmp = fresh ctx "pushVal"
            let cond = HL.JsOp(JsLt, [HL.Var iTmp; HL.Var lenTmp])
            let loopBody = HL.seqList [
                HL.Set(elemTmp, HL.Builtin("arr_get", [HL.Var arrName; HL.Var iTmp]))
                HL.Set(pushTmp, HL.Builtin("method_arr_push", [HL.Var resultArr; HL.Var elemTmp]))
                HL.Set(iTmp, HL.Op(IAdd W64, [HL.Var iTmp; HL.Const 8L]))
            ]
            let allPre =
                List.concat argPres @
                [HL.Set(lenTmp, HL.Builtin("arr_len_smi", [HL.Var arrName]))] @
                [HL.Set(resultArr, HL.Builtin("arr_alloc", [HL.Const 1L]))] @
                [HL.Set(iTmp, HL.Const 1L)]
            ctx.ArrayVars <- Set.add resultArr ctx.ArrayVars
            (HL.Var resultArr, allPre @ [HL.While(cond, loopBody)])

        | "entries" ->
            // arr.entries() -> array of [index, value] pairs
            let lenTmp = fresh ctx "len"
            let resultArr = fresh ctx "entriesResult"
            let iTmp = fresh ctx "i"
            let elemTmp = fresh ctx "entryElem"
            let pairArr = fresh ctx "pair"
            let pushTmp = fresh ctx "pushEntry"
            let pushTmp2 = fresh ctx "pushEntry2"
            let pushTmp3 = fresh ctx "pushEntry3"
            let cond = HL.JsOp(JsLt, [HL.Var iTmp; HL.Var lenTmp])
            let loopBody = HL.seqList [
                HL.Set(elemTmp, HL.Builtin("arr_get", [HL.Var arrName; HL.Var iTmp]))
                HL.Set(pairArr, HL.Builtin("arr_alloc", [HL.Const 1L]))
                // Push [index, value] order (JS spec)
                HL.Set(pushTmp2, HL.Builtin("method_arr_push", [HL.Var pairArr; HL.Var iTmp]))     // index
                HL.Set(pushTmp3, HL.Builtin("method_arr_push", [HL.Var pairArr; HL.Var elemTmp]))   // value
                HL.Set(pushTmp, HL.Builtin("method_arr_push", [HL.Var resultArr; HL.Var pairArr]))
                HL.Set(iTmp, HL.Op(IAdd W64, [HL.Var iTmp; HL.Const 8L]))
            ]
            let allPre =
                List.concat argPres @
                [HL.Set(lenTmp, HL.Builtin("arr_len_smi", [HL.Var arrName]))] @
                [HL.Set(resultArr, HL.Builtin("arr_alloc", [HL.Const 1L]))] @
                [HL.Set(iTmp, HL.Const 1L)]
            ctx.ArrayVars <- Set.add resultArr ctx.ArrayVars
            (HL.Var resultArr, allPre @ [HL.While(cond, loopBody)])

        | "indexOf" when args.Length >= 2 ->
            // indexOf(elem, fromIndex)
            (HL.Builtin("method_arr_indexOf_from", [HL.Var arrName; argExprs.[0]; argExprs.[1]]), List.concat argPres)
        | _ ->
            (HL.Builtin(builtinName, HL.Var arrName :: argExprs), List.concat argPres)

    // RegExp method dispatch: re.test(str), re.exec(str)
    | ECall(EProperty(reExpr, "test"), [strArg])
        when (match reExpr with ERegex _ -> true | EVar v -> Set.contains v ctx.RegExpVars | _ -> false) ->
        let (reE, rePre) = compileExpr ctx reExpr
        let reTmp = fresh ctx "re"
        let (strE, strPre) = compileExpr ctx strArg
        let strTmp = fresh ctx "str"
        let resultExpr = HL.Builtin("regex_test", [HL.Var reTmp; HL.Var strTmp])
        (resultExpr, rePre @ [HL.Set(reTmp, reE)] @ strPre @ [HL.Set(strTmp, strE)])

    | ECall(EProperty(reExpr, "exec"), [strArg])
        when (match reExpr with ERegex _ -> true | EVar v -> Set.contains v ctx.RegExpVars | _ -> false) ->
        let (reE, rePre) = compileExpr ctx reExpr
        let reTmp = fresh ctx "re"
        let (strE, strPre) = compileExpr ctx strArg
        let strTmp = fresh ctx "str"
        let resultTmp = fresh ctx "execResult"
        let resultExpr = HL.Builtin("regex_exec_from", [HL.Var reTmp; HL.Var strTmp; HL.Const 0L])
        ctx.ArrayVars <- Set.add resultTmp ctx.ArrayVars
        (HL.Var resultTmp, rePre @ [HL.Set(reTmp, reE)] @ strPre @ [HL.Set(strTmp, strE); HL.Set(resultTmp, resultExpr)])

    // RegExp .source property: read sourceOffset from regex header byte 12
    | EProperty(reExpr, "source")
        when (match reExpr with ERegex _ -> true | EVar v -> Set.contains v ctx.RegExpVars | _ -> false) ->
        let (reE, rePre) = compileExpr ctx reExpr
        let reTmp = fresh ctx "reSrc"
        // sourceOffset is stored as a 32-bit heap offset at byte 12 of the regex object
        let reAddr = HL.Op(IAdd W64, [HL.Var reTmp; HL.HeapBase])
        let srcOff = HL.Load(W32, HL.Op(IAdd W64, [reAddr; HL.Const 12L]))
        // srcOff is a compressed pointer (heap offset), already a valid tagged string value
        (srcOff, rePre @ [HL.Set(reTmp, reE)])

    // String methods with regex args: str.match(re), str.replace(re, repl), str.search(re)
    | ECall(EProperty(strExpr, "match"), [reArg])
        when (match strExpr with EString _ -> true | EVar v -> Set.contains v ctx.StringVars | _ -> false) &&
             (match reArg with ERegex _ -> true | EVar v -> Set.contains v ctx.RegExpVars | _ -> false) ->
        let (strE, strPre) = compileExpr ctx strExpr
        let strTmp = fresh ctx "str"
        let (reE, rePre) = compileExpr ctx reArg
        let reTmp = fresh ctx "re"
        let resultTmp = fresh ctx "matchResult"
        let resultExpr = HL.Builtin("str_match_re", [HL.Var strTmp; HL.Var reTmp])
        ctx.ArrayVars <- Set.add resultTmp ctx.ArrayVars
        (HL.Var resultTmp, strPre @ [HL.Set(strTmp, strE)] @ rePre @ [HL.Set(reTmp, reE); HL.Set(resultTmp, resultExpr)])

    | ECall(EProperty(strExpr, "replace"), [reArg; replArg])
        when (match strExpr with EString _ -> true | EVar v -> Set.contains v ctx.StringVars | _ -> false) &&
             (match reArg with ERegex _ -> true | EVar v -> Set.contains v ctx.RegExpVars | _ -> false) &&
             (match replArg with EString _ -> true | EVar v -> Set.contains v ctx.StringVars | _ -> false) ->
        let (strE, strPre) = compileExpr ctx strExpr
        let strTmp = fresh ctx "str"
        let (reE, rePre) = compileExpr ctx reArg
        let reTmp = fresh ctx "re"
        let (replE, replPre) = compileExpr ctx replArg
        let replTmp = fresh ctx "repl"
        let resultTmp = fresh ctx "replResult"
        let resultExpr = HL.Builtin("str_replace_re", [HL.Var strTmp; HL.Var reTmp; HL.Var replTmp])
        ctx.StringVars <- Set.add resultTmp ctx.StringVars
        (HL.Var resultTmp, strPre @ [HL.Set(strTmp, strE)] @ rePre @ [HL.Set(reTmp, reE)] @ replPre @ [HL.Set(replTmp, replE); HL.Set(resultTmp, resultExpr)])

    | ECall(EProperty(strExpr, "search"), [reArg])
        when (match strExpr with EString _ -> true | EVar v -> Set.contains v ctx.StringVars | _ -> false) &&
             (match reArg with ERegex _ -> true | EVar v -> Set.contains v ctx.RegExpVars | _ -> false) ->
        let (strE, strPre) = compileExpr ctx strExpr
        let strTmp = fresh ctx "str"
        let (reE, rePre) = compileExpr ctx reArg
        let reTmp = fresh ctx "re"
        let resultExpr = HL.Builtin("str_search_re", [HL.Var strTmp; HL.Var reTmp])
        (resultExpr, strPre @ [HL.Set(strTmp, strE)] @ rePre @ [HL.Set(reTmp, reE)])

    // Number.prototype.toFixed(digits)
    | ECall(EProperty(numExpr, "toFixed"), [digitsArg]) ->
        let (numE, numPre) = compileExpr ctx numExpr
        let (digE, digPre) = compileExpr ctx digitsArg
        let resultExpr = HL.Builtin("num_toFixed", [numE; digE])
        ctx.StringVars <- Set.add (fresh ctx "toFixedResult") ctx.StringVars
        (resultExpr, numPre @ digPre)

    | ECall(EProperty(numExpr, "toFixed"), []) ->
        let (numE, numPre) = compileExpr ctx numExpr
        let resultExpr = HL.Builtin("num_toFixed", [numE; HL.Const 1L])  // Smi(0) = 1
        (resultExpr, numPre)

    | ECall(EProperty(strExpr, methodName), args)
        when (match strExpr with EString _ -> true | EVar v -> Set.contains v ctx.StringVars | _ -> false) &&
             (match methodName with
              | "charAt" | "charCodeAt" | "codePointAt" | "substring" | "substr" | "slice"
              | "indexOf" | "lastIndexOf" | "includes" | "split" | "replace" | "replaceAll"
              | "toUpperCase" | "toLowerCase" | "trim" | "trimStart" | "trimEnd"
              | "startsWith" | "endsWith" | "repeat" | "padStart" | "padEnd"
              | "at" | "concat" -> true
              | _ -> false) &&
             // Only match replace/replaceAll when replacement is a known string
             (match methodName, args with
              | ("replace" | "replaceAll"), [_; EString _] -> true
              | ("replace" | "replaceAll"), [_; EVar v] when Set.contains v ctx.StringVars -> true
              | ("replace" | "replaceAll"), _ -> false
              | _ -> true) ->
        // String method dispatch: compile string expr, then call builtin
        let (strE, strPre) = compileExpr ctx strExpr
        let strTmp = fresh ctx "str"
        let (argExprs, argPres) = args |> List.map (compileExpr ctx) |> List.unzip
        let builtinName = sprintf "method_str_%s" methodName
        let builtinArgs =
            match methodName with
            | "toUpperCase" | "toLowerCase" | "trim" | "trimStart" | "trimEnd" ->
                // No args (unary)
                [HL.Var strTmp]
            | "charAt" | "charCodeAt" | "codePointAt" | "startsWith" | "endsWith" | "includes" | "repeat" | "lastIndexOf" ->
                // One arg
                let arg0 = if argExprs.Length > 0 then argExprs.[0] else HL.Const 1L  // default Smi(0)
                [HL.Var strTmp; arg0]
            | "indexOf" ->
                // Two args (search, fromIdx)
                let arg0 = if argExprs.Length > 0 then argExprs.[0] else HL.Const 1L
                let arg1 = if argExprs.Length > 1 then argExprs.[1] else HL.Const 1L  // Smi(0)
                [HL.Var strTmp; arg0; arg1]
            | "substring" | "slice" ->
                // Two args (start, end) - end defaults to string length
                let arg0 = if argExprs.Length > 0 then argExprs.[0] else HL.Const 1L
                // For default end: use a large Smi as sentinel (will be clamped)
                let arg1 = if argExprs.Length > 1 then argExprs.[1]
                           else HL.Const ((int64 (1 <<< 20) <<< 3) ||| 1L)  // large Smi
                [HL.Var strTmp; arg0; arg1]
            | "substr" ->
                let arg0 = if argExprs.Length > 0 then argExprs.[0] else HL.Const 1L
                let arg1 = if argExprs.Length > 1 then argExprs.[1]
                           else HL.Const ((int64 (1 <<< 20) <<< 3) ||| 1L)
                [HL.Var strTmp; arg0; arg1]
            | "replace" | "replaceAll" ->
                // Two args (search, replacement)
                let arg0 = if argExprs.Length > 0 then argExprs.[0] else HL.Const 1L
                let arg1 = if argExprs.Length > 1 then argExprs.[1] else HL.Const 1L
                [HL.Var strTmp; arg0; arg1]
            | "padStart" | "padEnd" ->
                let arg0 = if argExprs.Length > 0 then argExprs.[0] else HL.Const 1L
                let arg1 = if argExprs.Length > 1 then argExprs.[1] else HL.Const 1L
                [HL.Var strTmp; arg0; arg1]
            | "split" ->
                let arg0 = if argExprs.Length > 0 then argExprs.[0] else HL.Const 1L
                [HL.Var strTmp; arg0]
            | "at" ->
                // str.at(idx) - like charAt but with negative index support
                let arg0 = if argExprs.Length > 0 then argExprs.[0] else HL.Const 1L
                [HL.Var strTmp; arg0]
            | "concat" ->
                // str.concat(s1, ...) - handled below
                HL.Var strTmp :: argExprs
            | _ -> HL.Var strTmp :: argExprs
        // Special handling for 'at' and 'concat'
        match methodName with
        | "at" ->
            // str.at(idx) - negative index support: if idx < 0, idx += str.length
            let allPre = strPre @ [HL.Set(strTmp, strE)] @ List.concat argPres
            let idxExpr = if argExprs.Length > 0 then argExprs.[0] else HL.Const 1L
            let idxTmp = fresh ctx "strAtIdx"
            let rawLenTmp = fresh ctx "strAtRawLen"
            let lenTmp = fresh ctx "strAtLen"
            let adjTmp = fresh ctx "strAtAdj"
            let negCheck = fresh ctx "strAtNeg"
            let strResult = fresh ctx "strAtResult"
            ctx.StringVars <- Set.add strResult ctx.StringVars
            // Read string length from uniform header (upper 16 bits at offset 0)
            let readLen = HL.Op(IShrU W64, [HL.Load(W32, HL.Op(IAdd W64, [HL.Var strTmp; HL.HeapBase])); HL.Const 16L])
            let smiLen = HL.Op(IOr W64, [HL.Op(IShl W64, [HL.Var rawLenTmp; HL.Const 3L]); HL.Const 1L])
            let pre = allPre @ [
                HL.Set(idxTmp, idxExpr)
                HL.Set(rawLenTmp, readLen)
                HL.Set(lenTmp, smiLen)
                HL.Set(negCheck, HL.JsOp(JsOp.JsLt, [HL.Var idxTmp; HL.Const 1L]))
                HL.Set(adjTmp, HL.Op(IAdd W64, [HL.Var idxTmp; HL.Op(ISub W64, [HL.Var lenTmp; HL.Const 1L])]))
                HL.Set(idxTmp, HL.If(HL.Var negCheck, HL.Var adjTmp, HL.Var idxTmp))
                HL.Set(strResult, HL.Builtin("method_str_charAt", [HL.Var strTmp; HL.Var idxTmp]))
            ]
            (HL.Var strResult, pre)
        | "concat" ->
            // str.concat(s1, s2, ...) - chain __str_concat calls
            let allPre = strPre @ [HL.Set(strTmp, strE)] @ List.concat argPres
            let mutable curExpr = HL.Var strTmp
            let mutable extraPre = []
            for argE in argExprs do
                let tmpName = fresh ctx "concatTmp"
                ctx.StringVars <- Set.add tmpName ctx.StringVars
                extraPre <- extraPre @ [HL.Set(tmpName, HL.Builtin("str_concat", [curExpr; argE]))]
                curExpr <- HL.Var tmpName
            (curExpr, allPre @ extraPre)
        | _ ->
        let resultExpr = HL.Builtin(builtinName, builtinArgs)
        let allPre = strPre @ [HL.Set(strTmp, strE)] @ List.concat argPres
        // For split, mark result as array
        match methodName with
        | "split" ->
            let arrTmp = fresh ctx "splitResult"
            ctx.ArrayVars <- Set.add arrTmp ctx.ArrayVars
            (HL.Var arrTmp, allPre @ [HL.Set(arrTmp, resultExpr)])
        | "charAt" | "substring" | "substr" | "slice" | "replace" | "replaceAll"
        | "toUpperCase" | "toLowerCase" | "trim" | "trimStart" | "trimEnd"
        | "repeat" | "padStart" | "padEnd" ->
            let strResult = fresh ctx "strResult"
            ctx.StringVars <- Set.add strResult ctx.StringVars
            (HL.Var strResult, allPre @ [HL.Set(strResult, resultExpr)])
        | _ ->
            (resultExpr, allPre)

    | ECall(EProperty(obj, methodName), args) ->
        // Method call: obj.method(args)
        // 1. Evaluate obj (becomes 'this')
        // 2. Get method from obj.methodName via IC
        // 3. Extract function pointer from method (assuming closure)
        // 4. Call with this=obj

        // Compile object expression
        let (objExpr, objPre) = compileExpr ctx obj

        // Save object to temp (it becomes 'this' and is also used for property access)
        let objTmp = fresh ctx "recv"
        // Compile arguments
        let (argExprs, argPres) = args |> List.map (compileExpr ctx) |> List.unzip

        // Get method using IC (same as property access)
        let expectedShape =
            ctx.Shapes.All()
            |> List.tryPick (fun shape ->
                match Map.tryFind methodName shape.Slots with
                | Some slotIdx -> Some (shape.Id, slotIdx)
                | None -> None)

        let (shapeId, slotOffset) =
            match expectedShape with
            | Some (id, slot) -> (id, slot)
            | None ->
                let newShape = ctx.Shapes.GetOrCreate(Map.ofList [(methodName, 0)])
                (newShape.Id, 0)

        let icAddr = ctx.ICData.Allocate(shapeId, slotOffset)
        let propHash = Builtins.hashPropertyName methodName

        // Get method value via IC, then extract function pointer
        let methodTmp = fresh ctx "method"
        let getMethodStmt = HL.Set(methodTmp, HL.ICGet(HL.Var objTmp, propHash, int64 icAddr))

        // Extract function pointer from closure (method at slot 0 = offset 4)
        let (funcPtr, funcPtrStmts) = emitClosureGetFunc ctx (HL.Var methodTmp)

        let allPre =
            objPre @
            [HL.Set(objTmp, objExpr)] @
            List.concat argPres @
            [getMethodStmt] @
            funcPtrStmts

        // Check if this is a prototype method call that needs 'this' binding
        let passThis =
            match obj with
            | EVar objName ->
                match Map.tryFind objName ctx.ConstructorInstances with
                | Some ctorName ->
                    match Map.tryFind ctorName ctx.ProtoThisMethods with
                    | Some methods -> Set.contains methodName methods
                    | None -> false
                | None -> false
            | _ -> false
        // Pad with undefined if no user args (ensures gen_next gets its __input param)
        let paddedArgs =
            if List.isEmpty argExprs then [HL.Const(SpecialValues.undefinedValue())]
            else argExprs
        // Call with closure as first argument; receiver goes in JsCall this slot (first arg of HL.Call)
        // ALL functions have __this as first param, so objTmp in HL.Call first arg -> [RBP+16] -> __this
        let callArgs = HL.Var methodTmp :: paddedArgs
        (HL.Call(funcPtr, HL.Var objTmp :: callArgs), allPre)

    | ECall(EIndex(obj, idx), args) ->
        // Computed property method call: obj[expr](args)
        // 1. Evaluate obj and idx
        // 2. Get method via symbol/string/smi dispatch
        // 3. Extract function pointer from closure
        // 4. Call with this=obj

        let (objExpr, objPre) = compileExpr ctx obj
        let (idxExpr, idxPre) = compileExpr ctx idx
        let objTmp = fresh ctx "crecv"
        let idxTmp = fresh ctx "cidx"
        let methodTmp = fresh ctx "cmethod"

        // Compile arguments
        let (argExprs, argPres) = args |> List.map (compileExpr ctx) |> List.unzip

        // Dispatch on idx type to get the method value
        let idxTag = HL.Op(IAnd W64, [HL.Var idxTmp; HL.Const 7L])
        // Symbol path (tag = 6)
        let isSymbol = HL.Op(ICmp(W64, Eq), [idxTag; HL.Const Js.Value.Tagged.Tag.Symbol])
        let symKeyTmp = fresh ctx "csymKey"
        ctx.StringVars <- Set.add symKeyTmp ctx.StringVars
        let symbolGet = HL.seqList [
            HL.Set(symKeyTmp, HL.Builtin("symbol_to_key", [HL.Var idxTmp]))
            HL.Set(methodTmp, HL.Builtin("obj_get_by_name", [HL.Var objTmp; HL.Var symKeyTmp]))
        ]
        // String path (heap tag = 1)
        let isHeap = HL.Op(IAnd W64, [
            HL.Op(ICmp(W64, Eq), [idxTag; HL.Const 0L]);
            HL.Op(ICmp(W64, Ne), [HL.Var idxTmp; HL.Const 0L])])
        let heapTag = HL.Load(W8, HL.Op(IAdd W64, [HL.Var idxTmp; HL.HeapBase]))
        let isString = HL.Op(IAnd W64, [isHeap; HL.Op(ICmp(W64, Eq), [heapTag; HL.Const 1L])])
        let stringGet = HL.Set(methodTmp, HL.Builtin("obj_get_by_name", [HL.Var objTmp; HL.Var idxTmp]))
        // Smi path: slot-based get
        let slotIdx = HL.Op(IShr W64, [HL.Var idxTmp; HL.Const 3L])
        let (smiGetExpr, smiGetStmts) = emitGenericIndexGet ctx (HL.Var objTmp) slotIdx
        let smiGet = HL.seqList (smiGetStmts @ [HL.Set(methodTmp, smiGetExpr)])
        let getBranch = HL.If(isSymbol, symbolGet, HL.If(isString, stringGet, smiGet))

        // Extract function pointer from method closure
        let (funcPtr, funcPtrStmts) = emitClosureGetFunc ctx (HL.Var methodTmp)

        let allPre =
            objPre @ idxPre @
            [HL.Set(objTmp, objExpr); HL.Set(idxTmp, idxExpr); getBranch] @
            List.concat argPres @
            funcPtrStmts

        // Call with this=obj, closure as first arg
        let callArgs = HL.Var methodTmp :: argExprs
        (HL.Call(funcPtr, HL.Var objTmp :: callArgs), allPre)

    | ECall(EFunction(_, _, _) as funcExpr, args) ->
        // IIFE: immediately invoked function expression
        // Compile the function expression, then call it
        let (closureExpr, closurePre) = compileExpr ctx funcExpr
        let closureTmp = fresh ctx "iifeClos"

        // Compile arguments
        let (argExprs, argPre) =
            args |> List.map (compileExpr ctx)
            |> List.unzip
            |> fun (exprs, pres) -> (exprs, List.concat pres)

        // Extract function pointer from closure (closureExpr is the closure pointer)
        // Bind closure to temp, then load function pointer from it
        let (funcPtr, funcPtrStmts) = emitClosureGetFunc ctx (HL.Var closureTmp)

        // Call with closure as first argument (closure-based functions expect it)
        let allStmts = closurePre @ argPre @ [HL.Set(closureTmp, closureExpr)] @ funcPtrStmts
        (HL.Call(funcPtr, jsUndefined :: HL.Var closureTmp :: argExprs), allStmts)

    | ECall(callee, args) ->
        // Generic indirect call: compile callee to closure, extract func ptr, call
        let (closureExpr, closurePre) = compileExpr ctx callee
        let closureTmp = fresh ctx "callClos"
        let (argExprs, argPre) =
            args |> List.map (compileExpr ctx)
            |> List.unzip
            |> fun (exprs, pres) -> (exprs, List.concat pres)
        let (funcPtr, funcPtrStmts) = emitClosureGetFunc ctx (HL.Var closureTmp)
        let allStmts = closurePre @ argPre @ [HL.Set(closureTmp, closureExpr)] @ funcPtrStmts
        (HL.Call(funcPtr, jsUndefined :: HL.Var closureTmp :: argExprs), allStmts)

    | EProperty(EThis, prop) ->
        // Property access on 'this' (inside constructor)
        let thisKey = "__this__"
        match Map.tryFind thisKey ctx.ObjectLayouts with
        | Some layout ->
            match Map.tryFind prop layout with
            | Some slotIdx ->
                let slotConst = HL.Const (int64 slotIdx)
                let (getExpr, getStmts) = emitObjGet ctx (HL.Var "__this") slotConst
                (getExpr, getStmts)
            | None ->
                // Property not found in this layout - use IC
                let expectedShape =
                    ctx.Shapes.All()
                    |> List.tryPick (fun shape ->
                        match Map.tryFind prop shape.Slots with
                        | Some slotIdx -> Some (shape.Id, slotIdx)
                        | None -> None)
                let (shapeId, slotOffset) =
                    match expectedShape with
                    | Some (id, slot) -> (id, slot)
                    | None ->
                        let newShape = ctx.Shapes.GetOrCreate(Map.ofList [(prop, 0)])
                        (newShape.Id, 0)
                let icAddr = ctx.ICData.Allocate(shapeId, slotOffset)
                let propHash = Builtins.hashPropertyName prop
                let thisTmp = fresh ctx "this"
                (HL.ICGet(HL.Var thisTmp, propHash, int64 icAddr), [HL.Set(thisTmp, HL.Var "__this")])
        | None ->
            // No layout for this - use IC
            let expectedShape =
                ctx.Shapes.All()
                |> List.tryPick (fun shape ->
                    match Map.tryFind prop shape.Slots with
                    | Some slotIdx -> Some (shape.Id, slotIdx)
                    | None -> None)
            let (shapeId, slotOffset) =
                match expectedShape with
                | Some (id, slot) -> (id, slot)
                | None ->
                    let newShape = ctx.Shapes.GetOrCreate(Map.ofList [(prop, 0)])
                    (newShape.Id, 0)
            let icAddr = ctx.ICData.Allocate(shapeId, slotOffset)
            let propHash = Builtins.hashPropertyName prop
            let thisTmp = fresh ctx "this"
            (HL.ICGet(HL.Var thisTmp, propHash, int64 icAddr), [HL.Set(thisTmp, HL.Var "__this")])

    | EProperty(strExpr, "length")
        when (match strExpr with EString _ -> true | EVar v -> Set.contains v ctx.StringVars | _ -> false) ->
        // String .length: read length from string header, return as Smi
        let (strE, strPre) = compileExpr ctx strExpr
        let strTmp = fresh ctx "strLen"
        let lenTmp = fresh ctx "rawLen"
        // Convert string offset to absolute address, read length from uniform header (upper 16 bits)
        let readLen = HL.Op(IShrU W64, [HL.Load(W32, HL.Op(IAdd W64, [HL.Var strTmp; HL.HeapBase])); HL.Const 16L])
        let smiLen = HL.Op(IOr W64, [HL.Op(IShl W64, [HL.Var lenTmp; HL.Const 3L]); HL.Const 1L])
        let resultTmp = fresh ctx "smiLen"
        (HL.Var resultTmp, strPre @ [HL.Set(strTmp, strE); HL.Set(lenTmp, readLen); HL.Set(resultTmp, smiLen)])

    | EProperty(EVar mapName, "size") when Set.contains mapName ctx.MapVars || Set.contains mapName ctx.SetVars ->
        // map.size / set.size -> read __size from slot 0
        let (sizeExpr, sizeStmts) = emitObjGet ctx (HL.Var mapName) (HL.Const 0L)
        (sizeExpr, sizeStmts)

    | EProperty(EVar arrName, "length") when Set.contains arrName ctx.ArrayVars ->
        // JsArray .length access using builtin
        let resolvedArr = resolveVarName ctx arrName
        (HL.Builtin("arr_len_smi", [HL.Var resolvedArr]), [])

    | EProperty(arrExpr, "length")
        when (match arrExpr with
              | ECall(EProperty(_, "split"), _) -> true
              | ECall(EProperty(_, "map"), _) -> true
              | ECall(EProperty(_, "filter"), _) -> true
              | ECall(EProperty(_, "slice"), _) -> true
              | ECall(EProperty(_, "concat"), _) -> true
              | ECall(EProperty(_, "flat"), _) -> true
              | ECall(EProperty(_, "flatMap"), _) -> true
              | ECall(EProperty(EVar "Array", "from"), _) -> true
              | ECall(EProperty(EVar "Array", "of"), _) -> true
              | ECall(EProperty(EVar "Object", "keys"), _) -> true
              | ECall(EProperty(EVar "Object", "values"), _) -> true
              | ECall(EProperty(EVar "Object", "entries"), _) -> true
              | EArray _ -> true
              | _ -> false) ->
        // Array-producing expression .length - compile to temp, get length
        let arrTmp = fresh ctx "arrLen"
        ctx.ArrayVars <- Set.add arrTmp ctx.ArrayVars
        let (arrE, arrPre) = compileExpr ctx arrExpr
        (HL.Builtin("arr_len_smi", [HL.Var arrTmp]), arrPre @ [HL.Set(arrTmp, arrE)])

    // General .length fallback for non-lvalue expressions (e.g. fn().length).
    // Named variables should flow through normal property access so object
    // "length" fields don't get rewritten into runtime_length calls.
    | EProperty(expr, "length")
        when (match expr with
              | ECall(EVar _, _) -> true     // fn().length
              | ECall(EProperty _, _) -> true // obj.fn().length
              | _ -> false) ->
        let (valE, valPre) = compileExpr ctx expr
        let tmp = fresh ctx "rtLen"
        (HL.Var tmp, valPre @ [HL.Set(tmp, HL.Builtin("runtime_length", [valE]))])

    | EProperty(EVar ctorName, "prototype")
        when (Set.contains ctorName ctx.KnownFunctions
              || Map.containsKey ctorName ctx.FunctionCaptures)
             && not (Set.contains ctorName ctx.Params || Set.contains ctorName ctx.Locals) ->
        // Read Foo.prototype: return the tracked proto variable (auto-create if needed)
        let (protoVar, allocPre) =
            match Map.tryFind ctorName ctx.PrototypeValues with
            | Some pv -> (pv, [])
            | None ->
                let pv = fresh ctx "proto"
                ctx.PrototypeValues <- Map.add ctorName pv ctx.PrototypeValues
                ctx.ObjectLayouts <- Map.add pv Map.empty ctx.ObjectLayouts
                ctx.DeclaredVars <- Set.add pv ctx.DeclaredVars
                let emptyShape = ctx.Shapes.GetOrCreate(Map.empty)
                let (allocExpr, allocPre) = emitObjAlloc ctx 8 emptyShape.Id
                // Also store on constructor function for runtime access (closures, new)
                // Mark non-enumerable per spec (writable=1, configurable=4, flags=5, Smi=41)
                let (ctorE, ctorPre) = compileExpr ctx (EVar ctorName)
                let (nameStr, namePre) = emitStringAlloc ctx "prototype"
                let storeTmp = fresh ctx "protoStore"
                let flagsTmp = fresh ctx "protoFlags"
                (pv, allocPre @ [HL.Set(pv, allocExpr)] @ ctorPre @ namePre @
                     [HL.Set(storeTmp, HL.Builtin("obj_set_prop", [ctorE; nameStr; HL.Var pv]))
                      HL.Set(flagsTmp, HL.Builtin("obj_set_prop_flags", [ctorE; nameStr; HL.Const 41L]))])
        (HL.Var protoVar, allocPre)

    | EProperty(EProperty(EVar ctorName, "prototype"), prop)
        when (Set.contains ctorName ctx.KnownFunctions
              || Map.containsKey ctorName ctx.FunctionCaptures)
             && not (Set.contains ctorName ctx.Params || Set.contains ctorName ctx.Locals) ->
        // Read Foo.prototype.prop: redirect to reading from proto variable (auto-create if needed)
        let (protoVar, allocPre) =
            match Map.tryFind ctorName ctx.PrototypeValues with
            | Some pv -> (pv, [])
            | None ->
                let pv = fresh ctx "proto"
                ctx.PrototypeValues <- Map.add ctorName pv ctx.PrototypeValues
                ctx.ObjectLayouts <- Map.add pv Map.empty ctx.ObjectLayouts
                ctx.DeclaredVars <- Set.add pv ctx.DeclaredVars
                let emptyShape = ctx.Shapes.GetOrCreate(Map.empty)
                let (allocExpr, allocPre) = emitObjAlloc ctx 8 emptyShape.Id
                // Also store on constructor function for runtime access (closures, new)
                // Mark non-enumerable per spec (writable=1, configurable=4, flags=5, Smi=41)
                let (ctorE, ctorPre) = compileExpr ctx (EVar ctorName)
                let (nameStr, namePre) = emitStringAlloc ctx "prototype"
                let storeTmp = fresh ctx "protoStore"
                let flagsTmp = fresh ctx "protoFlags"
                (pv, allocPre @ [HL.Set(pv, allocExpr)] @ ctorPre @ namePre @
                     [HL.Set(storeTmp, HL.Builtin("obj_set_prop", [ctorE; nameStr; HL.Var pv]))
                      HL.Set(flagsTmp, HL.Builtin("obj_set_prop_flags", [ctorE; nameStr; HL.Const 41L]))])
        let (propExpr, propPre) = compileExpr ctx (EProperty(EVar protoVar, prop))
        (propExpr, allocPre @ propPre)

    | EProperty(EVar objName, prop) when not (Map.containsKey objName ctx.BoxedVars) ->
        // Resolve objName through FuncRenames for code-gen (HL.Var uses resolved name)
        // Layout lookups still use original name (layouts are keyed by original names)
        // NOTE: boxed vars excluded — HL.Var would read uninitialized variable instead of box cell
        let resolvedObjName =
            let isShadowed = Set.contains objName ctx.Params || Set.contains objName ctx.Locals
            if isShadowed then objName
            else
                match Map.tryFind objName ctx.BoxedVars with
                | Some _ -> objName  // Boxed vars handled separately
                | None ->
                    match Map.tryFind objName ctx.FuncRenames with
                    | Some renamed -> renamed
                    | None -> objName
        // Property access on known variable: look up slot from layout
        match Map.tryFind objName ctx.ObjectLayouts with
        | Some layout ->
            // Check for getter: __get_<prop>
            let getterName = "__get_" + prop
            match Map.tryFind getterName layout with
            | Some getterSlot ->
                // Getter found: read the getter closure from its slot and call it
                let slotConst = HL.Const (int64 getterSlot)
                let (getterExpr, getterStmts) = emitObjGet ctx (HL.Var resolvedObjName) slotConst
                let getterTmp = fresh ctx "getter"
                let (funcPtr, funcPtrStmts) = emitClosureGetFunc ctx (HL.Var getterTmp)
                let resultTmp = fresh ctx "getterResult"
                (HL.Var resultTmp, getterStmts @ [HL.Set(getterTmp, getterExpr)] @ funcPtrStmts @ [HL.Set(resultTmp, HL.Call(funcPtr, jsUndefined :: [HL.Var getterTmp]))])
            | None ->
            match Map.tryFind prop layout with
            | Some slotIdx ->
                // Use inlined object slot read (fast path - known shape)
                let slotConst = HL.Const (int64 slotIdx)
                let (getExpr, getStmts) = emitObjGet ctx (HL.Var resolvedObjName) slotConst
                (getExpr, getStmts)
            | None ->
                // Property not in compile-time layout — fall through to IC path
                let expectedShape =
                    ctx.Shapes.All()
                    |> List.tryPick (fun shape ->
                        match Map.tryFind prop shape.Slots with
                        | Some slotIdx -> Some (shape.Id, slotIdx)
                        | None -> None)
                let (shapeId, slotOffset) =
                    match expectedShape with
                    | Some (id, slot) -> (id, slot)
                    | None ->
                        let newShape = ctx.Shapes.GetOrCreate(Map.ofList [(prop, 0)])
                        (newShape.Id, 0)
                let icAddr = ctx.ICData.Allocate(shapeId, slotOffset)
                let propHash = Builtins.hashPropertyName prop
                let objTmp = fresh ctx "obj"
                (HL.ICGet(HL.Var objTmp, propHash, int64 icAddr), [HL.Set(objTmp, HL.Var resolvedObjName)])
        | None ->
            // Check if this is a global from prelude (Math, Array, etc.)
            match Map.tryFind objName ctx.Globals with
            | Some globalAddr ->
                // For globalThis aliases (self, global, globalThis), property access
                // to a known global can use the compile-time constant directly.
                // e.g. self.Object === Object → both use ctx.Globals["Object"]
                let isGlobalThisAlias =
                    objName = "self" || objName = "global" || objName = "globalThis"
                if isGlobalThisAlias then
                    match Map.tryFind prop ctx.Globals with
                    | Some propGlobalAddr ->
                        (HL.Const propGlobalAddr, [])
                    | None ->
                        // Property not a known global - use IC lookup on globalThis
                        let propHash = Builtins.hashPropertyName prop
                        let emptyShape = ctx.Shapes.GetOrCreate(Map.empty)
                        let icAddr = ctx.ICData.Allocate(emptyShape.Id, 0)
                        let objTmp = fresh ctx "gobj"
                        (HL.ICGet(HL.Var objTmp, propHash, int64 icAddr), [HL.Set(objTmp, HL.Const globalAddr)])
                else
                // Global object - query shape from global registry at compile time
                // and emit direct slot read for efficiency
                let objPtr = nativeint (Js.Value.Tagged.heapAbsolute (int32 globalAddr))
                let shapeId = Js.Object.JsObject.readShapeId objPtr
                match Js.Object.Shape.registry.GetShape(shapeId) with
                | Some shape ->
                    match shape.PropertyMap.TryGetValue(prop) with
                    | true, slotIdx ->
                        // Direct slot read (globalAddr is already a heap offset)
                        let slotConst = HL.Const (int64 slotIdx)
                        let (getExpr, getStmts) = emitObjGet ctx (HL.Const globalAddr) slotConst
                        (getExpr, getStmts)
                    | false, _ ->
                        // Property not found on global - return undefined
                        (HL.Const (int64 Js.Value.Tagged.jsUndefined), [])
                | None ->
                    // Shape was created at runtime (not in compile-time registry) - use IC
                    let propHash = Builtins.hashPropertyName prop
                    let icAddr = ctx.ICData.Allocate(shapeId, 0)
                    let objTmp = fresh ctx "gobj"
                    (HL.ICGet(HL.Var objTmp, propHash, int64 icAddr), [HL.Set(objTmp, HL.Const globalAddr)])

            | None ->
                if not (Set.contains objName ctx.DeclaredVars) then
                    // Undeclared variable (global) - compile through EVar handler
                    // which generates ICGet from globalThis
                    let (objExpr, objPre) = compileExpr ctx (EVar objName)
                    let expectedShape =
                        ctx.Shapes.All()
                        |> List.tryPick (fun shape ->
                            match Map.tryFind prop shape.Slots with
                            | Some slotIdx -> Some (shape.Id, slotIdx)
                            | None -> None)
                    let (shapeId, slotOffset) =
                        match expectedShape with
                        | Some (id, slot) -> (id, slot)
                        | None ->
                            let newShape = ctx.Shapes.GetOrCreate(Map.ofList [(prop, 0)])
                            (newShape.Id, 0)
                    let icAddr = ctx.ICData.Allocate(shapeId, slotOffset)
                    let propHash = Builtins.hashPropertyName prop
                    let objTmp = fresh ctx "obj"
                    (HL.ICGet(HL.Var objTmp, propHash, int64 icAddr), objPre @ [HL.Set(objTmp, objExpr)])
                else
                // Declared variable - use HL.Var directly (safe, defined in scope)
                let expectedShape =
                    ctx.Shapes.All()
                    |> List.tryPick (fun shape ->
                        match Map.tryFind prop shape.Slots with
                        | Some slotIdx -> Some (shape.Id, slotIdx)
                        | None -> None)

                let (shapeId, slotOffset) =
                    match expectedShape with
                    | Some (id, slot) -> (id, slot)
                    | None ->
                        let newShape = ctx.Shapes.GetOrCreate(Map.ofList [(prop, 0)])
                        (newShape.Id, 0)

                let icAddr = ctx.ICData.Allocate(shapeId, slotOffset)
                let propHash = Builtins.hashPropertyName prop
                (HL.ICGet(HL.Var resolvedObjName, propHash, int64 icAddr), [])

    | EProperty(obj, prop) ->
        // Dynamic property access on computed expression - use inline cache
        let (objExpr, objPre) = compileExpr ctx obj

        // Try to find a shape with this property for IC initialization
        let expectedShape =
            ctx.Shapes.All()
            |> List.tryPick (fun shape ->
                match Map.tryFind prop shape.Slots with
                | Some slotIdx -> Some (shape.Id, slotIdx)
                | None -> None)

        let (shapeId, slotOffset) =
            match expectedShape with
            | Some (id, slot) -> (id, slot)
            | None ->
                let newShape = ctx.Shapes.GetOrCreate(Map.ofList [(prop, 0)])
                (newShape.Id, 0)

        let icAddr = ctx.ICData.Allocate(shapeId, slotOffset)
        let propHash = Builtins.hashPropertyName prop
        let objTmp = fresh ctx "obj"
        (HL.ICGet(HL.Var objTmp, propHash, int64 icAddr), objPre @ [HL.Set(objTmp, objExpr)])

    | EAssign(EVar name, value) ->
        // Check for const reassignment
        if Set.contains name ctx.ConstVars then
            failwithf "Cannot assign to const variable '%s'" name

        let (v, pre) = compileExpr ctx value
        // Check if variable is boxed (mutable capture)
        match Map.tryFind name ctx.BoxedVars with
        | Some boxVar ->
            // Store through box pointer (boxVar is offset, convert to absolute)
            let boxAddr = HL.Op(IAdd W64, [HL.Var boxVar; HL.HeapBase])
            // Use a temp to avoid evaluating v twice (once for store, once for result)
            let tmp = fresh ctx "boxAssign"
            (HL.Var tmp, pre @ [HL.Set(tmp, v); HL.Set(fresh ctx "_", HL.Store(W64, boxAddr, HL.Var tmp))])
        | None ->
            // Assignment is an expression that returns the assigned value.
            // Return Var rn (not v) to avoid duplicating complex expressions
            // when the assignment is used as a statement.
            let rn = resolveVarName ctx name
            if Set.contains name ctx.DeclaredVars || Map.containsKey name ctx.Globals then
                (HL.Var rn, pre @ [HL.Set(rn, v)])
            else
                // Free variable: set as globalThis property only (no local SSA)
                let (nameStr, namePre) = emitStringAlloc ctx name
                let globalThisOff = NetRuntime.getGlobalThis()
                let tmp = fresh ctx "gs"
                (v, pre @ namePre @ [HL.Set(tmp, HL.Builtin("obj_set_prop",
                    [HL.Const globalThisOff; nameStr; v]))])

    | EAssign(EProperty(EVar ctorName, "prototype"), value)
        when (Set.contains ctorName ctx.KnownFunctions
              || Map.containsKey ctorName ctx.FunctionCaptures)
              && not (Set.contains ctorName ctx.Params || Set.contains ctorName ctx.Locals) ->
        let thisMethods =
            match value with
            | EObject props ->
                props |> List.choose (fun (key, valExpr) ->
                    match key, valExpr with
                    | PropName name, EFunction(_, _, body) when usesThisStmts body -> Some name
                    | _ -> None)
                |> Set.ofList
            | _ -> Set.empty
        if not (Set.isEmpty thisMethods) then
            ctx.ProtoThisMethods <- Map.add ctorName thisMethods ctx.ProtoThisMethods
        let protoLayout =
            match value with
            | EObject props ->
                props
                |> List.mapi (fun i (k, _) ->
                    match k with
                    | PropName n -> (n, i)
                    | _ -> ("", i))
                |> Map.ofList
            | _ -> Map.empty
        let (protoExpr, protoPre) = compileExpr ctx value
        let protoTmp = fresh ctx "proto"
        ctx.PrototypeValues <- Map.add ctorName protoTmp ctx.PrototypeValues
        ctx.ObjectLayouts <- Map.add protoTmp protoLayout ctx.ObjectLayouts
        ctx.DeclaredVars <- Set.add protoTmp ctx.DeclaredVars
        // Also store on constructor function for runtime access (closures, new)
        // Mark non-enumerable per spec (writable=1, configurable=4, flags=5, Smi=41)
        let (ctorE, ctorPre) = compileExpr ctx (EVar ctorName)
        let (nameStr, namePre) = emitStringAlloc ctx "prototype"
        let storeTmp = fresh ctx "protoStore"
        let flagsTmp = fresh ctx "protoFlags"
        (protoExpr, protoPre @ [HL.Set(protoTmp, protoExpr)] @ ctorPre @ namePre @
             [HL.Set(storeTmp, HL.Builtin("obj_set_prop", [ctorE; nameStr; HL.Var protoTmp]))
              HL.Set(flagsTmp, HL.Builtin("obj_set_prop_flags", [ctorE; nameStr; HL.Const 41L]))])

    | EAssign(EProperty(EProperty(EVar ctorName, "prototype"), prop), value)
        when (Set.contains ctorName ctx.KnownFunctions
              || Map.containsKey ctorName ctx.FunctionCaptures)
              && not (Set.contains ctorName ctx.Params || Set.contains ctorName ctx.Locals) ->
        // Foo.prototype.method = expr: redirect to setting on the proto variable
        // Auto-create prototype object if not exists yet
        let (protoVar, protoAllocStmts) =
            match Map.tryFind ctorName ctx.PrototypeValues with
            | Some pv -> (pv, [])
            | None ->
                let pv = fresh ctx "proto"
                ctx.PrototypeValues <- Map.add ctorName pv ctx.PrototypeValues
                ctx.ObjectLayouts <- Map.add pv Map.empty ctx.ObjectLayouts
                ctx.DeclaredVars <- Set.add pv ctx.DeclaredVars
                let emptyShape = ctx.Shapes.GetOrCreate(Map.empty)
                let (allocExpr, allocPre) = emitObjAlloc ctx 8 emptyShape.Id
                // Also store on constructor function for runtime access (closures, new)
                // Mark non-enumerable per spec (writable=1, configurable=4, flags=5, Smi=41)
                let (ctorE, ctorPre) = compileExpr ctx (EVar ctorName)
                let (nameStr2, namePre2) = emitStringAlloc ctx "prototype"
                let storeTmp = fresh ctx "protoStore"
                let flagsTmp = fresh ctx "protoFlags"
                (pv, allocPre @ [HL.Set(pv, allocExpr)] @ ctorPre @ namePre2 @
                     [HL.Set(storeTmp, HL.Builtin("obj_set_prop", [ctorE; nameStr2; HL.Var pv]))
                      HL.Set(flagsTmp, HL.Builtin("obj_set_prop_flags", [ctorE; nameStr2; HL.Const 41L]))])
        // Track this-using methods for prototype method dispatch
        match value with
        | EFunction(_, _, body) when usesThisStmts body ->
            let existing = defaultArg (Map.tryFind ctorName ctx.ProtoThisMethods) Set.empty
            ctx.ProtoThisMethods <- Map.add ctorName (Set.add prop existing) ctx.ProtoThisMethods
        | _ -> ()
        // Use __obj_set_prop for prototype writes (handles invalidation in runtime)
        let (valExpr, valPre) = compileExpr ctx value
        let (nameStr, namePre) = emitStringAlloc ctx prop
        let setResult = fresh ctx "protoSet"
        // Update compile-time layout for reads
        let layout = match Map.tryFind protoVar ctx.ObjectLayouts with Some l -> l | None -> Map.empty
        if not (Map.containsKey prop layout) then
            let slotIdx = nextSlot layout
            ctx.ObjectLayouts <- Map.add protoVar (Map.add prop slotIdx layout) ctx.ObjectLayouts
        (HL.Var setResult, protoAllocStmts @ valPre @ namePre @ [HL.Set(setResult, HL.Builtin("obj_set_prop", [HL.Var protoVar; nameStr; valExpr]))])

    | EAssign(EProperty(EVar objName, prop), value) when not (Map.containsKey objName ctx.BoxedVars) ->
        // Resolve objName through FuncRenames for code-gen
        // NOTE: boxed vars excluded — HL.Var would read uninitialized variable instead of box cell
        let resolvedObjName =
            let isShadowed = Set.contains objName ctx.Params || Set.contains objName ctx.Locals
            if isShadowed then objName
            else
                match Map.tryFind objName ctx.FuncRenames with
                | Some renamed -> renamed
                | None -> objName
        // Functions have a different memory layout (funcIdx at +4, companion at +8)
        // so property assignment must go through obj_set_prop, not inlined slot writes.
        // Check KnownFunctions (function declarations), FunctionCaptures (captured funcs),
        // and ClosureVars (function expressions like var f = function() {}).
        if Set.contains objName ctx.KnownFunctions || Map.containsKey objName ctx.FunctionCaptures || Set.contains objName ctx.ClosureVars then
            let (valExpr, valPre) = compileExpr ctx value
            let (nameStr, namePre) = emitStringAlloc ctx prop
            let resultTmp = fresh ctx "setPropResult"
            (HL.Var resultTmp, valPre @ namePre @ [HL.Set(resultTmp, HL.Builtin("obj_set_prop", [HL.Var resolvedObjName; nameStr; valExpr]))])
        else
        // Property assignment on known variable
        match Map.tryFind objName ctx.ObjectLayouts with
        | Some layout ->
            // Check for setter: __set_<prop>
            let setterName = "__set_" + prop
            match Map.tryFind setterName layout with
            | Some setterSlot ->
                // Setter found: read the setter closure, call it with value
                let (valExpr, valPre) = compileExpr ctx value
                let slotConst = HL.Const (int64 setterSlot)
                let (setterExpr, setterStmts) = emitObjGet ctx (HL.Var resolvedObjName) slotConst
                let setterTmp = fresh ctx "setter"
                let (funcPtr, funcPtrStmts) = emitClosureGetFunc ctx (HL.Var setterTmp)
                let resultTmp = fresh ctx "setterResult"
                (HL.Var resultTmp, valPre @ setterStmts @ [HL.Set(setterTmp, setterExpr)] @ funcPtrStmts @ [HL.Set(resultTmp, HL.Call(funcPtr, jsUndefined :: [HL.Var setterTmp; valExpr]))])
            | None ->
            match Map.tryFind prop layout with
            | Some slotIdx ->
                let (valExpr, valPre) = compileExpr ctx value
                let slotConst = HL.Const (int64 slotIdx)
                // Use inlined object slot write
                let (setExpr, setStmts) = emitObjSet ctx (HL.Var resolvedObjName) slotConst valExpr
                (setExpr, valPre @ setStmts)
            | None ->
                // New property: add to layout at next slot
                let slotIdx = nextSlot layout
                let newLayout = Map.add prop slotIdx layout
                ctx.ObjectLayouts <- Map.add objName newLayout ctx.ObjectLayouts
                let (valExpr, valPre) = compileExpr ctx value
                let slotConst = HL.Const (int64 slotIdx)
                let (setExpr, setStmts) = emitObjSet ctx (HL.Var resolvedObjName) slotConst valExpr
                // Update shape ID to reflect new property layout
                // Use GetOrCreateShape to get the shape without creating intermediates
                let newShape = ctx.Shapes.GetOrCreate(newLayout)
                let shapeWriteStmt = HL.Set(fresh ctx "_", HL.Store(W32, HL.Op(IAdd W64, [HL.Op(IAdd W64, [HL.Var resolvedObjName; HL.HeapBase]); HL.Const 4L]), HL.Const newShape.Id))
                (setExpr, valPre @ setStmts @ [shapeWriteStmt])
        | None ->
            // Unknown/extern object layout: use runtime property set instead of
            // inventing a compile-time layout and mutating shape words directly.
            // This is required for globals and values not allocated by this function.
            let (objExpr, objPre) =
                if Map.containsKey objName ctx.Globals then
                    (HL.Const ctx.Globals.[objName], [])
                elif Set.contains objName ctx.DeclaredVars then
                    (HL.Var resolvedObjName, [])
                else
                    compileExpr ctx (EVar objName)
            let (valExpr, valPre) = compileExpr ctx value
            let (nameStr, namePre) = emitStringAlloc ctx prop
            let resultTmp = fresh ctx "setPropResult"
            (HL.Var resultTmp, objPre @ valPre @ namePre @ [HL.Set(resultTmp, HL.Builtin("obj_set_prop", [objExpr; nameStr; valExpr]))])

    | EAssign(EProperty(EThis, prop), value) ->
        // Property assignment on 'this'
        // Use "__this__" as synthetic key in ObjectLayouts
        let thisKey = "__this__"
        match Map.tryFind thisKey ctx.ObjectLayouts with
        | Some layout ->
            match Map.tryFind prop layout with
            | Some slotIdx ->
                // Known slot in constructor layout - write directly
                let (valExpr, valPre) = compileExpr ctx value
                let slotConst = HL.Const (int64 slotIdx)
                let (setExpr, setStmts) = emitObjSet ctx (HL.Var "__this") slotConst valExpr
                (setExpr, valPre @ setStmts)
            | None ->
                // New property on this - use obj_set_prop for correctness.
                // The __this__ layout may not match the actual object's shape
                // (e.g., regular methods where 'this' is an existing object).
                // Do NOT extend __this__ layout - the wrong slot indices would
                // poison subsequent reads (EProperty(EThis, prop) would use
                // emitObjGet with the wrong slot instead of IC).
                let (valExpr, valPre) = compileExpr ctx value
                let (nameStr, namePre) = emitStringAlloc ctx prop
                let resultTmp = fresh ctx "thisSetResult"
                (HL.Var resultTmp, valPre @ namePre @ [HL.Set(resultTmp, HL.Builtin("obj_set_prop", [HL.Var "__this"; nameStr; valExpr]))])
        | None ->
            // No constructor layout for 'this' - use runtime obj_set_prop
            // This happens in regular methods (not constructors) where 'this' is an existing object
            let (valExpr, valPre) = compileExpr ctx value
            let (nameStr, namePre) = emitStringAlloc ctx prop
            let resultTmp = fresh ctx "thisSetResult"
            (HL.Var resultTmp, valPre @ namePre @ [HL.Set(resultTmp, HL.Builtin("obj_set_prop", [HL.Var "__this"; nameStr; valExpr]))])

    | EAssign(EProperty(obj, prop), value) ->
        // Generic property assignment on computed expression (e.g. a.b = value).
        // Do not guess slot layouts here (boxed vars and extern objects can hit this path).
        // Route through runtime shape transition logic.
        let (objExpr, objPre) = compileExpr ctx obj
        let (valExpr, valPre) = compileExpr ctx value
        let (nameStr, namePre) = emitStringAlloc ctx prop
        let resultTmp = fresh ctx "setPropResult"
        (HL.Var resultTmp, objPre @ valPre @ namePre @ [HL.Set(resultTmp, HL.Builtin("obj_set_prop", [objExpr; nameStr; valExpr]))])

    | EAssign(EIndex(EVar arrName, idx), value) when Set.contains arrName ctx.ArrayVars ->
        // JsArray index assignment: arr[idx] = value using __arr_set builtin
        let resolvedArr = resolveVarName ctx arrName
        let (idxExpr, idxPre) = compileExpr ctx idx
        let (valExpr, valPre) = compileExpr ctx value
        let resultTmp = fresh ctx "arrSet"
        (HL.Var resultTmp, idxPre @ valPre @ [HL.Set(resultTmp, HL.Builtin("arr_set", [HL.Var resolvedArr; idxExpr; valExpr]))])

    | EAssign(EIndex(arr, idx), value) when isStringExpr ctx idx ->
        // String-keyed property assignment: obj[strExpr] = value using __obj_set_prop
        let (arrExpr, arrPre) = compileExpr ctx arr
        let (idxExpr, idxPre) = compileExpr ctx idx
        let (valExpr, valPre) = compileExpr ctx value
        let resultTmp = fresh ctx "setProp"
        (HL.Var resultTmp, arrPre @ idxPre @ valPre @ [HL.Set(resultTmp, HL.Builtin("obj_set_prop", [arrExpr; idxExpr; valExpr]))])

    | EAssign(EIndex(arr, idx), value) ->
        // Object-based arr[idx] = value
        // Runtime check: symbol key, string key, or Smi slot index
        match arr, idx with
        | EVar arrName, ENumber n when canBeSmi n ->
            let intIdx = int n
            let idxKey = string intIdx
            let layout = defaultArg (Map.tryFind arrName ctx.ObjectLayouts) Map.empty
            if not (Map.containsKey idxKey layout) then
                ctx.ObjectLayouts <- Map.add arrName (Map.add idxKey intIdx layout) ctx.ObjectLayouts
        | _ -> ()
        let (arrExpr, arrPre) = compileExpr ctx arr
        let (idxExpr, idxPre) = compileExpr ctx idx
        let (valExpr, valPre) = compileExpr ctx value
        let arrTmp = fresh ctx "arr"
        let idxTmp = fresh ctx "idx"
        let valTmp = fresh ctx "setVal"
        let idxTag = HL.Op(IAnd W64, [HL.Var idxTmp; HL.Const 7L])
        // Check if idx is a symbol immediate (tag = 6)
        let isSymbol = HL.Op(ICmp(W64, Eq), [idxTag; HL.Const Js.Value.Tagged.Tag.Symbol])
        let symKeyTmp = fresh ctx "symSetKey"
        ctx.StringVars <- Set.add symKeyTmp ctx.StringVars
        let symbolSet = HL.seqList [
            HL.Set(symKeyTmp, HL.Builtin("symbol_to_key", [HL.Var idxTmp]))
            HL.Set(valTmp, HL.Builtin("obj_set_prop", [HL.Var arrTmp; HL.Var symKeyTmp; valExpr]))
        ]
        // Check if idx is a string (tag=0, heap tag=1)
        let isHeap = HL.Op(IAnd W64, [
            HL.Op(ICmp(W64, Eq), [idxTag; HL.Const 0L]);
            HL.Op(ICmp(W64, Ne), [HL.Var idxTmp; HL.Const 0L])])
        let heapTag = HL.Load(W8, HL.Op(IAdd W64, [HL.Var idxTmp; HL.HeapBase]))
        let isString = HL.Op(IAnd W64, [isHeap; HL.Op(ICmp(W64, Eq), [heapTag; HL.Const 1L])])
        // Check if idx is a HeapNumber (tag=0, heap tag=0)
        let isHeapNum = HL.Op(IAnd W64, [isHeap; HL.Op(ICmp(W64, Eq), [heapTag; HL.Const 0L])])
        // HeapNumber path: convert to Smi then use numeric path
        let heapNumSmiSetTmp = fresh ctx "hnSetSmi"
        let heapNumConvert = HL.seqList [
            HL.Set(heapNumSmiSetTmp, HL.Builtin("to_number", [HL.Var idxTmp]))
            HL.Set(idxTmp, HL.Var heapNumSmiSetTmp)
        ]
        // String path: __obj_set_prop
        let strSet = HL.Set(valTmp, HL.Builtin("obj_set_prop", [HL.Var arrTmp; HL.Var idxTmp; valExpr]))
        // Smi path: runtime array element set (if arr is array), else slot-based object set.
        let arrIsHeap = HL.Op(IAnd W64, [
            HL.Op(ICmp(W64, Eq), [HL.Op(IAnd W64, [HL.Var arrTmp; HL.Const 7L]); HL.Const 0L]);
            HL.Op(ICmp(W64, Ne), [HL.Var arrTmp; HL.Const 0L])])
        let arrHeapTag = HL.Load(W8, HL.Op(IAdd W64, [HL.Var arrTmp; HL.HeapBase]))
        let arrIsArray =
            HL.Op(IAnd W64, [
                arrIsHeap
                HL.Op(IOr W64, [
                    HL.Op(ICmp(W64, Eq), [arrHeapTag; HL.Const 4L])
                    HL.Op(IOr W64, [
                        HL.Op(ICmp(W64, Eq), [arrHeapTag; HL.Const 5L])
                        HL.Op(ICmp(W64, Eq), [arrHeapTag; HL.Const 7L])  // forwarding pointer (relocated array)
                    ])
                ])
            ])
        let arrSet = HL.Set(valTmp, HL.Builtin("arr_set", [HL.Var arrTmp; HL.Var idxTmp; valExpr]))
        // Non-array object numeric index: slot-based set
        let slotIdx = HL.Op(IShr W64, [HL.Var idxTmp; HL.Const 3L])
        let (_, smiSetStmts) = emitGenericIndexSet ctx (HL.Var arrTmp) slotIdx valExpr
        let smiSet = HL.seqList (smiSetStmts @ [HL.Set(valTmp, valExpr)])
        let numericSet = HL.If(arrIsArray, arrSet, smiSet)
        let heapNumThenNumericSet = HL.seqList [heapNumConvert; numericSet]
        let branch = HL.If(isSymbol, symbolSet, HL.If(isString, strSet, HL.If(isHeapNum, heapNumThenNumericSet, numericSet)))
        (HL.Var valTmp, arrPre @ idxPre @ valPre @
            [HL.Set(arrTmp, arrExpr); HL.Set(idxTmp, idxExpr); branch])

    | EAssign(_, _) ->
        (HL.Const 0L, [])  // TODO: other assignments

    | ECompoundAssign(op, EVar name, value) when
        (match op with AndAssign | OrAssign | NullCoalesceAssign -> true | _ -> false) ->
        // Logical assignments: short-circuit semantics
        if Set.contains name ctx.ConstVars then
            failwithf "Cannot assign to const variable '%s'" name
        let rn = resolveVarName ctx name
        let (v, vPre) = compileExpr ctx value
        match op with
        | AndAssign ->
            // x &&= y → if (x is truthy) x = y
            // JS falsy values: false(4), null(2), undefined(3), Smi 0(1)
            // Check each falsy value; only assign if none match
            let assignStmt = HL.seqList(vPre @ [HL.Set(rn, v)])
            let noop = HL.seqList []
            // Nested: if x===false then noop else (if x===null then noop else (if x===undef then noop else (if x===0 then noop else assign)))
            let innermost = HL.If(HL.JsOp(JsStrictEq, [HL.Var rn; HL.Const 1L]), noop, assignStmt)
            let check3 = HL.If(HL.JsOp(JsStrictEq, [HL.Var rn; HL.Const(SpecialValues.undefinedValue())]), noop, innermost)
            let check2 = HL.If(HL.JsOp(JsStrictEq, [HL.Var rn; HL.Const(SpecialValues.nullValue())]), noop, check3)
            let stmt = HL.If(HL.JsOp(JsStrictEq, [HL.Var rn; HL.Const(SpecialValues.falseValue())]), noop, check2)
            (HL.Var rn, [stmt])
        | OrAssign ->
            // x ||= y → if (x is falsy) x = y
            // JS falsy values: false(4), null(2), undefined(3), Smi 0(1)
            let assignStmt = HL.seqList(vPre @ [HL.Set(rn, v)])
            let noop = HL.seqList []
            // If x matches any falsy value, assign
            let innermost = HL.If(HL.JsOp(JsStrictEq, [HL.Var rn; HL.Const 1L]), assignStmt, noop)
            let check3 = HL.If(HL.JsOp(JsStrictEq, [HL.Var rn; HL.Const(SpecialValues.undefinedValue())]), assignStmt, innermost)
            let check2 = HL.If(HL.JsOp(JsStrictEq, [HL.Var rn; HL.Const(SpecialValues.nullValue())]), assignStmt, check3)
            let stmt = HL.If(HL.JsOp(JsStrictEq, [HL.Var rn; HL.Const(SpecialValues.falseValue())]), assignStmt, check2)
            (HL.Var rn, [stmt])
        | NullCoalesceAssign ->
            // x ??= y → if (x === null || x === undefined) x = y
            let isNull = HL.JsOp(JsStrictEq, [HL.Var rn; HL.Const(SpecialValues.nullValue())])
            let isUndef = HL.JsOp(JsStrictEq, [HL.Var rn; HL.Const(SpecialValues.undefinedValue())])
            let isNullish = HL.JsOp(JsOr, [isNull; isUndef])
            let stmt = HL.If(isNullish,
                HL.seqList(vPre @ [HL.Set(rn, v)]),
                HL.seqList [])
            (HL.Var rn, [stmt])
        | _ -> (HL.Const 0L, [])  // unreachable

    | ECompoundAssign(op, EVar name, value) ->
        // x op= value  →  x = x op value
        if Set.contains name ctx.ConstVars then
            failwithf "Cannot assign to const variable '%s'" name
        let rn = resolveVarName ctx name
        let (v, vPre) = compileExpr ctx value
        let binOp =
            match op with
            | AddAssign -> BinOp.Add
            | SubAssign -> BinOp.Sub
            | MulAssign -> BinOp.Mul
            | DivAssign -> BinOp.Div
            | ModAssign -> BinOp.Mod
            | ExpAssign -> BinOp.Exp
            | BitAndAssign -> BinOp.BitAnd
            | BitOrAssign -> BinOp.BitOr
            | BitXorAssign -> BinOp.BitXor
            | ShlAssign -> BinOp.Shl
            | ShrAssign -> BinOp.Shr
            | UShrAssign -> BinOp.UShr
            | AndAssign | OrAssign | NullCoalesceAssign -> BinOp.Add  // unreachable
        // Compile as x = x op value
        let (result, resultPre) = compileExpr ctx (EBinary(binOp, EVar name, value))
        // Write through box pointer if variable is boxed (mutable capture)
        match Map.tryFind name ctx.BoxedVars with
        | Some boxVar ->
            let boxAddr = HL.Op(IAdd W64, [HL.Var boxVar; HL.HeapBase])
            (result, vPre @ resultPre @ [HL.Set(fresh ctx "_", HL.Store(W64, boxAddr, result))])
        | None ->
            (HL.Var rn, vPre @ resultPre @ [HL.Set(rn, result)])

    | ECompoundAssign(op, EProperty(EVar objName, prop), value) when not (Map.containsKey objName ctx.BoxedVars) ->
        // obj.prop op= value with known layout
        // NOTE: boxed vars excluded — HL.Var would read uninitialized variable instead of box cell
        let resolvedObj = resolveVarName ctx objName
        match Map.tryFind objName ctx.ObjectLayouts with
        | Some layout ->
            match Map.tryFind prop layout with
            | Some slotIdx ->
                let (valExpr, valPre) = compileExpr ctx value
                let oldVal = fresh ctx "oldval"
                let newVal = fresh ctx "newval"
                let slotConst = HL.Const (int64 slotIdx)
                let (getExpr, getStmts) = emitObjGet ctx (HL.Var resolvedObj) slotConst

                // Convert compound op to binary op
                let binOp =
                    match op with
                    | AddAssign -> BinOp.Add
                    | SubAssign -> BinOp.Sub
                    | MulAssign -> BinOp.Mul
                    | DivAssign -> BinOp.Div
                    | ModAssign -> BinOp.Mod
                    | ExpAssign -> BinOp.Exp
                    | BitAndAssign -> BinOp.BitAnd
                    | BitOrAssign -> BinOp.BitOr
                    | BitXorAssign -> BinOp.BitXor
                    | ShlAssign -> BinOp.Shl
                    | ShrAssign -> BinOp.Shr
                    | UShrAssign -> BinOp.UShr
                    | AndAssign | OrAssign | NullCoalesceAssign -> BinOp.Add  // unreachable

                // Compute new value: oldVal op value
                let (opResult, opPre) = compileExpr ctx (EBinary(binOp, EVar oldVal, value))
                let (_, setStmts) = emitObjSet ctx (HL.Var resolvedObj) slotConst (HL.Var newVal)

                // Bind oldVal so the binary op can reference it
                (HL.Var newVal, valPre @ getStmts @
                    [HL.Set(oldVal, getExpr)] @ opPre @
                    [HL.Set(newVal, opResult)] @ setStmts)
            | None -> (HL.Const 0L, [])
        | None -> (HL.Const 0L, [])

    | ECompoundAssign(op, EIndex(arr, idx), value) ->
        // arr[i] op= value
        let (arrExpr, arrPre) = compileExpr ctx arr
        let (idxExpr, idxPre) = compileExpr ctx idx
        let (valExpr, valPre) = compileExpr ctx value
        let arrTmp = fresh ctx "arr"
        let idxTmp = fresh ctx "idx"
        let oldVal = fresh ctx "oldval"
        let newVal = fresh ctx "newval"
        let slotIdx = HL.Op(IAdd W64, [HL.Op(IShr W64, [HL.Var idxTmp; HL.Const 3L]); HL.Const 1L])

        let (getExpr, getStmts) = emitObjGet ctx (HL.Var arrTmp) slotIdx

        // Convert compound op to binary op
        let binOp =
            match op with
            | AddAssign -> BinOp.Add
            | SubAssign -> BinOp.Sub
            | MulAssign -> BinOp.Mul
            | DivAssign -> BinOp.Div
            | ModAssign -> BinOp.Mod
            | ExpAssign -> BinOp.Exp
            | BitAndAssign -> BinOp.BitAnd
            | BitOrAssign -> BinOp.BitOr
            | BitXorAssign -> BinOp.BitXor
            | ShlAssign -> BinOp.Shl
            | ShrAssign -> BinOp.Shr
            | UShrAssign -> BinOp.UShr
            | AndAssign | OrAssign | NullCoalesceAssign -> BinOp.Add  // unreachable

        // Compute new value: oldVal op value
        let (opResult, opPre) = compileExpr ctx (EBinary(binOp, EVar oldVal, value))
        let (_, setStmts) = emitObjSet ctx (HL.Var arrTmp) slotIdx (HL.Var newVal)

        (HL.Var newVal, arrPre @ idxPre @ valPre @
            [HL.Set(arrTmp, arrExpr); HL.Set(idxTmp, idxExpr)] @
            getStmts @ [HL.Set(oldVal, getExpr)] @ opPre @
            [HL.Set(newVal, opResult)] @ setStmts)

    | ECompoundAssign(op, EProperty(EThis, prop), value) ->
        // this.prop op= value — read via IC, write via obj_set_prop
        let (readExpr, readPre) = compileExpr ctx (EProperty(EThis, prop))
        let oldVal = fresh ctx "oldval"
        let newVal = fresh ctx "newval"

        // Convert compound op to binary op
        let binOp =
            match op with
            | AddAssign -> BinOp.Add
            | SubAssign -> BinOp.Sub
            | MulAssign -> BinOp.Mul
            | DivAssign -> BinOp.Div
            | ModAssign -> BinOp.Mod
            | ExpAssign -> BinOp.Exp
            | BitAndAssign -> BinOp.BitAnd
            | BitOrAssign -> BinOp.BitOr
            | BitXorAssign -> BinOp.BitXor
            | ShlAssign -> BinOp.Shl
            | ShrAssign -> BinOp.Shr
            | UShrAssign -> BinOp.UShr
            | AndAssign | OrAssign | NullCoalesceAssign -> BinOp.Add  // unreachable

        // Compute new value: oldVal op value
        // Temporarily add oldVal to DeclaredVars so EVar oldVal resolves to HL.Var oldVal
        let prevDeclared = ctx.DeclaredVars
        ctx.DeclaredVars <- Set.add oldVal ctx.DeclaredVars
        let (opResult, opPre) = compileExpr ctx (EBinary(binOp, EVar oldVal, value))
        ctx.DeclaredVars <- prevDeclared
        // Write via obj_set_prop
        let (nameStr, namePre) = emitStringAlloc ctx prop
        let resultTmp = fresh ctx "thisCompound"
        (HL.Var newVal, readPre @
            [HL.Set(oldVal, readExpr)] @ opPre @
            [HL.Set(newVal, opResult)] @
            namePre @ [HL.Set(resultTmp, HL.Builtin("obj_set_prop", [HL.Var "__this"; nameStr; HL.Var newVal]))])

    | ECompoundAssign(op, EProperty(obj, prop), value) ->
        // Generic obj.prop op= value — read via obj_get_by_name, write via obj_set_prop
        let (objExpr, objPre) = compileExpr ctx obj
        let objTmp = fresh ctx "cobj"
        let (readExpr, readPre) = compileExpr ctx (EProperty(obj, prop))
        let oldVal = fresh ctx "oldval"
        let newVal = fresh ctx "newval"

        let binOp =
            match op with
            | AddAssign -> BinOp.Add
            | SubAssign -> BinOp.Sub
            | MulAssign -> BinOp.Mul
            | DivAssign -> BinOp.Div
            | ModAssign -> BinOp.Mod
            | ExpAssign -> BinOp.Exp
            | BitAndAssign -> BinOp.BitAnd
            | BitOrAssign -> BinOp.BitOr
            | BitXorAssign -> BinOp.BitXor
            | ShlAssign -> BinOp.Shl
            | ShrAssign -> BinOp.Shr
            | UShrAssign -> BinOp.UShr
            | AndAssign | OrAssign | NullCoalesceAssign -> BinOp.Add

        // Temporarily add oldVal to DeclaredVars so EVar oldVal resolves to HL.Var oldVal
        let prevDeclared = ctx.DeclaredVars
        ctx.DeclaredVars <- Set.add oldVal ctx.DeclaredVars
        let (opResult, opPre) = compileExpr ctx (EBinary(binOp, EVar oldVal, value))
        ctx.DeclaredVars <- prevDeclared
        let (nameStr, namePre) = emitStringAlloc ctx prop
        let resultTmp = fresh ctx "genCompound"
        (HL.Var newVal, objPre @ [HL.Set(objTmp, objExpr)] @
            readPre @ [HL.Set(oldVal, readExpr)] @ opPre @
            [HL.Set(newVal, opResult)] @
            namePre @ [HL.Set(resultTmp, HL.Builtin("obj_set_prop", [HL.Var objTmp; nameStr; HL.Var newVal]))])

    | ECompoundAssign(_, _, _) ->
        // Other compound assignments not yet supported
        (HL.Const 0L, [])

    | ETernary(cond, thenE, elseE) ->
        let (c, cPre) = compileExpr ctx cond
        // Save ObjectLayouts before then-branch so else-branch doesn't see then's mutations
        let savedLayouts = ctx.ObjectLayouts
        let (t, tPre) = compileExpr ctx thenE
        ctx.ObjectLayouts <- savedLayouts
        let (e, ePre) = compileExpr ctx elseE
        ctx.ObjectLayouts <- savedLayouts
        let tmp = fresh ctx "tern"
        // JsOp comparisons return tagged bool (4=false, 5=true)
        // Codegen compares against 4 (false) to determine truthiness
        let cBool = ensureBoolCond cond c
        let stmt = HL.If(cBool,
            HL.seqList(tPre @ [HL.Set(tmp, t)]),
            HL.seqList(ePre @ [HL.Set(tmp, e)]))
        (HL.Var tmp, cPre @ [stmt])

    | EObject props ->
        let hasSpread = props |> List.exists (fun (k, _) -> match k with PropSpread -> true | _ -> false)
        let hasComputed = props |> List.exists (fun (k, _) -> match k with PropExpr _ -> true | _ -> false)
        if hasSpread then
            // Object spread: {...src, x: 1} -> allocate empty obj, copy spread sources, set literal props
            let objTmp = fresh ctx "sobj"
            let emptyShape = ctx.Shapes.GetOrCreate(Map.empty)
            let (allocExpr, allocPre) = emitObjAlloc ctx 16 emptyShape.Id
            let mutable targetLayout = Map.empty<string, int>
            let mutable allPropStmts = []
            for (key, valueExpr) in props do
                match key with
                | PropSpread ->
                    match valueExpr with
                    | EVar srcName ->
                        match Map.tryFind srcName ctx.ObjectLayouts with
                        | Some srcLayout ->
                            let sortedSlots = srcLayout |> Map.toList |> List.sortBy snd |> List.filter (fun (k, _) -> k <> "__proto__")
                            for (prop, srcSlotIdx) in sortedSlots do
                                let srcSlotConst = HL.Const (int64 srcSlotIdx)
                                let (getExpr, getStmts) = emitObjGet ctx (HL.Var srcName) srcSlotConst
                                let tmpVal = fresh ctx "spreadVal"
                                let tgtSlotIdx =
                                    match Map.tryFind prop targetLayout with
                                    | Some idx -> idx
                                    | None ->
                                        let idx = nextSlot targetLayout
                                        targetLayout <- Map.add prop idx targetLayout
                                        idx
                                let tgtSlotConst = HL.Const (int64 tgtSlotIdx)
                                let (_, setStmts) = emitObjSet ctx (HL.Var objTmp) tgtSlotConst (HL.Var tmpVal)
                                allPropStmts <- allPropStmts @ getStmts @ [HL.Set(tmpVal, getExpr)] @ setStmts
                        | None -> ()
                    | _ ->
                        // Non-variable spread source: compile and use __obj_set_prop fallback
                        let (srcE, srcPre) = compileExpr ctx valueExpr
                        let srcTmp = fresh ctx "spreadSrc"
                        allPropStmts <- allPropStmts @ srcPre @ [HL.Set(srcTmp, srcE)]
                | PropName prop ->
                    let (valE, valPre) = compileExpr ctx valueExpr
                    let tgtSlotIdx =
                        match Map.tryFind prop targetLayout with
                        | Some idx -> idx
                        | None ->
                            let idx = nextSlot targetLayout
                            targetLayout <- Map.add prop idx targetLayout
                            idx
                    let tgtSlotConst = HL.Const (int64 tgtSlotIdx)
                    let (_, setStmts) = emitObjSet ctx (HL.Var objTmp) tgtSlotConst valE
                    allPropStmts <- allPropStmts @ valPre @ setStmts
                | PropExpr _ -> ()
            // Update shape
            let newShape = ctx.Shapes.GetOrCreate(targetLayout)
            let shapeWriteStmt = HL.Set(fresh ctx "_", HL.Store(W32, HL.Op(IAdd W64, [HL.Op(IAdd W64, [HL.Var objTmp; HL.HeapBase]); HL.Const 4L]), HL.Const newShape.Id))
            (HL.Var objTmp, allocPre @ [HL.Set(objTmp, allocExpr)] @ allPropStmts @ [shapeWriteStmt])
        elif hasComputed then
            // Computed property names: allocate empty object, set all properties via runtime builtin
            let objTmp = fresh ctx "cobj"
            let numSlots = props.Length
            let emptyShape = ctx.Shapes.GetOrCreate(Map.empty)
            let (allocExpr, allocPre) = emitObjAlloc ctx numSlots emptyShape.Id
            let propStmts =
                props |> List.collect (fun (key, valueExpr) ->
                    let (nameExpr, namePre) =
                        match key with
                        | PropName name -> emitStringAlloc ctx name
                        | PropExpr keyExpr ->
                            // Computed key may be a symbol - convert via __symbol_to_key if so
                            let (kE, kPre) = compileExpr ctx keyExpr
                            let kTmp = fresh ctx "ckey"
                            let kTag = HL.Op(IAnd W64, [HL.Var kTmp; HL.Const 7L])
                            let isSymbol = HL.Op(ICmp(W64, Eq), [kTag; HL.Const Js.Value.Tagged.Tag.Symbol])
                            let resolvedTmp = fresh ctx "rkey"
                            ctx.StringVars <- Set.add resolvedTmp ctx.StringVars
                            let resolve = HL.If(isSymbol,
                                HL.Set(resolvedTmp, HL.Builtin("symbol_to_key", [HL.Var kTmp])),
                                HL.Set(resolvedTmp, HL.Var kTmp))
                            (HL.Var resolvedTmp, kPre @ [HL.Set(kTmp, kE); resolve])
                        | PropSpread -> compileExpr ctx valueExpr  // shouldn't reach here
                    let (valExpr, valPre) = compileExpr ctx valueExpr
                    let resultTmp = fresh ctx "setProp"
                    namePre @ valPre @ [
                        HL.Set(resultTmp, HL.Builtin("obj_set_prop", [HL.Var objTmp; nameExpr; valExpr]))
                    ]
                )
            (HL.Var objTmp, allocPre @ [HL.Set(objTmp, allocExpr)] @ propStmts)
        else
            // Object literal: {x: 1, y: 2}
            // Build compile-time layout: prop name -> slot index
            let layout =
                props
                |> List.mapi (fun i (k, _) -> (match k with PropName n -> n | PropExpr _ | PropSpread -> ""), i)
                |> Map.ofList

            // Get or create shape for this layout
            let shape = ctx.Shapes.GetOrCreate(layout)

            let objTmp = fresh ctx "obj"
            let numSlots = if props.IsEmpty then 8 else props.Length

            // Allocate object using bump pointer allocation with shape ID
            let (allocExpr, allocPre) = emitObjAlloc ctx numSlots shape.Id
            let objAlloc = allocPre @ [HL.Set(objTmp, allocExpr)]

            // Set each property using inlined IR
            let propStmts =
                props |> List.mapi (fun slotIdx (_, valueExpr) ->
                    let (valE, valPre) = compileExpr ctx valueExpr
                    let slotConst = HL.Const (int64 slotIdx)
                    let (_, setStmts) = emitObjSet ctx (HL.Var objTmp) slotConst valE
                    valPre @ setStmts)
                |> List.concat

            (HL.Var objTmp, objAlloc @ propStmts)

    | EArray elems ->
        let hasSpread = elems |> List.exists (function ESpread _ -> true | _ -> false)
        if not hasSpread then
            // Array literal without spread: [1, 2, 3]
            // Use JsArray format: [Tag:4][Length:4][elem0:4]...[elemN:4]
            let arrTmp = fresh ctx "arr"
            let numElems = int64 elems.Length
            let smiLen = HL.Const ((numElems <<< 3) ||| 1L)
            let allocStmt = HL.Set(arrTmp, HL.Builtin("arr_alloc", [smiLen]))
            let elemStmts =
                elems |> List.mapi (fun i elem ->
                    let (elemE, elemPre) = compileExpr ctx elem
                    let smiIdx = HL.Const ((int64 i <<< 3) ||| 1L)
                    elemPre @ [HL.Set(fresh ctx "_", HL.Builtin("arr_set", [HL.Var arrTmp; smiIdx; elemE]))])
                |> List.concat
            (HL.Var arrTmp, [allocStmt] @ elemStmts)
        else
            // Array literal with spread: [...a, x, ...b]
            // Allocate empty array and push elements, then fix up alloc pointer
            // so subsequent heap allocations don't overwrite the pushed elements.
            let arrTmp = fresh ctx "sarr"
            let smiZero = HL.Const 1L  // Smi 0
            let allocStmt = HL.Set(arrTmp, HL.Builtin("arr_alloc", [smiZero]))
            let pushStmts =
                elems |> List.collect (fun elem ->
                    match elem with
                    | ESpread inner ->
                        // Spread: iterate through inner array and push each element
                        let (innerE, innerPre) = compileExpr ctx inner
                        let srcTmp = fresh ctx "spread"
                        let idxTmp = fresh ctx "si"
                        let lenTmp = fresh ctx "slen"
                        let elemTmp = fresh ctx "se"
                        let smiStep = HL.Const 8L  // Increment tagged Smi index by 1
                        // Get length as Smi
                        let lenExpr = HL.Builtin("arr_len_smi", [HL.Var srcTmp])
                        // Loop: for (i = 0; i < len; i++)
                        let loop = HL.While(
                            HL.Op(ICmp(W64, Lt), [HL.Var idxTmp; HL.Var lenTmp]),
                            HL.seqList [
                                HL.Set(elemTmp, HL.Builtin("arr_get", [HL.Var srcTmp; HL.Var idxTmp]))
                                HL.Set(fresh ctx "_", HL.Builtin("arr_push", [HL.Var arrTmp; HL.Var elemTmp]))
                                HL.Set(idxTmp, HL.Op(IAdd W64, [HL.Var idxTmp; smiStep]))
                            ])
                        innerPre @ [
                            HL.Set(srcTmp, innerE)
                            HL.Set(idxTmp, smiZero)
                            HL.Set(lenTmp, lenExpr)
                            loop
                        ]
                    | _ ->
                        let (elemE, elemPre) = compileExpr ctx elem
                        elemPre @ [HL.Set(fresh ctx "_", HL.Builtin("arr_push", [HL.Var arrTmp; elemE]))]
                )
            // Fix up alloc pointer: pushes wrote past the allocated header.
            // Call __arr_fixup_alloc which recomputes and bumps the alloc pointer
            // based on the array's actual length.
            let allocFixup = [
                HL.Set(fresh ctx "_", HL.Builtin("arr_fixup_alloc", [HL.Var arrTmp]))
            ]
            ctx.ArrayVars <- Set.add arrTmp ctx.ArrayVars
            (HL.Var arrTmp, [allocStmt] @ pushStmts @ allocFixup)

    | EIndex(EVar arrName, idx) when Set.contains arrName ctx.ArrayVars ->
        // JsArray access: arr[idx] using __arr_get builtin
        // For constant indices, add bounds check to return undefined for OOB
        let resolvedArr = resolveVarName ctx arrName
        let (idxExpr, idxPre) = compileExpr ctx idx
        match idx with
        | ENumber n when n >= 0.0 ->
            // Static index: emit bounds check (idx < length ? arr[idx] : undefined)
            let resultTmp = fresh ctx "arrElem"
            let lenTmp = fresh ctx "arrLen"
            let check = HL.Op(ICmp(W64, Lt), [idxExpr; HL.Var lenTmp])
            let getExpr = HL.Builtin("arr_get", [HL.Var resolvedArr; idxExpr])
            let branch = HL.If(check, HL.Set(resultTmp, getExpr), HL.Set(resultTmp, HL.Const Js.Value.Tagged.jsUndefined))
            (HL.Var resultTmp, idxPre @ [HL.Set(lenTmp, HL.Builtin("arr_len_smi", [HL.Var resolvedArr])); branch])
        | _ ->
            (HL.Builtin("arr_get", [HL.Var resolvedArr; idxExpr]), idxPre)

    | EIndex(arr, idx) when isStringExpr ctx idx ->
        // String-keyed property access: obj[strExpr] using __obj_get_by_name
        let (arrExpr, arrPre) = compileExpr ctx arr
        let (idxExpr, idxPre) = compileExpr ctx idx
        let resultTmp = fresh ctx "getByName"
        (HL.Var resultTmp, arrPre @ idxPre @ [HL.Set(resultTmp, HL.Builtin("obj_get_by_name", [arrExpr; idxExpr]))])

    | EIndex(arr, idx) ->
        // Generic indexed access: arr[idx]
        // Runtime check: string key, symbol key, or Smi numeric index
        let (arrExpr, arrPre) = compileExpr ctx arr
        let (idxExpr, idxPre) = compileExpr ctx idx
        let arrTmp = fresh ctx "iarr"
        let idxTmp = fresh ctx "iidx"
        let resultTmp = fresh ctx "idxResult"
        let idxTag = HL.Op(IAnd W64, [HL.Var idxTmp; HL.Const 7L])
        // Check if idx is a symbol immediate (tag = 6)
        let isSymbol = HL.Op(ICmp(W64, Eq), [idxTag; HL.Const Js.Value.Tagged.Tag.Symbol])
        let symKeyTmp = fresh ctx "symKey"
        ctx.StringVars <- Set.add symKeyTmp ctx.StringVars
        let symbolGet = HL.seqList [
            HL.Set(symKeyTmp, HL.Builtin("symbol_to_key", [HL.Var idxTmp]))
            HL.Set(resultTmp, HL.Builtin("obj_get_by_name", [HL.Var arrTmp; HL.Var symKeyTmp]))
        ]
        // Check if idx is heap pointer (tag=0) and non-null
        let isHeap = HL.Op(IAnd W64, [
            HL.Op(ICmp(W64, Eq), [idxTag; HL.Const 0L]);
            HL.Op(ICmp(W64, Ne), [HL.Var idxTmp; HL.Const 0L])])
        // Check if heap object is a string (heap tag byte = 1)
        let heapTag = HL.Load(W8, HL.Op(IAdd W64, [HL.Var idxTmp; HL.HeapBase]))
        let isString = HL.Op(IAnd W64, [isHeap; HL.Op(ICmp(W64, Eq), [heapTag; HL.Const 1L])])
        // Check if heap object is a HeapNumber (heap tag byte = 0)
        let isHeapNum = HL.Op(IAnd W64, [isHeap; HL.Op(ICmp(W64, Eq), [heapTag; HL.Const 0L])])
        // String path: __obj_get_by_name
        let stringGet = HL.Set(resultTmp, HL.Builtin("obj_get_by_name", [HL.Var arrTmp; HL.Var idxTmp]))
        // HeapNumber path: convert to Smi (truncate float to int, retag) then use numeric path
        let heapNumSmiTmp = fresh ctx "hnSmi"
        let heapNumGet = HL.seqList [
            HL.Set(heapNumSmiTmp, HL.Builtin("to_number", [HL.Var idxTmp]))
            HL.Set(idxTmp, HL.Var heapNumSmiTmp)
        ]
        // Smi path: runtime array element get (if arr is array), else slot-based object get.
        let arrIsHeap = HL.Op(IAnd W64, [
            HL.Op(ICmp(W64, Eq), [HL.Op(IAnd W64, [HL.Var arrTmp; HL.Const 7L]); HL.Const 0L]);
            HL.Op(ICmp(W64, Ne), [HL.Var arrTmp; HL.Const 0L])])
        let arrHeapTag = HL.Load(W8, HL.Op(IAdd W64, [HL.Var arrTmp; HL.HeapBase]))
        let arrIsArray =
            HL.Op(IAnd W64, [
                arrIsHeap
                HL.Op(IOr W64, [
                    HL.Op(ICmp(W64, Eq), [arrHeapTag; HL.Const 4L])
                    HL.Op(IOr W64, [
                        HL.Op(ICmp(W64, Eq), [arrHeapTag; HL.Const 5L])
                        HL.Op(ICmp(W64, Eq), [arrHeapTag; HL.Const 7L])  // forwarding pointer (relocated array)
                    ])
                ])
            ])
        let arrayGet = HL.Set(resultTmp, HL.Builtin("arr_get", [HL.Var arrTmp; HL.Var idxTmp]))
        // String bracket indexing: str[idx]
        let arrIsString =
            HL.Op(IAnd W64, [
                arrIsHeap
                HL.Op(ICmp(W64, Eq), [arrHeapTag; HL.Const 1L])])
        let stringIndexGet = HL.Set(resultTmp, HL.Builtin("str_get_index", [HL.Var arrTmp; HL.Var idxTmp]))
        // Non-array, non-string object numeric index: slot-based get
        let slotIdx = HL.Op(IShr W64, [HL.Var idxTmp; HL.Const 3L])
        let (smiGetExpr, smiGetStmts) = emitGenericIndexGet ctx (HL.Var arrTmp) slotIdx
        let smiGet = HL.seqList (smiGetStmts @ [HL.Set(resultTmp, smiGetExpr)])
        let numericGet = HL.If(arrIsArray, arrayGet, HL.If(arrIsString, stringIndexGet, smiGet))
        // HeapNumber: convert to Smi then execute same numeric path
        let heapNumThenNumeric = HL.seqList [heapNumGet; numericGet]
        let branch = HL.If(isSymbol, symbolGet, HL.If(isString, stringGet, HL.If(isHeapNum, heapNumThenNumeric, numericGet)))
        (HL.Var resultTmp, arrPre @ idxPre @ [HL.Set(arrTmp, arrExpr); HL.Set(idxTmp, idxExpr); branch])

    | EThis ->
        // 'this' is passed as parameter "__this" for constructor functions
        (HL.Var "__this", [])

    // ========================================================================
    // Error constructors (Round 4)
    // ========================================================================
    | ENew(EVar errType, args)
        when (match errType with
              | "Error" | "TypeError" | "RangeError" | "SyntaxError" | "ReferenceError" | "URIError" | "EvalError" -> true
              | _ -> false) ->
        // new Error("msg") -> allocate object with {message: "msg", name: "Error"}
        let msgExpr = if args.Length > 0 then args.[0] else EString ""
        compileExpr ctx (EObject [
            (PropName "message", msgExpr)
            (PropName "name", EString errType)
        ])

    // ========================================================================
    // Map collection (Round 6)
    // ========================================================================
    | ENew(EVar "Map", []) ->
        // new Map() -> allocate object with __size property at slot 0
        let objTmp = fresh ctx "map"
        let layout = Map.ofList [("__size", 0)]
        let shape = ctx.Shapes.GetOrCreate(layout)
        let (allocExpr, allocPre) = emitObjAlloc ctx 16 shape.Id
        let smiZero = HL.Const 1L  // Smi(0)
        let (_, setStmts) = emitObjSet ctx (HL.Var objTmp) (HL.Const 0L) smiZero
        (HL.Var objTmp, allocPre @ [HL.Set(objTmp, allocExpr)] @ setStmts)

    | ENew(EVar "Map", [arrExpr]) ->
        // new Map(entries) -> allocate map, then set each [key, value] pair
        let mapTmp = fresh ctx "map"
        let layout = Map.ofList [("__size", 0)]
        let shape = ctx.Shapes.GetOrCreate(layout)
        let (allocExpr, allocPre) = emitObjAlloc ctx 16 shape.Id
        let smiZero = HL.Const 1L
        let (_, initSizeStmts) = emitObjSet ctx (HL.Var mapTmp) (HL.Const 0L) smiZero
        let (arrE, arrPre) = compileExpr ctx arrExpr
        let arrTmp = fresh ctx "mapInitArr"
        ctx.ArrayVars <- Set.add arrTmp ctx.ArrayVars
        let lenTmp = fresh ctx "mapInitLen"
        let iTmp = fresh ctx "mapInitI"
        let pairTmp = fresh ctx "mapPair"
        let keyTmp = fresh ctx "mapInitKey"
        let valTmp = fresh ctx "mapInitVal"
        let keyStrTmp = fresh ctx "mapInitKeyStr"
        let setPropTmp = fresh ctx "mapInitSet"
        let sizeTmp = fresh ctx "mapInitSize"
        let newSizeTmp = fresh ctx "mapInitNewSize"
        let (sizeExpr, sizeStmts) = emitObjGet ctx (HL.Var mapTmp) (HL.Const 0L)
        let incrSize = HL.Op(IAdd W64, [HL.Var sizeTmp; HL.Const 8L])
        let (_, setSizeStmts) = emitObjSet ctx (HL.Var mapTmp) (HL.Const 0L) (HL.Var newSizeTmp)
        let loopBody = HL.seqList [
            // Get pair from entries array
            HL.Set(pairTmp, HL.Builtin("arr_get", [HL.Var arrTmp; HL.Var iTmp]))
            // Get key = pair[0] (Smi index 0 = 1L)
            HL.Set(keyTmp, HL.Builtin("arr_get", [HL.Var pairTmp; HL.Const 1L]))
            // Get value = pair[1] (Smi index 1 = 9L)
            HL.Set(valTmp, HL.Builtin("arr_get", [HL.Var pairTmp; HL.Const 9L]))
            // Convert key to string and set property
            HL.Set(keyStrTmp, HL.Builtin("to_string", [HL.Var keyTmp]))
            HL.Set(setPropTmp, HL.Builtin("obj_set_prop", [HL.Var mapTmp; HL.Var keyStrTmp; HL.Var valTmp]))
            // Increment __size
            HL.seqList sizeStmts
            HL.Set(sizeTmp, sizeExpr)
            HL.Set(newSizeTmp, incrSize)
            HL.seqList setSizeStmts
            HL.Set(iTmp, HL.Op(IAdd W64, [HL.Var iTmp; HL.Const 8L]))
        ]
        let allStmts =
            allocPre @ [HL.Set(mapTmp, allocExpr)] @ initSizeStmts @ arrPre @
            [HL.Set(arrTmp, arrE)
             HL.Set(lenTmp, HL.Builtin("arr_len_smi", [HL.Var arrTmp]))
             HL.Set(iTmp, HL.Const 1L)
             HL.While(HL.JsOp(JsLt, [HL.Var iTmp; HL.Var lenTmp]), loopBody)]
        (HL.Var mapTmp, allStmts)

    // ========================================================================
    // Set collection (Round 6)
    // ========================================================================
    | ENew(EVar "Set", []) ->
        // new Set() -> allocate object with __size property at slot 0
        let objTmp = fresh ctx "set"
        let layout = Map.ofList [("__size", 0)]
        let shape = ctx.Shapes.GetOrCreate(layout)
        let (allocExpr, allocPre) = emitObjAlloc ctx 16 shape.Id
        let smiZero = HL.Const 1L
        let (_, setStmts) = emitObjSet ctx (HL.Var objTmp) (HL.Const 0L) smiZero
        (HL.Var objTmp, allocPre @ [HL.Set(objTmp, allocExpr)] @ setStmts)

    | ENew(EVar "Set", [arrExpr]) ->
        // new Set(iterable) -> allocate set, then add each element
        let setTmp = fresh ctx "set"
        let layout = Map.ofList [("__size", 0)]
        let shape = ctx.Shapes.GetOrCreate(layout)
        let (allocExpr, allocPre) = emitObjAlloc ctx 16 shape.Id
        let smiZero = HL.Const 1L
        let (_, initSizeStmts) = emitObjSet ctx (HL.Var setTmp) (HL.Const 0L) smiZero
        let (arrE, arrPre) = compileExpr ctx arrExpr
        let arrTmp = fresh ctx "setInitArr"
        ctx.ArrayVars <- Set.add arrTmp ctx.ArrayVars
        let lenTmp = fresh ctx "setInitLen"
        let iTmp = fresh ctx "setInitI"
        let elemTmp = fresh ctx "setInitElem"
        let keyStrTmp = fresh ctx "setInitKey"
        let addTmp = fresh ctx "setInitAdd"
        let sizeTmp = fresh ctx "setInitSize"
        let newSizeTmp = fresh ctx "setInitNewSize"
        let (sizeExpr, sizeStmts) = emitObjGet ctx (HL.Var setTmp) (HL.Const 0L)
        let incrSize = HL.Op(IAdd W64, [HL.Var sizeTmp; HL.Const 8L])
        let (_, setSizeStmts) = emitObjSet ctx (HL.Var setTmp) (HL.Const 0L) (HL.Var newSizeTmp)
        let loopBody = HL.seqList [
            HL.Set(elemTmp, HL.Builtin("arr_get", [HL.Var arrTmp; HL.Var iTmp]))
            HL.Set(keyStrTmp, HL.Builtin("smi_to_string", [HL.Var elemTmp]))
            HL.Set(addTmp, HL.Builtin("obj_set_prop", [HL.Var setTmp; HL.Var keyStrTmp; HL.Const(SpecialValues.trueValue())]))
            // Increment __size
            HL.seqList sizeStmts
            HL.Set(sizeTmp, sizeExpr)
            HL.Set(newSizeTmp, incrSize)
            HL.seqList setSizeStmts
            HL.Set(iTmp, HL.Op(IAdd W64, [HL.Var iTmp; HL.Const 8L]))
        ]
        let allStmts =
            allocPre @ [HL.Set(setTmp, allocExpr)] @ initSizeStmts @ arrPre @
            [HL.Set(arrTmp, arrE)
             HL.Set(lenTmp, HL.Builtin("arr_len_smi", [HL.Var arrTmp]))
             HL.Set(iTmp, HL.Const 1L)
             HL.While(HL.JsOp(JsLt, [HL.Var iTmp; HL.Var lenTmp]), loopBody)]
        (HL.Var setTmp, allStmts)

    // ========================================================================
    // WeakMap / WeakSet (Round 8)
    // ========================================================================
    | ENew(EVar "WeakMap", []) ->
        // new WeakMap() -> allocate empty object (no size tracking needed)
        let objTmp = fresh ctx "wmap"
        let emptyShape = ctx.Shapes.GetOrCreate(Map.empty)
        let (allocExpr, allocPre) = emitObjAlloc ctx 16 emptyShape.Id
        (HL.Var objTmp, allocPre @ [HL.Set(objTmp, allocExpr)])

    | ENew(EVar "WeakSet", []) ->
        // new WeakSet() -> allocate empty object
        let objTmp = fresh ctx "wset"
        let emptyShape = ctx.Shapes.GetOrCreate(Map.empty)
        let (allocExpr, allocPre) = emitObjAlloc ctx 16 emptyShape.Id
        (HL.Var objTmp, allocPre @ [HL.Set(objTmp, allocExpr)])

    // new RegExp(pattern) or new RegExp(pattern, flags)
    | ENew(EVar "RegExp", args) when args.Length >= 1 && args.Length <= 2 ->
        let patArg = args.[0]
        let flagsArg = if args.Length > 1 then args.[1] else EString ""
        let (patE, patPre) = compileExpr ctx patArg
        let patTmp = fresh ctx "re_pat"
        let (flagsE, flagsPre) = compileExpr ctx flagsArg
        let flagsTmp = fresh ctx "re_flags"
        let compiledTmp = fresh ctx "re_new"
        let compileCall = HL.Builtin("regex_compile", [HL.Var patTmp; HL.Var flagsTmp])
        ctx.RegExpVars <- Set.add compiledTmp ctx.RegExpVars
        (HL.Var compiledTmp, patPre @ [HL.Set(patTmp, patE)] @ flagsPre @ [HL.Set(flagsTmp, flagsE); HL.Set(compiledTmp, compileCall)])

    | ENew(EVar ctorName, args) when Set.contains ctorName ctx.KnownFunctions || Map.containsKey ctorName ctx.FunctionCaptures ->
        // new Ctor(args) for known lambda-lifted function:
        // 1. Allocate new object
        // 2. Call Ctor with this=newObj (using JsCall for lambda-lifted functions)
        // 3. Return newObj

        // Apply function rename (same pattern as ECall handler)
        let isShadowed = Set.contains ctorName ctx.Params || Set.contains ctorName ctx.Locals
        let uniqueCtorName =
            if isShadowed then ctorName
            else
                match Map.tryFind ctorName ctx.FuncRenames with
                | Some uniqueName -> uniqueName
                | None -> ctorName

        // Pack rest arguments into array if constructor has rest param
        let args =
            match Map.tryFind uniqueCtorName ctx.RestParamFunctions with
            | Some restIdx when args.Length >= restIdx ->
                let normalArgs = args |> List.take restIdx
                let restArgs = args |> List.skip restIdx
                normalArgs @ [EArray restArgs]
            | _ -> args

        // Compile arguments
        let (argExprs, argPres) = args |> List.map (compileExpr ctx) |> List.unzip

        // Pad missing arguments with undefined
        let paddedArgs =
            match Map.tryFind uniqueCtorName ctx.FunctionParamCounts with
            | Some paramCount when argExprs.Length < paramCount ->
                let undefinedVal = HL.Const(SpecialValues.undefinedValue())
                argExprs @ List.replicate (paramCount - argExprs.Length) undefinedVal
            | _ -> argExprs

        // Allocate object with proto shape (__proto__ at slot 0)
        let protoShape = ctx.Shapes.GetOrCreate(Map.ofList [("__proto__", 0)])
        let (newObjExpr, allocStmts) = emitObjAlloc ctx 8 protoShape.Id
        let newObjTmp = fresh ctx "newobj"

        // Write prototype to slot 0 after allocation
        // Read .prototype from the constructor function at runtime via obj_get_by_name.
        // This handles closures where the compile-time proto variable isn't accessible.
        let protoTmp = fresh ctx "ctorproto"
        let (protoNameStr, protoNamePre) = emitStringAlloc ctx "prototype"
        let (ctorExpr, ctorPre) = compileExpr ctx (EVar ctorName)
        let protoReadStmts = ctorPre @ protoNamePre @ [HL.Set(protoTmp, HL.Builtin("obj_get_by_name", [ctorExpr; protoNameStr]))]
        let (_, protoSetStmts) = emitObjSet ctx (HL.Var newObjTmp) (HL.Const 0L) (HL.Var protoTmp)

        // Add lambda-lifted capture args if any
        let (capturedArgs, capturePreStmts) =
            match Map.tryFind uniqueCtorName ctx.FunctionCaptures with
            | Some captures ->
                let results = captures |> List.map (fun c ->
                    match Map.tryFind c ctx.BoxedVars with
                    | Some boxPtr -> (HL.Var boxPtr, [])
                    | None -> compileExpr ctx (EVar c))
                (results |> List.map fst, results |> List.collect snd)
            | None -> ([], [])

        // Call constructor with this=newObj in the JsCall this slot (first arg of HL.Call)
        // ALL functions have __this as first param, so newObj always goes in the this slot
        // For escaping functions, also prepend the closure argument
        let callResultTmp = fresh ctx "ctorret"
        // EscapingFunctions uses original names
        let isEscaping = Set.contains ctorName ctx.EscapingFunctions
        let (closureArgs, closureArgPre) =
            if isEscaping then
                let (closureExpr, closurePre) = compileExpr ctx (EVar ctorName)
                ([closureExpr], closurePre)
            else ([], [])
        let allArgs = closureArgs @ paddedArgs @ capturedArgs
        let callExpr = HL.Call(HL.Var uniqueCtorName, HL.Var newObjTmp :: allArgs)

        // Store __ctor__ tag for instanceof support
        let ctorHash = Builtins.hashPropertyName ctorName
        let ctorSmi = ((ctorHash <<< 3) ||| 1L) &&& 0xFFFFFFFFL
        let (ctorStrExpr, ctorStrPre) = emitStringAlloc ctx "__ctor__"
        let ctorTagTmp = fresh ctx "ctortag"

        let allPre =
            List.concat argPres @
            capturePreStmts @
            closureArgPre @
            protoReadStmts @
            allocStmts @
            [HL.Set(newObjTmp, newObjExpr)] @
            protoSetStmts @
            ctorStrPre @
            [HL.Set(ctorTagTmp, HL.Builtin("obj_set_prop", [HL.Var newObjTmp; ctorStrExpr; HL.Const ctorSmi]))]

        // If constructor returns a heap object, use that; otherwise use newObj
        let retTag = HL.Op(IAnd W64, [HL.Var callResultTmp; HL.Const 7L])
        let isHeapTag = HL.Op(ICmp(W64, Eq), [retTag; HL.Const 0L])
        let isNonNull = HL.Op(ICmp(W64, Ne), [HL.Var callResultTmp; HL.Const 0L])
        let resultTmp = fresh ctx "newresult"

        (HL.Var resultTmp, allPre @ [
            HL.Set(callResultTmp, callExpr)
            HL.If(isHeapTag,
                HL.If(isNonNull,
                    HL.Set(resultTmp, HL.Var callResultTmp),
                    HL.Set(resultTmp, HL.Var newObjTmp)),
                HL.Set(resultTmp, HL.Var newObjTmp))
        ])

    | ENew(ctor, args) ->
        // new Ctor(args) for closure-based constructor:
        // 1. Evaluate constructor expression
        // 2. Allocate new object
        // 3. Extract function pointer from closure
        // 4. Call Ctor with this=newObj via JsCallIndirect
        // 5. If ctor returns a heap object, return that; otherwise return newObj

        // Compile constructor expression
        let (ctorExpr, ctorPre) = compileExpr ctx ctor
        let ctorTmp = fresh ctx "ctor"

        // Compile arguments
        let (argExprs, argPres) = args |> List.map (compileExpr ctx) |> List.unzip

        // Allocate new object with proto shape (__proto__ at slot 0)
        let protoShape = ctx.Shapes.GetOrCreate(Map.ofList [("__proto__", 0)])
        let (newObjExpr, allocStmts) = emitObjAlloc ctx 8 protoShape.Id
        let newObjTmp = fresh ctx "newobj"

        // Write null proto to slot 0 (closure-based new — proto unknown at compile time)
        let (_, protoSetStmts) = emitObjSet ctx (HL.Var newObjTmp) (HL.Const 0L) (HL.Const 0L)

        // Extract function pointer from constructor closure
        let (funcPtr, funcPtrStmts) = emitClosureGetFunc ctx (HL.Var ctorTmp)

        // Call constructor with this=newObj in JsCall this slot, closure as first regular arg
        // ALL functions have params: [__this, __closure, ...]
        let callResultTmp = fresh ctx "ctorret"
        let allArgs = HL.Var ctorTmp :: argExprs
        let callExpr = HL.Call(funcPtr, HL.Var newObjTmp :: allArgs)

        let allPre =
            ctorPre @
            [HL.Set(ctorTmp, ctorExpr)] @
            List.concat argPres @
            allocStmts @
            [HL.Set(newObjTmp, newObjExpr)] @
            protoSetStmts @
            funcPtrStmts

        // If constructor returns a heap object, use that; otherwise use newObj
        let retTag = HL.Op(IAnd W64, [HL.Var callResultTmp; HL.Const 7L])
        let isHeapTag = HL.Op(ICmp(W64, Eq), [retTag; HL.Const 0L])
        let isNonNull = HL.Op(ICmp(W64, Ne), [HL.Var callResultTmp; HL.Const 0L])
        let resultTmp = fresh ctx "newresult"

        (HL.Var resultTmp, allPre @ [
            HL.Set(callResultTmp, callExpr)
            HL.If(isHeapTag,
                HL.If(isNonNull,
                    HL.Set(resultTmp, HL.Var callResultTmp),
                    HL.Set(resultTmp, HL.Var newObjTmp)),
                HL.Set(resultTmp, HL.Var newObjTmp))
        ])

    | EFunction(maybeName, parameters, body) ->
        // Function expression: creates a closure object at runtime
        // Always creates a closure since function expressions are first-class values

        // Generate a unique name for the function
        let funcName =
            match maybeName with
            | Some n -> n + "_" + string ctx.FreshCounter
            | None -> fresh ctx "anon"

        // Calculate captured variables (free vars minus params and function name)
        // Use freeVarsStmts to properly track local variable declarations
        // Only capture variables that are local in the enclosing scope (DeclaredVars).
        // Globals (not in DeclaredVars) are accessed via globalThis IC inside the function.
        let bodyFreeVars = freeVarsStmts body
        let paramSet = Set.ofList parameters
        let nonEscapingKnown = Set.difference ctx.KnownFunctions ctx.EscapingFunctions

        // Expand bodyFreeVars with captures of non-escaping known functions called in the body.
        // When this function calls a non-escaping (lambda-lifted) function, the compiler appends
        // that function's captures as extra arguments at the call site. These extra arguments
        // reference variables that must be available in THIS function's scope, so they must be
        // captured here too.
        let calledNonEsc = calledKnownFuncsStmts nonEscapingKnown body
        let transitiveVars =
            calledNonEsc |> Set.fold (fun acc origName ->
                // Look up captures using renamed name (FunctionCaptures uses renamed names)
                let renamedName =
                    match Map.tryFind origName ctx.FuncRenames with
                    | Some n -> n
                    | None -> origName
                match Map.tryFind renamedName ctx.FunctionCaptures with
                | Some caps -> Set.union acc (Set.ofList caps)
                | None -> acc
            ) Set.empty
        let bodyFreeVars = Set.union bodyFreeVars transitiveVars
        // Remove locally declared names: var declarations shadow outer captures
        let bodyFreeVars = Set.difference bodyFreeVars (collectAllDeclaredNames body)

        let captured = computeCaptures bodyFreeVars (Some funcName) paramSet nonEscapingKnown ctx.DeclaredVars ctx.BoxedVars ctx.Globals

        // Detect mutable captures: vars that are both captured and assigned in body,
        // OR already boxed at the outer scope (must pass through box pointer, not value)
        let bodyAssigned = assignedVarsStmts body
        let mutableCaptures = captured |> List.filter (fun v -> Set.contains v bodyAssigned || Map.containsKey v ctx.BoxedVars) |> Set.ofList

        // Check if function body uses 'this'
        let bodyUsesThis = usesThisStmts body

        // Detect and strip rest parameter
        let hasRest = parameters |> List.exists (fun p -> p.StartsWith("..."))
        let (nonRestParams, restParamName) =
            if hasRest then
                let rest = parameters |> List.find (fun p -> p.StartsWith("..."))
                let restName = rest.Substring(3)
                let nonRest = parameters |> List.filter (fun p -> not (p.StartsWith("...")))
                (nonRest, Some restName)
            else
                (parameters, None)
        // Track declared arity for Function.prototype.length.
        ctx.FunctionParamCounts <- Map.add funcName nonRestParams.Length ctx.FunctionParamCounts

        // Function takes __this as first parameter (JsCall this slot), closure as second
        // ALL functions have __this as first param in the JsCall convention
        // Rest param is NOT in the params list — it's built from the frame in the prologue
        let closureParam = "__closure"
        let liftedParams = "__this" :: closureParam :: nonRestParams

        // Store closure layout for accessing captures
        let closureLayout =
            captured |> List.mapi (fun i v -> (v, i)) |> Map.ofList
        ctx.ClosureLayouts <- Map.add funcName closureLayout ctx.ClosureLayouts

        // Build BoxedVars map for inner function context
        let innerBoxedVars =
            captured
            |> List.choose (fun v ->
                if Set.contains v mutableCaptures then
                    Some (v, "__box_" + v)
                else None)
            |> Map.ofList

        // Pre-collect function declaration names for KnownFunctions (JS hoists function names)
        // Generate unique names for function definitions to avoid collisions across IIFEs.
        // KnownFunctions uses ORIGINAL names (for capture computation); FuncRenames maps
        // original → unique for FunDef.Name and HL.JsCall.
        let bodyFuncRenames =
            body |> List.choose (function
                | SFunction(n, _, _) ->
                    ctx.FreshCounter <- ctx.FreshCounter + 1
                    Some (n, n + "_fn" + string ctx.FreshCounter)
                | _ -> None)
            |> Map.ofList
        let bodyFuncNames =
            body |> List.choose (function SFunction(n, _, _) -> Some n | _ -> None) |> Set.ofList

        // Parameters shadow outer-scope known functions: remove them from KnownFunctions
        // so that captures of parameter values aren't incorrectly filtered as nonEscapingKnown
        let paramNameSet = Set.ofList nonRestParams |> fun s -> match restParamName with Some rp -> Set.add rp s | None -> s

        // Compute transitive captures for all function declarations in this body.
        // When lambda-lifted function F calls lambda-lifted function G, F must also
        // capture everything G captures (the compiler expands F's call to G with G's captures).
        let funcDeclaredVars = ctx.DeclaredVars |> Set.union (Set.ofList liftedParams) |> Set.union (Set.ofList captured) |> Set.union (collectAllDeclaredNames body) |> fun s -> match restParamName with Some rp -> Set.add rp s | None -> s
        let funcDecls =
            body |> List.choose (function
                | SFunction(n, params, body) -> Some (n, params, body)
                | _ -> None)
        let allKnown = Set.add funcName ctx.KnownFunctions |> Set.union bodyFuncNames |> fun s -> Set.difference s paramNameSet
        let transitiveCaptures =
            if funcDecls.Length > 1 then
                computeTransitiveCaptures funcDecls allKnown ctx.EscapingFunctions funcDeclaredVars ctx.BoxedVars ctx.Globals
            else
                Map.empty


        // Compile function body - captures are loaded from closure
        // Save and restore __this__ layout to avoid polluting outer scope
        let savedThisLayout = Map.tryFind "__this__" ctx.ObjectLayouts
        ctx.ObjectLayouts <- Map.remove "__this__" ctx.ObjectLayouts
        if bodyUsesThis then
            ctx.ObjectLayouts <- Map.add "__this__" (Map.ofList [("__proto__", 0)]) ctx.ObjectLayouts
        // Locals = non-function body declarations. These shadow inherited FuncRenames,
        // preventing e.g. `var r = []` from being renamed to `r_fn4` when the parent
        // scope has `function r(...)` renamed via FuncRenames.
        let bodyVarOnlyDecls = Set.difference (collectAllDeclaredNames body) bodyFuncNames

        // Pre-compute inner-scope boxing: local var declarations that are captured by
        // closure-creating functions (escaping SFunctions or EFunction expressions) need
        // boxing. Without boxing, closures capture the variable's VALUE at creation
        // time (which may be undefined if var assignment hasn't executed yet). With
        // boxing, closures capture a POINTER to a mutable cell, and later assignments
        // update the cell. Non-escaping (lambda-lifted) SFunctions don't need boxing
        // because captures are passed as extra parameters by value.
        let allCapturedByFuncs = varsCapturedByNestedFuncs ctx.EscapingFunctions body
        let varsCapturedByEscapingInBody =
            allCapturedByFuncs
            |> Set.filter (fun v ->
                not (Set.contains v bodyFuncNames) &&
                Set.contains v bodyVarOnlyDecls &&
                not (isPreludeGlobal v) &&
                not (Map.containsKey v ctx.Globals))


        let (innerScopeBoxAlloc, innerScopeBoxMap) =
            varsCapturedByEscapingInBody |> Set.toList |> List.fold (fun (stmts, bmap) varName ->
                let boxPtrVar = fresh ctx ("__isbox_" + varName)
                let boxAbsVar = fresh ctx ("__isboxabs_" + varName)
                let newPtrVar = fresh ctx "__isboxnewptr"
                let allocStmts = [
                    HL.Set(boxAbsVar, HL.AllocPtr)
                    HL.Set(fresh ctx "_", HL.Store(W64, HL.Var boxAbsVar, HL.Const(SpecialValues.undefinedValue())))
                    HL.Set(newPtrVar, HL.AllocPtrSet(HL.Op(IAdd W64, [HL.Var boxAbsVar; HL.Const 8L])))
                    HL.Set(boxPtrVar, HL.Op(ISub W64, [HL.Var boxAbsVar; HL.HeapBase]))
                ]
                (stmts @ allocStmts, Map.add varName boxPtrVar bmap)
            ) ([], Map.empty)

        // Include box pointer variable names in DeclaredVars so they resolve correctly
        // when used as capture arguments at lambda-lifted (non-escaping) call sites.
        // Without this, `EVar "__isbox_Z"` falls to the globalThis IC path instead of
        // resolving to the local IR variable.
        let boxPtrVarNames = innerScopeBoxMap |> Map.toList |> List.map snd |> Set.ofList
        let funcCtx = { ctx with
                          Params = Set.ofList liftedParams
                          Locals = bodyVarOnlyDecls
                          KnownFunctions = Set.add funcName ctx.KnownFunctions |> Set.union bodyFuncNames |> fun s -> Set.difference s paramNameSet
                          BoxedVars = Map.foldBack Map.add innerScopeBoxMap innerBoxedVars
                          InThisFunction = bodyUsesThis
                          InEscapingFunction = true
                          DeclaredVars = Set.union funcDeclaredVars boxPtrVarNames
                          FuncRenames = Map.foldBack Map.add bodyFuncRenames ctx.FuncRenames
                          PrecomputedCaptures = transitiveCaptures }

        // Pre-populate FunctionCaptures from transitive captures for non-escaping functions.
        // This ensures that when nested EFunctions inside SFunction bodies are compiled,
        // they can look up the captures of sibling non-escaping functions to account for
        // lambda-lifting expansion at call sites.
        for KeyValue(origName, captures) in transitiveCaptures do
            if not (Set.contains origName ctx.EscapingFunctions) then
                let renamedName =
                    match Map.tryFind origName bodyFuncRenames with
                    | Some n -> n
                    | None -> origName
                funcCtx.FunctionCaptures <- Map.add renamedName captures funcCtx.FunctionCaptures

        // Build rest param prologue if needed
        // For escaping functions, frame args are: [__closure, param1, param2, ..., restArgs...]
        // skipCount = 1 (__closure) + number of non-rest user params
        let restPrologue =
            match restParamName with
            | Some rp ->
                funcCtx.ArrayVars <- Set.add rp funcCtx.ArrayVars
                emitRestParamPrologue funcCtx rp (1 + nonRestParams.Length)
            | None -> []

        // Generate capture loading preamble
        let captureLoads =
            captured |> List.mapi (fun i capturedVar ->
                let (loadExpr, loadStmts) = emitClosureGetCapture funcCtx (HL.Var closureParam) i
                if Set.contains capturedVar mutableCaptures then
                    // Mutable capture: closure holds box pointer, load it into box var
                    let boxVar = "__box_" + capturedVar
                    loadStmts @ [HL.Set(boxVar, loadExpr)]
                else
                    // Apply FuncRenames: EVar resolves through FuncRenames, so the loaded
                    // capture must be stored under the renamed name to match
                    let resolvedName =
                        match Map.tryFind capturedVar funcCtx.FuncRenames with
                        | Some renamed -> renamed
                        | None -> capturedVar
                    loadStmts @ [HL.Set(resolvedName, loadExpr)]
            ) |> List.concat

        // Initialize all var-declared names to undefined (JS hoisting semantics).
        // This is needed because function declarations (also hoisted) may capture
        // these variables via closures, and the closure allocation happens before
        // the var assignment in source order.
        // Use RENAMED names for function declarations (FuncRenames) so the init
        // matches the variable name that compileExpr/compileStmt will produce.
        let allDeclaredNames = collectAllDeclaredNames body
        let varInitStmts =
            allDeclaredNames
            |> Set.toList
            |> List.choose (fun name ->
                // Only init vars that aren't params/captures (already set above)
                if Set.contains name (Set.ofList liftedParams) || List.contains name captured then None
                // Skip boxed vars: their box cells are initialized in innerScopeBoxAlloc
                elif Map.containsKey name funcCtx.BoxedVars then None
                else
                    // Only apply FuncRenames for function declarations in the body.
                    // Var declarations that shadow outer function names must use the
                    // original name (isShadowed prevents renaming in the body).
                    let resolvedName =
                        if Set.contains name bodyVarOnlyDecls then name
                        else
                            match Map.tryFind name funcCtx.FuncRenames with
                            | Some rn -> rn
                            | None -> name
                    Some (HL.Set(resolvedName, jsUndefined)))

        // Two-phase closure creation for escaping function declarations.
        // Phase 1: Allocate closures and assign names for ALL escaping functions.
        // This ensures mutual references work: when U captures V and U is declared
        // before V, V's closure already exists when U's captures are set.
        let escapingFuncDecls =
            body |> List.choose (function
                | SFunction(origName, _, _) when Set.contains origName funcCtx.EscapingFunctions ->
                    // Only pre-allocate when we have pre-computed captures (from transitive capture analysis).
                    // Without pre-computed captures, the SFunction handler computes captures from scratch,
                    // which might differ from an empty list. In that case, let SFunction handler do full allocation.
                    match Map.tryFind origName funcCtx.PrecomputedCaptures with
                    | Some captures ->
                        let renamedName =
                            match Map.tryFind origName funcCtx.FuncRenames with
                            | Some n -> n
                            | None -> origName
                        Some (origName, renamedName, captures)
                    | None -> None
                | _ -> None)
        let (funcPreAllocCode, preAllocMap) =
            escapingFuncDecls |> List.fold (fun (stmts, pmap) (origName, renamedName, captures) ->
                let closureTmp = fresh funcCtx ("preclos_" + origName)
                let (closureAlloc, allocStmts) = emitClosureAlloc funcCtx (List.length captures)
                let funcPtrStmts = emitClosureSetFunc funcCtx (HL.Var closureTmp) renamedName
                let code = allocStmts @ [HL.Set(closureTmp, closureAlloc)] @ funcPtrStmts @ [HL.Set(renamedName, HL.Var closureTmp)]
                (stmts @ code, Map.add origName closureTmp pmap)
            ) ([], Map.empty)
        // Pass pre-allocated closure map to SFunction handler
        funcCtx.PreAllocatedClosures <- preAllocMap

        // Compile body statements in source order (no reordering)
        // SFunction handler will skip allocation for pre-allocated closures and only set captures.
        let bodyStmts = body |> List.map (compileStmt funcCtx)
        // JS functions with no explicit return must return undefined on fallthrough.
        let funcBody = HL.seqList (restPrologue @ captureLoads @ varInitStmts @ funcPreAllocCode @ innerScopeBoxAlloc @ bodyStmts @ [HL.Return [HL.Const(SpecialValues.undefinedValue())]])
        // Restore __this__ layout
        match savedThisLayout with
        | Some l -> ctx.ObjectLayouts <- Map.add "__this__" l ctx.ObjectLayouts
        | None -> ctx.ObjectLayouts <- Map.remove "__this__" ctx.ObjectLayouts

        // Merge any functions added by inner functions back to parent
        ctx.Functions <- funcCtx.Functions
        ctx.FuncTableIndices <- funcCtx.FuncTableIndices
        ctx.FreshCounter <- funcCtx.FreshCounter

        ctx.Functions <- (funcName, liftedParams, restParamName, funcBody) :: ctx.Functions

        // At runtime, allocate closure and store function pointer + captures
        let closureTmp = fresh ctx "fnClos"
        let (closureAlloc, allocStmts) = emitClosureAlloc ctx (List.length captured)
        let funcPtrStmts = emitClosureSetFunc ctx (HL.Var closureTmp) funcName

        // For mutable captures: allocate box in enclosing scope.
        // Skip variables already boxed at outer scope (they share the existing box).
        let (boxAllocStmts, boxVarMap) =
            captured
            |> List.choose (fun v ->
                if Set.contains v mutableCaptures && not (Map.containsKey v ctx.BoxedVars) then Some v else None)
            |> List.fold (fun (stmts, bmap) v ->
                let boxPtrVar = fresh ctx ("box_" + v)
                let boxAbsVar = fresh ctx ("boxabs_" + v)
                let newPtrVar = fresh ctx "newboxptr"
                // Resolve through FuncRenames + boxed vars for initial value
                let (initValExpr, initValPre) = compileExpr ctx (EVar v)
                let initValTmp = fresh ctx "boxinit"
                let allocStmts = initValPre @ [
                    HL.Set(initValTmp, initValExpr)
                    // Allocate box: get absolute address, store initial value, bump alloc ptr
                    HL.Set(boxAbsVar, HL.AllocPtr)
                    HL.Set(fresh ctx "_", HL.Store(W64, HL.Var boxAbsVar, HL.Var initValTmp))
                    HL.Set(newPtrVar, HL.AllocPtrSet(HL.Op(IAdd W64, [HL.Var boxAbsVar; HL.Const 8L])))
                    // Convert to offset for storage in closure captures
                    HL.Set(boxPtrVar, HL.Op(ISub W64, [HL.Var boxAbsVar; HL.HeapBase]))
                ]
                (stmts @ allocStmts, Map.add v boxPtrVar bmap)
            ) ([], Map.empty)

        // Update outer scope to read/write mutable captures through box pointers
        if not boxVarMap.IsEmpty then
            ctx.BoxedVars <- Map.foldBack Map.add boxVarMap ctx.BoxedVars

        let captureStmts =
            captured |> List.mapi (fun i capturedVar ->
                if Set.contains capturedVar mutableCaptures then
                    // Store box pointer (not value) into closure.
                    // Use newly allocated box if available, otherwise use existing outer box.
                    match Map.tryFind capturedVar boxVarMap with
                    | Some boxPtrVar ->
                        emitClosureSetCapture ctx (HL.Var closureTmp) i (HL.Var boxPtrVar)
                    | None ->
                        match Map.tryFind capturedVar ctx.BoxedVars with
                        | Some outerBoxPtr ->
                            emitClosureSetCapture ctx (HL.Var closureTmp) i (HL.Var outerBoxPtr)
                        | None -> failwithf "Mutable capture '%s' has no box" capturedVar
                else
                    // Use proper variable reading (handles globals via ICGet)
                    let (valExpr, valPre) = compileExpr ctx (EVar capturedVar)
                    let valTmp = fresh ctx "capval"
                    valPre @ [HL.Set(valTmp, valExpr)] @ emitClosureSetCapture ctx (HL.Var closureTmp) i (HL.Var valTmp)
            ) |> List.concat

        // Return closure pointer as the expression value
        let allStmts = boxAllocStmts @ allocStmts @ [HL.Set(closureTmp, closureAlloc)] @ funcPtrStmts @ captureStmts
        (HL.Var closureTmp, allStmts)

    | EAwait(promise) ->
        // Await expression: generate HL.Await which goes through CPS conversion
        // CPS will expand it to proper control flow using promise intrinsics:
        // - If resolved: get value and continue
        // - If pending: save continuation, return async function's promise
        //
        // await can only be used inside async functions
        let (promiseExpr, promisePre) = compileExpr ctx promise

        match ctx.AsyncPromiseVar with
        | Some asyncPromise ->
            // Inside async function: generate proper HL.Await
            // The CPS conversion will handle suspension/resumption
            let resultTmp = fresh ctx "awaited"
            (HL.Var resultTmp, promisePre @ [
                HL.Set(resultTmp, HL.Await(promiseExpr, asyncPromise))
            ])
        | None ->
            // Outside async function: await on SMI returns directly,
            // await on resolved promise returns value (synchronous fallback)
            let valueTmp = fresh ctx "awaitValue"
            let resultTmp = fresh ctx "awaited"

            // Check if value is SMI (LSB=0)
            let isSmi = HL.Op(ICmp(W64, Eq), [
                HL.Op(IAnd(W64), [HL.Var valueTmp; HL.Lit(HL.LInt 1L)])
                HL.Lit(HL.LInt 0L)
            ])

            // For non-SMI, try to get resolved value synchronously
            let promiseValue =
                let stateTmp = fresh ctx "promiseState"
                let valueTmpResult = fresh ctx "promiseVal"
                let stateExpr = HL.Builtin("promise_get_state", [HL.Var valueTmp])
                let valueExpr = HL.Builtin("promise_get_value", [HL.Var valueTmp])
                HL.seqList [
                    HL.Set(stateTmp, stateExpr)
                    HL.Set(valueTmpResult,
                        HL.If(
                            HL.Op(ICmp(W64, Eq), [HL.Var stateTmp; HL.Lit(HL.LInt 0L)]),
                            valueExpr,
                            HL.Lit(HL.LInt 0L)  // Pending/rejected: return 0 (sync fallback)
                        ))
                    HL.Var valueTmpResult
                ]

            (HL.Var resultTmp, promisePre @ [
                HL.Set(valueTmp, promiseExpr)
                HL.Set(resultTmp,
                    HL.If(isSmi,
                        HL.Var valueTmp,
                        promiseValue))
            ])

    | EAsyncFunction(maybeName, parameters, body) ->
        // Async function expression: similar to regular function but returns a promise
        // The function body is wrapped in promise creation and await handling

        // Generate a unique name for the async function
        let funcName =
            match maybeName with
            | Some n -> "async_" + n + "_" + string ctx.FreshCounter
            | None -> fresh ctx "async_anon"

        // Calculate captured variables
        let bodyFreeVars = freeVarsStmts body
        let paramSet = Set.ofList parameters
        let nonEscapingKnown = Set.difference ctx.KnownFunctions ctx.EscapingFunctions
        let captured = computeCaptures bodyFreeVars (Some funcName) paramSet nonEscapingKnown ctx.DeclaredVars ctx.BoxedVars ctx.Globals

        // Function takes closure as first parameter
        let closureParam = "__closure"
        let liftedParams = closureParam :: parameters

        // Store closure layout
        let closureLayout =
            captured |> List.mapi (fun i v -> (v, i)) |> Map.ofList
        ctx.ClosureLayouts <- Map.add funcName closureLayout ctx.ClosureLayouts

        // Generate promise variable name BEFORE creating funcCtx so it's available
        let promiseTmp = fresh ctx "asyncPromise"

        // Compile function body with async context (includes AsyncPromiseVar)
        let funcCtx = { ctx with
                          Params = Set.ofList liftedParams
                          Locals = Set.empty
                          KnownFunctions = Set.add funcName ctx.KnownFunctions
                          AsyncPromiseVar = Some promiseTmp
                          DeclaredVars = ctx.DeclaredVars |> Set.union (Set.ofList liftedParams) |> Set.union (Set.ofList captured) |> Set.union (collectAllDeclaredNames body) }

        // Generate capture loading preamble
        let captureLoads =
            captured |> List.mapi (fun i capturedVar ->
                let (loadExpr, loadStmts) = emitClosureGetCapture funcCtx (HL.Var closureParam) i
                loadStmts @ [HL.Set(capturedVar, loadExpr)]
            ) |> List.concat

        // Create promise via builtin call
        let promiseCreateExpr = HL.Builtin("promise_create", [HL.Const 0L])

        // Compile body statements (which may contain await expressions)
        // The body will use SReturn which will resolve the promise and return it
        let bodyStmts = body |> List.map (compileStmt funcCtx)

        // Async function body: capture loads, create promise, run body
        // Body's return statements will resolve the promise via AsyncPromiseVar
        // Add a fallback return in case there's no explicit return
        let asyncBody = HL.seqList (
            captureLoads @
            [HL.Set(promiseTmp, promiseCreateExpr)] @
            bodyStmts @
            // Fallback: if body falls through without return, return unresolved promise
            [HL.Return [HL.Var promiseTmp]]
        )

        ctx.Functions <- (funcName, liftedParams, None, asyncBody) :: ctx.Functions

        // At runtime, allocate closure and store function pointer + captures
        let closureTmp = fresh ctx "asyncClos"
        let (closureAlloc, allocStmts) = emitClosureAlloc ctx (List.length captured)
        let funcPtrStmts = emitClosureSetFunc ctx (HL.Var closureTmp) funcName
        let captureStmts =
            captured |> List.mapi (fun i capturedVar ->
                emitClosureSetCapture ctx (HL.Var closureTmp) i (HL.Var capturedVar)
            ) |> List.concat

        let allStmts = allocStmts @ [HL.Set(closureTmp, closureAlloc)] @ funcPtrStmts @ captureStmts
        (HL.Var closureTmp, allStmts)

    | EYield(expr) ->
        match ctx.GeneratorStateVar with
        | Some genStateVar ->
            let (valueExpr, valuePre) = compileExpr ctx expr
            let resultTmp = fresh ctx "yieldResult"
            (HL.Var resultTmp,
             valuePre @ [HL.Set(resultTmp, HL.Yield(valueExpr, genStateVar))])
        | None -> failwith "yield outside generator function"

    | EYieldStar(expr) ->
        // Desugar yield* to a loop: compile equivalent AST
        // var __ys_N = expr; var __ysval_N;
        // while(true) { var __yr_N = __ys_N.next(); if(__yr_N.done) { __ysval_N = __yr_N.value; break; } yield __yr_N.value; }
        // result = __ysval_N
        let n = ctx.FreshCounter
        ctx.FreshCounter <- ctx.FreshCounter + 1
        let iterName = sprintf "__ys_%d" n
        let resultName = sprintf "__yr_%d" n
        let valName = sprintf "__ysval_%d" n
        let desugared = SBlock [
            SVar(iterName, Some expr)
            SVar(valName, None)
            SWhile(EBool true, SBlock [
                SVar(resultName, Some (ECall(EProperty(EVar iterName, "next"), [])))
                SIf(EProperty(EVar resultName, "done"),
                    SBlock [SExpr(EAssign(EVar valName, EProperty(EVar resultName, "value"))); SBreak None],
                    None)
                SExpr(EYield(EProperty(EVar resultName, "value")))
            ])
        ]
        let stmts = compileStmt ctx desugared
        let (valExpr, valPre) = compileExpr ctx (EVar valName)
        (valExpr, [stmts] @ valPre)

    | EGeneratorFunction(maybeName, parameters, body) ->
        // Generator function expression: creates a generator object with .next() method
        let funcName =
            match maybeName with
            | Some n -> "gen_" + n + "_" + string ctx.FreshCounter
            | None -> fresh ctx "gen_anon"

        let bodyFreeVars = freeVarsStmts body
        let paramSet = Set.ofList parameters
        let nonEscapingKnown = Set.difference ctx.KnownFunctions ctx.EscapingFunctions
        let captured = computeCaptures bodyFreeVars (Some funcName) paramSet nonEscapingKnown ctx.DeclaredVars ctx.BoxedVars ctx.Globals

        // The outer function (called when user calls gen(args)) sets up state
        let closureParam = "__closure"
        let liftedParams = closureParam :: parameters

        let closureLayout =
            captured |> List.mapi (fun i v -> (v, i)) |> Map.ofList
        ctx.ClosureLayouts <- Map.add funcName closureLayout ctx.ClosureLayouts

        let genStateTmp = fresh ctx "genState"

        // Body function name (the inner function that gets saved as continuation)
        let bodyFuncName = funcName + "_body"

        // The body function takes (__closure) and runs the generator body
        // It captures genState + all captured vars from outer scope + parameters
        let bodyCaptured = genStateTmp :: parameters @ captured
        let bodyClosureParam = "__closure"
        let bodyLiftedParams = [bodyClosureParam; "_genInput"]

        let bodyClosureLayout =
            bodyCaptured |> List.mapi (fun i v -> (v, i)) |> Map.ofList
        ctx.ClosureLayouts <- Map.add bodyFuncName bodyClosureLayout ctx.ClosureLayouts

        // Captured values are loaded into plain locals in the generator body.
        // Drop boxed-var indirections for those names so EVar resolves to the
        // captured local directly.
        let bodyBoxedVars =
            captured
            |> List.fold (fun m v -> Map.remove v m) ctx.BoxedVars

        let funcCtx = { ctx with
                          Params = Set.ofList bodyLiftedParams
                          Locals = Set.empty
                          KnownFunctions = Set.add funcName (Set.add bodyFuncName ctx.KnownFunctions)
                          GeneratorStateVar = Some genStateTmp
                          AsyncPromiseVar = None
                          InEscapingFunction = true
                          BoxedVars = bodyBoxedVars
                          DeclaredVars = ctx.DeclaredVars |> Set.union (Set.ofList bodyLiftedParams) |> Set.union (Set.ofList bodyCaptured) |> Set.union (collectAllDeclaredNames body) }

        // Generate capture loading for body function
        let bodyCaptureLoads =
            bodyCaptured |> List.mapi (fun i capturedVar ->
                let (loadExpr, loadStmts) = emitClosureGetCapture funcCtx (HL.Var bodyClosureParam) i
                loadStmts @ [HL.Set(capturedVar, loadExpr)]
            ) |> List.concat

        let bodyStmts = body |> List.map (compileStmt funcCtx)

        // Body: load captures, run body, mark done at the end, return undefined
        let bodyExpr = HL.seqList (
            bodyCaptureLoads @
            bodyStmts @
            [HL.Set(fresh funcCtx "_done", HL.Builtin("gen_set_done", [HL.Var genStateTmp]))
             HL.Return [HL.Const(SpecialValues.undefinedValue())]]
        )

        ctx.Functions <- (bodyFuncName, bodyLiftedParams, None, bodyExpr) :: ctx.Functions

        // Forward-declare body closure variable (used by gen_next closure layout)
        let bodyClosureTmp = fresh ctx "bodyClos"

        // gen_next function: reads continuation from genState, calls it
        // First call (contPtr==0): invoke body function (JsToIR closure convention)
        // Subsequent calls (contPtr!=0): invoke Linearity continuation
        let nextFuncName = funcName + "_next"
        let nextClosureParam = "__closure"
        let nextInputParam = "__input"
        let nextLiftedParams = [nextClosureParam; nextInputParam]

        // gen_next captures genState (slot 0) and bodyClosureTmp (slot 1)
        let nextClosureLayout = Map.ofList [(genStateTmp, 0); (bodyClosureTmp, 1)]
        ctx.ClosureLayouts <- Map.add nextFuncName nextClosureLayout ctx.ClosureLayouts

        let nextCtx = { ctx with
                          Params = Set.ofList nextLiftedParams
                          Locals = Set.empty
                          KnownFunctions = ctx.KnownFunctions }

        // Load genState and bodyClosOff from closure captures
        let (genStateLoad, genStateLoadStmts) = emitClosureGetCapture nextCtx (HL.Var nextClosureParam) 0
        let (bodyClosLoad, bodyClosLoadStmts) = emitClosureGetCapture nextCtx (HL.Var nextClosureParam) 1
        let gsVar = fresh nextCtx "gs"
        let bodyClosVar = fresh nextCtx "bodyClos"
        let genPtrVar = fresh nextCtx "genPtr"
        let statusVar = fresh nextCtx "status"
        let contOffVar = fresh nextCtx "contOff"
        let contAbsVar = fresh nextCtx "contAbs"
        let contFuncIdxVar = fresh nextCtx "cfidx"
        let contFuncIdxScaled = fresh nextCtx "cfscale"
        let contFuncTableAddr = fresh nextCtx "cftaddr"
        let funcPtrVar = fresh nextCtx "fptr"
        let resultVar = fresh nextCtx "result"
        let bodyAbsPtrVar = fresh nextCtx "bodyAbsPtr"
        let funcPtrVar2 = fresh nextCtx "fptr2"
        let resultVar2 = fresh nextCtx "result2"

        // {value, done} iterator result object helpers
        let iterResultLayout = Map.ofList [("value", 0); ("done", 1)]
        let iterResultShape = ctx.Shapes.GetOrCreate(iterResultLayout)

        // Helper: build {value: valExpr, done: doneExpr} and return it
        let emitIterResult (nCtx: CompileCtx) valExpr doneExpr =
            let irObj = fresh nCtx "iterRes"
            let (irAlloc, irAllocPre) = emitObjAlloc nCtx 2 iterResultShape.Id
            let (_, irSetVal) = emitObjSet nCtx (HL.Var irObj) (HL.Const 0L) valExpr
            let (_, irSetDone) = emitObjSet nCtx (HL.Var irObj) (HL.Const 1L) doneExpr
            (irObj, irAllocPre @ [HL.Set(irObj, irAlloc)] @ irSetVal @ irSetDone)

        // Re-read status after call, convert to tagged bool
        // status at offset 8 (W32): Smi(0)=1=active, Smi(1)=9=done
        let emitDoneCheck (nCtx: CompileCtx) genPtrE =
            let rereadStatus = fresh nCtx "rereadStatus"
            let doneBool = fresh nCtx "doneBool"
            ([HL.Set(rereadStatus, HL.Load(W32, HL.Op(IAdd W64, [genPtrE; HL.Const 8L])))
              HL.Set(doneBool, HL.If(HL.Op(ICmp(W64, Eq), [HL.Var rereadStatus; HL.Const 1L]),
                                     HL.Const(SpecialValues.falseValue()),
                                     HL.Const(SpecialValues.trueValue())))],
             HL.Var doneBool)

        let nextBody = HL.seqList (
            genStateLoadStmts @
            bodyClosLoadStmts @
            [HL.Set(gsVar, genStateLoad)
             HL.Set(bodyClosVar, bodyClosLoad)
             // genPtr = genState + HeapBase (genState is heap-relative offset)
             HL.Set(genPtrVar, HL.Op(IAdd W64, [HL.Var gsVar; HL.HeapBase]))
             // status = Load(W32, genPtr + 8) -- Smi(0)=1=active, Smi(1)=9=done
             HL.Set(statusVar, HL.Load(W32, HL.Op(IAdd W64, [HL.Var genPtrVar; HL.Const 8L])))
             // if status != Smi(0), generator is not active → return {value: undefined, done: true}
             HL.If(HL.Op(ICmp(W64, Eq), [HL.Var statusVar; HL.Const 1L]),
                   // active
                   HL.seqList [
                       // contOff = Load(W32, genPtr + 12) -- heap-relative continuation offset
                       HL.Set(contOffVar, HL.Load(W32, HL.Op(IAdd W64, [HL.Var genPtrVar; HL.Const 12L])))
                       HL.If(HL.Var contOffVar,
                             // contOff != 0: has Linearity continuation (subsequent calls)
                             HL.seqList [
                                 // Tentatively mark done
                                 HL.Set(fresh nextCtx "_", HL.Store(W32, HL.Op(IAdd W64, [HL.Var genPtrVar; HL.Const 8L]), HL.Const 9L))
                                 HL.Set(fresh nextCtx "_", HL.Store(W32, HL.Op(IAdd W64, [HL.Var genPtrVar; HL.Const 12L]), HL.Const 0L))
                                 // contAbs = contOff + HeapBase (convert to absolute for reading funcIdx)
                                 HL.Set(contAbsVar, HL.Op(IAdd W64, [HL.Var contOffVar; HL.HeapBase]))
                                 // Load funcIdx Smi from closure+4, lookup funcTable
                                 HL.Set(contFuncIdxVar, HL.Load(W32, HL.Op(IAdd W64, [HL.Var contAbsVar; HL.Const 4L])))
                                 // (smi >> 3) * 8 = smi & ~7
                                 HL.Set(contFuncIdxScaled, HL.Op(IAnd W64, [HL.Var contFuncIdxVar; HL.Const ~~~7L]))
                                 HL.Set(contFuncTableAddr, HL.Op(IAdd W64, [HL.Const(int64 (Js.Runtime.FuncTable.baseAddress())); HL.Var contFuncIdxScaled]))
                                 HL.Set(funcPtrVar, HL.Load(W64, HL.Var contFuncTableAddr))
                                 // result = CallIndirect(funcPtr, [contOff, inputVal]) -- pass heap-relative as env
                                 HL.Set(resultVar, HL.Call(HL.Var funcPtrVar, jsUndefined :: [HL.Var contOffVar; HL.Var nextInputParam]))
                                 // Re-read status, wrap in {value, done}
                                 (let (doneStmts, doneBoolE) = emitDoneCheck nextCtx (HL.Var genPtrVar)
                                  let (irObj, irStmts) = emitIterResult nextCtx (HL.Var resultVar) doneBoolE
                                  HL.seqList (doneStmts @ irStmts @ [HL.Return [HL.Var irObj]]))
                             ],
                             // contOff == 0: initial call, invoke body function (JsToIR convention)
                             (let (bodyFuncPtr, bodyFuncPtrStmts) = emitClosureGetFunc nextCtx (HL.Var bodyClosVar)
                              HL.seqList (
                                 bodyFuncPtrStmts @
                                 [// result = CallIndirect(funcPtr, [bodyClosOff, undefined]) -- first next() ignores input
                                  HL.Set(resultVar2, HL.Call(bodyFuncPtr, jsUndefined :: [HL.Var bodyClosVar; HL.Const(SpecialValues.undefinedValue())]))
                                  // Re-read status, wrap in {value, done}
                                  (let (doneStmts, doneBoolE) = emitDoneCheck nextCtx (HL.Var genPtrVar)
                                   let (irObj, irStmts) = emitIterResult nextCtx (HL.Var resultVar2) doneBoolE
                                   HL.seqList (doneStmts @ irStmts @ [HL.Return [HL.Var irObj]]))
                                 ]))
                             )
                   ],
                   // not active (done) → return {value: undefined, done: true}
                   (let (irObj, irStmts) = emitIterResult nextCtx (HL.Const(SpecialValues.undefinedValue())) (HL.Const(SpecialValues.trueValue()))
                    HL.seqList (irStmts @ [HL.Return [HL.Var irObj]]))
                   )
            ]
        )

        ctx.Functions <- (nextFuncName, nextLiftedParams, None, nextBody) :: ctx.Functions

        // gen_return function: marks generator done, returns {value: val, done: true}
        let returnFuncName = funcName + "_return"
        let returnClosureParam = "__closure"
        let returnValParam = "__val"
        let returnLiftedParams = [returnClosureParam; returnValParam]

        let returnClosureLayout = Map.ofList [(genStateTmp, 0)]
        ctx.ClosureLayouts <- Map.add returnFuncName returnClosureLayout ctx.ClosureLayouts

        let returnCtx = { ctx with
                            Params = Set.ofList returnLiftedParams
                            Locals = Set.empty
                            KnownFunctions = ctx.KnownFunctions }

        let (retGenStateLoad, retGenStateLoadStmts) = emitClosureGetCapture returnCtx (HL.Var returnClosureParam) 0
        let retGsVar = fresh returnCtx "gs"
        let retDoneObj = fresh returnCtx "retIterRes"
        let (retDoneAlloc, retDoneAllocPre) = emitObjAlloc returnCtx 2 iterResultShape.Id
        let (_, retSetVal) = emitObjSet returnCtx (HL.Var retDoneObj) (HL.Const 0L) (HL.Var returnValParam)
        let (_, retSetDone) = emitObjSet returnCtx (HL.Var retDoneObj) (HL.Const 1L) (HL.Const(SpecialValues.trueValue()))

        let returnBody = HL.seqList (
            retGenStateLoadStmts @
            [HL.Set(retGsVar, retGenStateLoad)
             HL.Set(fresh returnCtx "_", HL.Builtin("gen_set_done", [HL.Var retGsVar]))] @
            retDoneAllocPre @ [HL.Set(retDoneObj, retDoneAlloc)] @
            retSetVal @ retSetDone @
            [HL.Return [HL.Var retDoneObj]]
        )

        ctx.Functions <- (returnFuncName, returnLiftedParams, None, returnBody) :: ctx.Functions

        // gen_throw function: stores error in throwPending, resumes continuation
        // Similar to gen_next but writes error to genState.throwPending (offset 16)
        let throwFuncName = funcName + "_throw"
        let throwClosureParam = "__closure"
        let throwErrorParam = "__error"
        let throwLiftedParams = [throwClosureParam; throwErrorParam]

        let throwClosureLayout = Map.ofList [(genStateTmp, 0)]
        ctx.ClosureLayouts <- Map.add throwFuncName throwClosureLayout ctx.ClosureLayouts

        let throwCtx = { ctx with
                           Params = Set.ofList throwLiftedParams
                           Locals = Set.empty
                           KnownFunctions = ctx.KnownFunctions }

        let (throwGenStateLoad, throwGenStateLoadStmts) = emitClosureGetCapture throwCtx (HL.Var throwClosureParam) 0
        let throwGsVar = fresh throwCtx "gs"
        let throwGenPtrVar = fresh throwCtx "genPtr"
        let throwStatusVar = fresh throwCtx "status"
        let throwContOffVar = fresh throwCtx "contOff"
        let throwContAbsVar = fresh throwCtx "contAbs"
        let throwContFuncIdxVar = fresh throwCtx "cfidx"
        let throwContFuncIdxScaled = fresh throwCtx "cfscale"
        let throwContFuncTableAddr = fresh throwCtx "cftaddr"
        let throwFuncPtrVar = fresh throwCtx "fptr"
        let throwResultVar = fresh throwCtx "result"

        let throwBody = HL.seqList (
            throwGenStateLoadStmts @
            [HL.Set(throwGsVar, throwGenStateLoad)
             HL.Set(throwGenPtrVar, HL.Op(IAdd W64, [HL.Var throwGsVar; HL.HeapBase]))
             HL.Set(throwStatusVar, HL.Load(W32, HL.Op(IAdd W64, [HL.Var throwGenPtrVar; HL.Const 8L])))
             HL.If(HL.Op(ICmp(W64, Eq), [HL.Var throwStatusVar; HL.Const 1L]),
                   // active
                   HL.seqList [
                       HL.Set(throwContOffVar, HL.Load(W32, HL.Op(IAdd W64, [HL.Var throwGenPtrVar; HL.Const 12L])))
                       HL.If(HL.Var throwContOffVar,
                             // Has continuation: store error in throwPending, resume
                             HL.seqList [
                                 // Store error in throwPending (offset 16)
                                 HL.Store(W32, HL.Op(IAdd W64, [HL.Var throwGenPtrVar; HL.Const 16L]),
                                          HL.Op(IAnd W64, [HL.Var throwErrorParam; HL.Const 0xFFFFFFFFL]))
                                 // Tentatively mark done
                                 HL.Set(fresh throwCtx "_", HL.Store(W32, HL.Op(IAdd W64, [HL.Var throwGenPtrVar; HL.Const 8L]), HL.Const 9L))
                                 HL.Set(fresh throwCtx "_", HL.Store(W32, HL.Op(IAdd W64, [HL.Var throwGenPtrVar; HL.Const 12L]), HL.Const 0L))
                                 // Call continuation
                                 HL.Set(throwContAbsVar, HL.Op(IAdd W64, [HL.Var throwContOffVar; HL.HeapBase]))
                                 HL.Set(throwContFuncIdxVar, HL.Load(W32, HL.Op(IAdd W64, [HL.Var throwContAbsVar; HL.Const 4L])))
                                 HL.Set(throwContFuncIdxScaled, HL.Op(IAnd W64, [HL.Var throwContFuncIdxVar; HL.Const ~~~7L]))
                                 HL.Set(throwContFuncTableAddr, HL.Op(IAdd W64, [HL.Const(int64 (Js.Runtime.FuncTable.baseAddress())); HL.Var throwContFuncIdxScaled]))
                                 HL.Set(throwFuncPtrVar, HL.Load(W64, HL.Var throwContFuncTableAddr))
                                 HL.Set(throwResultVar, HL.Call(HL.Var throwFuncPtrVar, jsUndefined :: [HL.Var throwContOffVar; HL.Const(SpecialValues.undefinedValue())]))
                                 // Re-read status, wrap in {value, done}
                                 (let (doneStmts, doneBoolE) = emitDoneCheck throwCtx (HL.Var throwGenPtrVar)
                                  let (irObj, irStmts) = emitIterResult throwCtx (HL.Var throwResultVar) doneBoolE
                                  HL.seqList (doneStmts @ irStmts @ [HL.Return [HL.Var irObj]]))
                             ],
                             // No continuation (not started): mark done, return {value: undefined, done: true}
                             HL.seqList [
                                 HL.Set(fresh throwCtx "_", HL.Store(W32, HL.Op(IAdd W64, [HL.Var throwGenPtrVar; HL.Const 8L]), HL.Const 9L))
                                 (let (irObj, irStmts) = emitIterResult throwCtx (HL.Const(SpecialValues.undefinedValue())) (HL.Const(SpecialValues.trueValue()))
                                  HL.seqList (irStmts @ [HL.Return [HL.Var irObj]]))
                             ])
                   ],
                   // Done: return {value: undefined, done: true}
                   (let (irObj, irStmts) = emitIterResult throwCtx (HL.Const(SpecialValues.undefinedValue())) (HL.Const(SpecialValues.trueValue()))
                    HL.seqList (irStmts @ [HL.Return [HL.Var irObj]]))
                   )
            ]
        )

        ctx.Functions <- (throwFuncName, throwLiftedParams, None, throwBody) :: ctx.Functions

        // Outer function body: create genState, body closure, next/return/throw closures, return {next, return, throw}
        let outerCaptureLoads =
            captured |> List.mapi (fun i capturedVar ->
                let (loadExpr, loadStmts) = emitClosureGetCapture ctx (HL.Var closureParam) i
                loadStmts @ [HL.Set(capturedVar, loadExpr)]
            ) |> List.concat

        // Create genState
        let genStateCreate = HL.Builtin("gen_create", [HL.Const 0L])

        // Create body closure (captures genState + params + outer captures)
        let (bodyClosureAlloc, bodyAllocStmts) = emitClosureAlloc ctx (List.length bodyCaptured)
        let bodyFuncPtrStmts = emitClosureSetFunc ctx (HL.Var bodyClosureTmp) bodyFuncName
        let bodyCaptureStmts =
            bodyCaptured |> List.mapi (fun i capturedVar ->
                emitClosureSetCapture ctx (HL.Var bodyClosureTmp) i (HL.Var capturedVar)
            ) |> List.concat

        // Create next closure (captures genState at slot 0, bodyClosureTmp at slot 1)
        let nextClosureTmp = fresh ctx "nextClos"
        let (nextClosureAlloc, nextAllocStmts) = emitClosureAlloc ctx 2
        let nextFuncPtrStmts = emitClosureSetFunc ctx (HL.Var nextClosureTmp) nextFuncName
        let nextCaptureStmts =
            emitClosureSetCapture ctx (HL.Var nextClosureTmp) 0 (HL.Var genStateTmp) @
            emitClosureSetCapture ctx (HL.Var nextClosureTmp) 1 (HL.Var bodyClosureTmp)

        // Create return closure (captures genState at slot 0)
        let returnClosureTmp = fresh ctx "retClos"
        let (returnClosureAlloc, returnAllocStmts) = emitClosureAlloc ctx 1
        let returnFuncPtrStmts = emitClosureSetFunc ctx (HL.Var returnClosureTmp) returnFuncName
        let returnCaptureStmts =
            emitClosureSetCapture ctx (HL.Var returnClosureTmp) 0 (HL.Var genStateTmp)

        // Create throw closure (captures genState at slot 0)
        let throwClosureTmp = fresh ctx "throwClos"
        let (throwClosureAlloc, throwAllocStmts) = emitClosureAlloc ctx 1
        let throwFuncPtrStmts = emitClosureSetFunc ctx (HL.Var throwClosureTmp) throwFuncName
        let throwCaptureStmts =
            emitClosureSetCapture ctx (HL.Var throwClosureTmp) 0 (HL.Var genStateTmp)

        // Create generator object {next: nextClosure, return: returnClosure, throw: throwClosure}
        let objTmp = fresh ctx "genObj"

        let genObjLayout = Map.ofList [("next", 0); ("return", 1); ("throw", 2)]
        let genObjShape = ctx.Shapes.GetOrCreate(genObjLayout)
        let (genObjAlloc, genObjAllocPre) = emitObjAlloc ctx 3 genObjShape.Id
        let (_, genObjSetNext) = emitObjSet ctx (HL.Var objTmp) (HL.Const 0L) (HL.Var nextClosureTmp)
        let (_, genObjSetReturn) = emitObjSet ctx (HL.Var objTmp) (HL.Const 1L) (HL.Var returnClosureTmp)
        let (_, genObjSetThrow) = emitObjSet ctx (HL.Var objTmp) (HL.Const 2L) (HL.Var throwClosureTmp)

        let outerBody = HL.seqList (
            outerCaptureLoads @
            [HL.Set(genStateTmp, genStateCreate)] @
            bodyAllocStmts @ [HL.Set(bodyClosureTmp, bodyClosureAlloc)] @
            bodyFuncPtrStmts @ bodyCaptureStmts @
            nextAllocStmts @ [HL.Set(nextClosureTmp, nextClosureAlloc)] @
            nextFuncPtrStmts @ nextCaptureStmts @
            returnAllocStmts @ [HL.Set(returnClosureTmp, returnClosureAlloc)] @
            returnFuncPtrStmts @ returnCaptureStmts @
            throwAllocStmts @ [HL.Set(throwClosureTmp, throwClosureAlloc)] @
            throwFuncPtrStmts @ throwCaptureStmts @
            genObjAllocPre @ [HL.Set(objTmp, genObjAlloc)] @
            genObjSetNext @ genObjSetReturn @ genObjSetThrow @
            [HL.Return [HL.Var objTmp]]
        )

        ctx.Functions <- (funcName, liftedParams, None, outerBody) :: ctx.Functions

        // At call site: allocate closure for the outer function
        let closureTmp = fresh ctx "genClos"
        let (closureAlloc, allocStmts) = emitClosureAlloc ctx (List.length captured)
        let funcPtrStmts = emitClosureSetFunc ctx (HL.Var closureTmp) funcName
        let captureStmts =
            captured |> List.mapi (fun i capturedVar ->
                emitClosureSetCapture ctx (HL.Var closureTmp) i (HL.Var capturedVar)
            ) |> List.concat

        let allStmts = allocStmts @ [HL.Set(closureTmp, closureAlloc)] @ funcPtrStmts @ captureStmts
        (HL.Var closureTmp, allStmts)

    | ETemplateLiteral(parts, exprs) ->
        // Template literal: `hello ${expr1} world ${expr2}!`
        // parts = ["hello "; " world "; "!"], exprs = [expr1; expr2]
        // Desugar to: concat(concat(concat("hello ", toString(expr1)), " world "), toString(expr2)) + "!"
        // Build list of segments alternating: part0, expr0, part1, expr1, ..., partN
        let segments = ResizeArray<HL.Expr * HL.Expr list>()
        for i in 0 .. parts.Length - 1 do
            if parts.[i].Length > 0 then
                segments.Add(emitStringAlloc ctx parts.[i])
            if i < exprs.Length then
                let (exprVal, exprPre) = compileExpr ctx exprs.[i]
                // Check if expression is known to be a string
                let isKnownString =
                    match exprs.[i] with
                    | EString _ -> true
                    | EVar v -> Set.contains v ctx.StringVars
                    | _ -> false
                if isKnownString then
                    segments.Add((exprVal, exprPre))
                else
                    // Need runtime toString conversion
                    // Check tag: Smi -> __smi_to_string, heap string -> pass through, etc.
                    let valTmp = fresh ctx "tmplVal"
                    let resultTmp = fresh ctx "tmplToStr"
                    let tag = HL.Op(IAnd W64, [HL.Var valTmp; HL.Const 7L])
                    let isSmi = HL.Op(ICmp(W64, Eq), [tag; HL.Const Js.Value.Tagged.Tag.Smi])
                    // Smi: use __smi_to_string builtin
                    // Non-Smi: use __to_string builtin (handles bool, null, undefined, heap strings)
                    let toStrExpr =
                        HL.If(isSmi,
                            HL.Builtin("smi_to_string", [HL.Var valTmp]),
                            HL.Builtin("to_string", [HL.Var valTmp]))
                    ctx.StringVars <- Set.add resultTmp ctx.StringVars
                    segments.Add((HL.Var resultTmp, exprPre @ [
                        HL.Set(valTmp, exprVal)
                        HL.Set(resultTmp, toStrExpr)
                    ]))
        if segments.Count = 0 then
            // Empty template ``
            emitStringAlloc ctx ""
        elif segments.Count = 1 then
            segments.[0]
        else
            // Chain concat calls
            let mutable (accExpr, accPre) = segments.[0]
            let accTmp = fresh ctx "tmpl"
            accPre <- accPre @ [HL.Set(accTmp, accExpr)]
            accExpr <- HL.Var accTmp
            ctx.StringVars <- Set.add accTmp ctx.StringVars
            for i in 1 .. segments.Count - 1 do
                let (segExpr, segPre) = segments.[i]
                let segTmp = fresh ctx "tmplSeg"
                let resultTmp = fresh ctx "tmplR"
                let concatExpr = HL.Builtin("str_concat", [accExpr; HL.Var segTmp])
                accPre <- accPre @ segPre @ [
                    HL.Set(segTmp, segExpr)
                    HL.Set(resultTmp, concatExpr)
                ]
                accExpr <- HL.Var resultTmp
                ctx.StringVars <- Set.add resultTmp ctx.StringVars
            (accExpr, accPre)

    | ERegex(pattern, flags) ->
        // Compile regex literal: allocate pattern+flags strings, call __regex_compile
        // Cache the result in a fresh variable so it's compiled only once per literal site
        let cacheTmp = fresh ctx "__regex_cache"
        let (patExpr, patPre) = emitStringAlloc ctx pattern
        let patTmp = fresh ctx "re_pat"
        let (flagsExpr, flagsPre) = emitStringAlloc ctx flags
        let flagsTmp = fresh ctx "re_flags"
        let compiledTmp = fresh ctx "re_compiled"
        let compileCall = HL.Builtin("regex_compile", [HL.Var patTmp; HL.Var flagsTmp])
        let allPre = patPre @ [HL.Set(patTmp, patExpr)] @ flagsPre @ [HL.Set(flagsTmp, flagsExpr); HL.Set(compiledTmp, compileCall)]
        ctx.RegExpVars <- Set.add compiledTmp ctx.RegExpVars
        (HL.Var compiledTmp, allPre)

    | ESpread _ ->
        failwith "Spread operator (...) is only valid inside array literals or function calls"

    | EComma exprs ->
        // Comma operator: evaluate all expressions, return the last one
        let mutable allPre = []
        let mutable lastExpr = HL.Const 3L // undefined
        for i in 0 .. exprs.Length - 1 do
            let (e, pre) = compileExpr ctx exprs.[i]
            allPre <- allPre @ pre
            if i < exprs.Length - 1 then
                // Non-last expression: evaluate for side effects
                let tmp = fresh ctx "_comma"
                allPre <- allPre @ [HL.Set(tmp, e)]
            else
                lastExpr <- e
        (lastExpr, allPre)

/// Compile typeof to a numeric type code (Smi). Used by typeof comparisons.
and compileTypeofToCode (ctx: CompileCtx) (operand: Expr) : HL.Expr * HL.Expr list =
    let (e, pre) = compileExpr ctx operand
    let typeofResult = fresh ctx "typeofval"
    let valueTag = HL.Op(IAnd W64, [e; HL.Const Js.Value.Tagged.Tag.Mask])
    let stmts = [
        HL.Set(typeofResult, HL.Const 1L)
        HL.If(HL.Op(ICmp(W64, Eq), [valueTag; HL.Const Js.Value.Tagged.Tag.Smi]),
            HL.Set(typeofResult, HL.Const 17L),
            HL.Lit(HL.LInt 0L))
        HL.If(HL.Op(ICmp(W64, Eq), [valueTag; HL.Const Js.Value.Tagged.Tag.Null]),
            HL.Set(typeofResult, HL.Const 33L),
            HL.Lit(HL.LInt 0L))
        HL.If(HL.Op(ICmp(W64, Eq), [valueTag; HL.Const Js.Value.Tagged.Tag.Undefined]),
            HL.Set(typeofResult, HL.Const 1L),
            HL.Lit(HL.LInt 0L))
        HL.If(HL.Op(ICmp(W64, Eq), [HL.Op(IAnd W64, [valueTag; HL.Const 0b110L]); HL.Const 0b100L]),
            HL.Set(typeofResult, HL.Const 9L),
            HL.Lit(HL.LInt 0L))
        HL.If(HL.Op(ICmp(W64, Eq), [valueTag; HL.Const Js.Value.Tagged.Tag.Symbol]),
            HL.Set(typeofResult, HL.Const 49L),
            HL.Lit(HL.LInt 0L))
        HL.If(HL.Op(IAnd W64, [
                HL.Op(ICmp(W64, Eq), [valueTag; HL.Const Js.Value.Tagged.Tag.Heap]);
                HL.Op(ICmp(W64, Ne), [e; HL.Const 0L])]),
            HL.seqList [
                let heapTag = HL.Load(W8, HL.Op(IAdd W64, [e; HL.HeapBase]))
                HL.If(HL.Op(ICmp(W64, Eq), [heapTag; HL.Const 0L]),
                    HL.Set(typeofResult, HL.Const 17L),
                    HL.Lit(HL.LInt 0L))
                HL.If(HL.Op(ICmp(W64, Eq), [heapTag; HL.Const 1L]),
                    HL.Set(typeofResult, HL.Const 25L),
                    HL.Lit(HL.LInt 0L))
                HL.If(HL.Op(ICmp(W64, Eq), [heapTag; HL.Const 2L]),
                    HL.Set(typeofResult, HL.Const 33L),
                    HL.Lit(HL.LInt 0L))
                HL.If(HL.Op(ICmp(W64, Eq), [heapTag; HL.Const 3L]),
                    HL.Set(typeofResult, HL.Const 41L),
                    HL.Lit(HL.LInt 0L))
                HL.If(HL.Op(ICmp(W64, Eq), [heapTag; HL.Const 4L]),
                    HL.Set(typeofResult, HL.Const 33L),
                    HL.Lit(HL.LInt 0L))
                HL.If(HL.Op(ICmp(W64, Eq), [heapTag; HL.Const 5L]),
                    HL.Set(typeofResult, HL.Const 49L),
                    HL.Lit(HL.LInt 0L))
                // Forwarding pointer (tag=7): relocated array → treat as "object"
                HL.If(HL.Op(ICmp(W64, Eq), [heapTag; HL.Const 7L]),
                    HL.Set(typeofResult, HL.Const 33L),
                    HL.Lit(HL.LInt 0L))
            ],
            HL.Lit(HL.LInt 0L))
    ]
    (HL.Var typeofResult, pre @ stmts)

/// Compile JS statement to HL.Expr
/// Also collects function definitions into ctx.Functions
and compileStmt (ctx: CompileCtx) (stmt: Stmt) : HL.Expr =
    match stmt with
    | SVar(name, init) | SLet(name, init) ->
        // var and let both compile to local variable assignment
        // Block scoping for let is handled at a higher level
        ctx.DeclaredVars <- Set.add name ctx.DeclaredVars
        // If this variable is boxed at outer scope (captured by hoisted function),
        // store the init value through the box so closures see the update
        match init, Map.tryFind name ctx.BoxedVars with
        | Some expr, Some boxVar ->
            // Track RegExp type for boxed vars (regex vars are typically not reassigned)
            // Don't track String/Array since boxed vars are mutable and may change type
            match expr with
            | ERegex _ -> ctx.RegExpVars <- Set.add name ctx.RegExpVars
            | ENew(EVar "RegExp", _) | ECall(EVar "RegExp", _) -> ctx.RegExpVars <- Set.add name ctx.RegExpVars
            | _ -> ()
            let (e, pre) = compileExpr ctx expr
            let boxAddr = HL.Op(IAdd W64, [HL.Var boxVar; HL.HeapBase])
            HL.seqList(pre @ [HL.Set(fresh ctx "_", HL.Store(W64, boxAddr, e))])
        | _, _ ->
        match init with
        | Some (EObject props) ->
            // Object literal: track the layout for property access
            let hasComputed = props |> List.exists (fun (k, _) -> match k with PropExpr _ -> true | _ -> false)
            let hasSpread = props |> List.exists (fun (k, _) -> match k with PropSpread -> true | _ -> false)
            if not hasComputed && not hasSpread then
                let layout =
                    props
                    |> List.mapi (fun i (k, _) -> (match k with PropName n -> n | PropExpr _ | PropSpread -> ""), i)
                    |> Map.ofList
                // For empty objects, preserve pre-scanned index slot reservations
                let finalLayout =
                    if props.IsEmpty then
                        defaultArg (Map.tryFind name ctx.ObjectLayouts) layout
                    else layout
                ctx.ObjectLayouts <- Map.add name finalLayout ctx.ObjectLayouts

            let (e, pre) = compileExpr ctx (EObject props)
            HL.seqList(pre @ [HL.Set(name, e)])

        | Some (EArray elems) ->
            // Array literal: track as JsArray-format variable
            ctx.ArrayVars <- Set.add name ctx.ArrayVars
            let (e, pre) = compileExpr ctx (EArray elems)
            HL.seqList(pre @ [HL.Set(name, e)])
        | Some (ECall(EVar "Array", _) as expr) ->
            // Array(...) constructor call returns an array value.
            ctx.ArrayVars <- Set.add name ctx.ArrayVars
            let (e, pre) = compileExpr ctx expr
            HL.seqList(pre @ [HL.Set(name, e)])

        | Some (ENew(EVar "Map", _) as expr) ->
            // Map constructor: track as MapVar
            ctx.MapVars <- Set.add name ctx.MapVars
            let (e, pre) = compileExpr ctx expr
            HL.seqList(pre @ [HL.Set(name, e)])

        | Some (ENew(EVar "Set", _) as expr) ->
            // Set constructor: track as SetVar
            ctx.SetVars <- Set.add name ctx.SetVars
            let (e, pre) = compileExpr ctx expr
            HL.seqList(pre @ [HL.Set(name, e)])

        | Some (ENew(EVar "WeakMap", _) as expr) ->
            ctx.WeakMapVars <- Set.add name ctx.WeakMapVars
            let (e, pre) = compileExpr ctx expr
            HL.seqList(pre @ [HL.Set(name, e)])

        | Some (ENew(EVar "WeakSet", _) as expr) ->
            ctx.WeakSetVars <- Set.add name ctx.WeakSetVars
            let (e, pre) = compileExpr ctx expr
            HL.seqList(pre @ [HL.Set(name, e)])

        | Some (ENew(EVar "RegExp", _) as expr)
        | Some (ECall(EVar "RegExp", _) as expr) ->
            ctx.RegExpVars <- Set.add name ctx.RegExpVars
            let (e, pre) = compileExpr ctx expr
            HL.seqList(pre @ [HL.Set(name, e)])

        | Some (ENew(EVar ctorName, _) as expr) ->
            // Constructor call: track the object layout from constructor
            match Map.tryFind ctorName ctx.ConstructorLayouts with
            | Some layout ->
                ctx.ObjectLayouts <- Map.add name layout ctx.ObjectLayouts
            | None -> ()
            // Track constructor instance for prototype method dispatch
            ctx.ConstructorInstances <- Map.add name ctorName ctx.ConstructorInstances
            let (e, pre) = compileExpr ctx expr
            HL.seqList(pre @ [HL.Set(name, e)])

        | Some (ECall(EProperty(EVar arrName, methodName), _) as expr)
            when Set.contains arrName ctx.ArrayVars &&
                 (match methodName with
                  | "slice" | "map" | "filter" | "concat" | "splice" | "flat" | "flatMap"
                  | "entries" | "keys" | "values" -> true
                  | _ -> false) ->
            // Array method returning a new array: track result as array variable
            ctx.ArrayVars <- Set.add name ctx.ArrayVars
            let (e, pre) = compileExpr ctx expr
            HL.seqList(pre @ [HL.Set(name, e)])

        | Some (ECall(EProperty(EVar "Object", "keys"), _) as expr) ->
            // Object.keys returns an array of strings
            ctx.ArrayVars <- Set.add name ctx.ArrayVars
            ctx.StringArrayVars <- Set.add name ctx.StringArrayVars
            let (e, pre) = compileExpr ctx expr
            HL.seqList(pre @ [HL.Set(name, e)])

        | Some (EIndex(EVar arr, _) as expr) when Set.contains arr ctx.StringArrayVars ->
            // Indexing into a string array produces a string
            ctx.StringVars <- Set.add name ctx.StringVars
            let (e, pre) = compileExpr ctx expr
            HL.seqList(pre @ [HL.Set(name, e)])

        | Some (ECall(EProperty(_, "split"), _) as expr) ->
            // String.split returns an array
            ctx.ArrayVars <- Set.add name ctx.ArrayVars
            let (e, pre) = compileExpr ctx expr
            HL.seqList(pre @ [HL.Set(name, e)])

        | Some (ECall(EProperty(EVar "Array", "from"), _) as expr) ->
            // Array.from returns an array
            ctx.ArrayVars <- Set.add name ctx.ArrayVars
            let (e, pre) = compileExpr ctx expr
            HL.seqList(pre @ [HL.Set(name, e)])

        | Some (ECall(EProperty(EVar "Array", "of"), _) as expr) ->
            // Array.of returns an array
            ctx.ArrayVars <- Set.add name ctx.ArrayVars
            let (e, pre) = compileExpr ctx expr
            HL.seqList(pre @ [HL.Set(name, e)])

        | Some (EVar v) when Set.contains v ctx.ArrayVars ->
            // Propagate array variable tracking through variable assignment
            ctx.ArrayVars <- Set.add name ctx.ArrayVars
            let (e, pre) = compileExpr ctx (EVar v)
            HL.seqList(pre @ [HL.Set(name, e)])

        | Some (EString _ as expr) ->
            // String literal: track as string variable
            ctx.StringVars <- Set.add name ctx.StringVars
            let (e, pre) = compileExpr ctx expr
            HL.seqList(pre @ [HL.Set(name, e)])

        | Some (ECall(EProperty(strExpr, methodName), _) as expr)
            when (match strExpr with EString _ -> true | EVar v -> Set.contains v ctx.StringVars | _ -> false) &&
                 (match methodName with
                  | "charAt" | "substring" | "substr" | "slice" | "replace"
                  | "toUpperCase" | "toLowerCase" | "trim" | "trimStart" | "trimEnd"
                  | "repeat" | "padStart" | "padEnd" -> true
                  | _ -> false) ->
            // String method returning a string: track result as string variable
            ctx.StringVars <- Set.add name ctx.StringVars
            let (e, pre) = compileExpr ctx expr
            HL.seqList(pre @ [HL.Set(name, e)])

        | Some (EBinary(BinOp.Add, l, r) as expr)
            when (match l with EString _ -> true | EVar v -> Set.contains v ctx.StringVars | _ -> false) ||
                 (match r with EString _ -> true | EVar v -> Set.contains v ctx.StringVars | _ -> false) ->
            ctx.StringVars <- Set.add name ctx.StringVars
            let (e, pre) = compileExpr ctx expr
            HL.seqList(pre @ [HL.Set(name, e)])

        | Some (EVar v) when Set.contains v ctx.StringVars ->
            ctx.StringVars <- Set.add name ctx.StringVars
            let (e, pre) = compileExpr ctx (EVar v)
            HL.seqList(pre @ [HL.Set(name, e)])

        | Some (ERegex _ as expr) ->
            ctx.RegExpVars <- Set.add name ctx.RegExpVars
            let (e, pre) = compileExpr ctx expr
            HL.seqList(pre @ [HL.Set(name, e)])

        | Some (EVar v) when Set.contains v ctx.RegExpVars ->
            ctx.RegExpVars <- Set.add name ctx.RegExpVars
            let (e, pre) = compileExpr ctx (EVar v)
            HL.seqList(pre @ [HL.Set(name, e)])

        // str.match(regex) returns array
        | Some (ECall(EProperty(strExpr, "match"), [reArg]) as expr)
            when (match strExpr with EString _ -> true | EVar v -> Set.contains v ctx.StringVars | _ -> false) &&
                 (match reArg with ERegex _ -> true | EVar v -> Set.contains v ctx.RegExpVars | _ -> false) ->
            ctx.ArrayVars <- Set.add name ctx.ArrayVars
            let (e, pre) = compileExpr ctx expr
            HL.seqList(pre @ [HL.Set(name, e)])

        // regex.exec(str) returns array
        | Some (ECall(EProperty(reExpr, "exec"), _) as expr)
            when (match reExpr with ERegex _ -> true | EVar v -> Set.contains v ctx.RegExpVars | _ -> false) ->
            ctx.ArrayVars <- Set.add name ctx.ArrayVars
            let (e, pre) = compileExpr ctx expr
            HL.seqList(pre @ [HL.Set(name, e)])

        // str.replace(regex, repl) returns string
        | Some (ECall(EProperty(strExpr, "replace"), [reArg; _]) as expr)
            when (match strExpr with EString _ -> true | EVar v -> Set.contains v ctx.StringVars | _ -> false) &&
                 (match reArg with ERegex _ -> true | EVar v -> Set.contains v ctx.RegExpVars | _ -> false) ->
            ctx.StringVars <- Set.add name ctx.StringVars
            let (e, pre) = compileExpr ctx expr
            HL.seqList(pre @ [HL.Set(name, e)])

        | Some (EFunction(_, parameters, _) | EAsyncFunction(_, parameters, _) | EGeneratorFunction(_, parameters, _) as expr) ->
            // Function expression: track that this variable holds a closure
            ctx.ClosureVars <- Set.add name ctx.ClosureVars
            ctx.FunctionParamCounts <- Map.add name (List.length parameters) ctx.FunctionParamCounts
            let (e, pre) = compileExpr ctx expr
            HL.seqList(pre @ [HL.Set(name, e)])
        | Some expr ->
            let (e, pre) = compileExpr ctx expr
            HL.seqList(pre @ [HL.Set(name, e)])
        | None ->
            HL.Set(name, HL.Const(SpecialValues.undefinedValue()))

    | SConst(name, init) ->
        // const must have initializer (enforced by parser)
        // Track as const for reassignment check
        ctx.ConstVars <- Set.add name ctx.ConstVars
        ctx.DeclaredVars <- Set.add name ctx.DeclaredVars
        match init with
        | EObject props ->
            let hasComputed = props |> List.exists (fun (k, _) -> match k with PropExpr _ -> true | _ -> false)
            let hasSpread = props |> List.exists (fun (k, _) -> match k with PropSpread -> true | _ -> false)
            if not hasComputed && not hasSpread then
                let layout =
                    props
                    |> List.mapi (fun i (k, _) -> (match k with PropName n -> n | PropExpr _ | PropSpread -> ""), i)
                    |> Map.ofList
                ctx.ObjectLayouts <- Map.add name layout ctx.ObjectLayouts

            let (e, pre) = compileExpr ctx (EObject props)
            HL.seqList(pre @ [HL.Set(name, e)])

        | EArray elems ->
            // Track as JsArray-format variable
            ctx.ArrayVars <- Set.add name ctx.ArrayVars
            let (e, pre) = compileExpr ctx (EArray elems)
            HL.seqList(pre @ [HL.Set(name, e)])
        | ECall(EVar "Array", _) as expr ->
            // Array(...) constructor call returns an array value.
            ctx.ArrayVars <- Set.add name ctx.ArrayVars
            let (e, pre) = compileExpr ctx expr
            HL.seqList(pre @ [HL.Set(name, e)])

        | ENew(EVar "Map", _) as expr ->
            // Map constructor: track as MapVar
            ctx.MapVars <- Set.add name ctx.MapVars
            let (e, pre) = compileExpr ctx expr
            HL.seqList(pre @ [HL.Set(name, e)])

        | ENew(EVar "Set", _) as expr ->
            // Set constructor: track as SetVar
            ctx.SetVars <- Set.add name ctx.SetVars
            let (e, pre) = compileExpr ctx expr
            HL.seqList(pre @ [HL.Set(name, e)])

        | ENew(EVar "WeakMap", _) as expr ->
            ctx.WeakMapVars <- Set.add name ctx.WeakMapVars
            let (e, pre) = compileExpr ctx expr
            HL.seqList(pre @ [HL.Set(name, e)])

        | ENew(EVar "WeakSet", _) as expr ->
            ctx.WeakSetVars <- Set.add name ctx.WeakSetVars
            let (e, pre) = compileExpr ctx expr
            HL.seqList(pre @ [HL.Set(name, e)])

        | ECall(EProperty(EVar arrName, methodName), _) as expr
            when Set.contains arrName ctx.ArrayVars &&
                 (match methodName with
                  | "slice" | "map" | "filter" | "concat" | "splice" | "flat" | "flatMap"
                  | "entries" | "keys" | "values" -> true
                  | _ -> false) ->
            ctx.ArrayVars <- Set.add name ctx.ArrayVars
            let (e, pre) = compileExpr ctx expr
            HL.seqList(pre @ [HL.Set(name, e)])

        | ECall(EProperty(_, "split"), _) as expr ->
            ctx.ArrayVars <- Set.add name ctx.ArrayVars
            let (e, pre) = compileExpr ctx expr
            HL.seqList(pre @ [HL.Set(name, e)])

        | ECall(EProperty(EVar "Array", "from"), _) as expr ->
            ctx.ArrayVars <- Set.add name ctx.ArrayVars
            let (e, pre) = compileExpr ctx expr
            HL.seqList(pre @ [HL.Set(name, e)])

        | ECall(EProperty(EVar "Array", "of"), _) as expr ->
            ctx.ArrayVars <- Set.add name ctx.ArrayVars
            let (e, pre) = compileExpr ctx expr
            HL.seqList(pre @ [HL.Set(name, e)])

        | EVar v when Set.contains v ctx.ArrayVars ->
            ctx.ArrayVars <- Set.add name ctx.ArrayVars
            let (e, pre) = compileExpr ctx (EVar v)
            HL.seqList(pre @ [HL.Set(name, e)])

        | EString _ as expr ->
            ctx.StringVars <- Set.add name ctx.StringVars
            let (e, pre) = compileExpr ctx expr
            HL.seqList(pre @ [HL.Set(name, e)])

        | ECall(EProperty(strExpr, methodName), _) as expr
            when (match strExpr with EString _ -> true | EVar v -> Set.contains v ctx.StringVars | _ -> false) &&
                 (match methodName with
                  | "charAt" | "substring" | "substr" | "slice" | "replace"
                  | "toUpperCase" | "toLowerCase" | "trim" | "trimStart" | "trimEnd"
                  | "repeat" | "padStart" | "padEnd" -> true
                  | _ -> false) ->
            ctx.StringVars <- Set.add name ctx.StringVars
            let (e, pre) = compileExpr ctx expr
            HL.seqList(pre @ [HL.Set(name, e)])

        | EBinary(BinOp.Add, l, r) as expr
            when (match l with EString _ -> true | EVar v -> Set.contains v ctx.StringVars | _ -> false) ||
                 (match r with EString _ -> true | EVar v -> Set.contains v ctx.StringVars | _ -> false) ->
            ctx.StringVars <- Set.add name ctx.StringVars
            let (e, pre) = compileExpr ctx expr
            HL.seqList(pre @ [HL.Set(name, e)])

        | EVar v when Set.contains v ctx.StringVars ->
            ctx.StringVars <- Set.add name ctx.StringVars
            let (e, pre) = compileExpr ctx (EVar v)
            HL.seqList(pre @ [HL.Set(name, e)])

        | ERegex _ as expr ->
            ctx.RegExpVars <- Set.add name ctx.RegExpVars
            let (e, pre) = compileExpr ctx expr
            HL.seqList(pre @ [HL.Set(name, e)])

        | ENew(EVar "RegExp", _) as expr ->
            ctx.RegExpVars <- Set.add name ctx.RegExpVars
            let (e, pre) = compileExpr ctx expr
            HL.seqList(pre @ [HL.Set(name, e)])

        | ECall(EVar "RegExp", _) as expr ->
            ctx.RegExpVars <- Set.add name ctx.RegExpVars
            let (e, pre) = compileExpr ctx expr
            HL.seqList(pre @ [HL.Set(name, e)])

        | EVar v when Set.contains v ctx.RegExpVars ->
            ctx.RegExpVars <- Set.add name ctx.RegExpVars
            let (e, pre) = compileExpr ctx (EVar v)
            HL.seqList(pre @ [HL.Set(name, e)])

        | ECall(EProperty(strExpr, "match"), [reArg]) as expr
            when (match strExpr with EString _ -> true | EVar v -> Set.contains v ctx.StringVars | _ -> false) &&
                 (match reArg with ERegex _ -> true | EVar v -> Set.contains v ctx.RegExpVars | _ -> false) ->
            ctx.ArrayVars <- Set.add name ctx.ArrayVars
            let (e, pre) = compileExpr ctx expr
            HL.seqList(pre @ [HL.Set(name, e)])

        | ECall(EProperty(reExpr, "exec"), _) as expr
            when (match reExpr with ERegex _ -> true | EVar v -> Set.contains v ctx.RegExpVars | _ -> false) ->
            ctx.ArrayVars <- Set.add name ctx.ArrayVars
            let (e, pre) = compileExpr ctx expr
            HL.seqList(pre @ [HL.Set(name, e)])

        | EFunction _ | EAsyncFunction _ | EGeneratorFunction _ as expr ->
            // Function expression: track that this variable holds a closure
            ctx.ClosureVars <- Set.add name ctx.ClosureVars
            let (e, pre) = compileExpr ctx expr
            HL.seqList(pre @ [HL.Set(name, e)])

        | expr ->
            let (e, pre) = compileExpr ctx expr
            HL.seqList(pre @ [HL.Set(name, e)])

    | SExpr expr ->
        let (e, pre) = compileExpr ctx expr
        match e with
        | HL.Var _ | HL.Lit _ ->
            // Pure value, side effects already in pre
            HL.seqList pre
        | _ ->
            // Expression may have side effects (function call, assignment, etc.)
            HL.seqList(pre @ [HL.Let([fresh ctx "__discard"], e, HL.Lit(HL.LInt 0L))])

    | SBlock stmts ->
        HL.seqList(List.map (compileStmt ctx) stmts)

    | SIf(cond, thenBr, elseBr) ->
        let (c, cPre) = compileExpr ctx cond
        // Save ObjectLayouts before then-branch so else-branch doesn't see then's mutations
        let savedLayouts = ctx.ObjectLayouts
        let thenStmt = compileStmt ctx thenBr
        ctx.ObjectLayouts <- savedLayouts
        let elseStmt = match elseBr with Some s -> compileStmt ctx s | None -> HL.seqList []
        // Restore to pre-if state (conservative: branch-local layout changes don't persist)
        ctx.ObjectLayouts <- savedLayouts
        let cBool = ensureBoolCond cond c
        HL.seqList(cPre @ [HL.If(cBool, thenStmt, elseStmt)])

    | SWhile(cond, body) ->
        let savedLoopDepth = ctx.LoopDepth
        let savedForLoopIncr = ctx.ForLoopIncr
        ctx.LoopDepth <- ctx.LoopDepth + 1
        ctx.ForLoopIncr <- None
        let (c, cPre) = compileExpr ctx cond
        let bodyStmt = compileStmt ctx body
        ctx.ForLoopIncr <- savedForLoopIncr
        ctx.LoopDepth <- savedLoopDepth
        let cBool = ensureBoolCond cond c
        // Condition prefix runs before first check and at end of each iteration
        HL.seqList [HL.seqList cPre; HL.While(cBool, HL.seqList [bodyStmt; HL.seqList cPre])]

    | SDoWhile(body, cond) ->
        // do { body } while (cond)  →  body; while(cond) { body }
        let savedLoopDepth = ctx.LoopDepth
        let savedForLoopIncr = ctx.ForLoopIncr
        ctx.LoopDepth <- ctx.LoopDepth + 1
        ctx.ForLoopIncr <- None
        let (c, cPre) = compileExpr ctx cond
        let bodyStmt = compileStmt ctx body
        ctx.ForLoopIncr <- savedForLoopIncr
        ctx.LoopDepth <- savedLoopDepth
        let cBool = ensureBoolCond cond c
        // Execute body once, then loop
        HL.seqList [bodyStmt; HL.seqList cPre; HL.While(cBool, HL.seqList [bodyStmt; HL.seqList cPre])]

    | SFor(init, cond, incr, body) ->
        // Desugar: init; while(cond) { body; incr }
        let savedLoopDepth = ctx.LoopDepth
        ctx.LoopDepth <- ctx.LoopDepth + 1
        let initStmt = match init with Some s -> compileStmt ctx s | None -> HL.seqList []
        let (c, cPre) = match cond with Some e -> compileExpr ctx e | None -> (HL.Const 1L, [])
        // Compile increment before body so ForLoopIncr is available for unlabeled continue
        let incrStmt = match incr with
                       | Some e -> let (_, pre) = compileExpr ctx e in HL.seqList pre
                       | None -> HL.seqList []
        let savedForLoopIncr = ctx.ForLoopIncr
        ctx.ForLoopIncr <- match incr with Some _ -> Some incrStmt | None -> None
        let bodyStmt = compileStmt ctx body
        ctx.ForLoopIncr <- savedForLoopIncr
        ctx.LoopDepth <- savedLoopDepth
        let cBool = match cond with Some condExpr -> ensureBoolCond condExpr c | None -> c
        HL.seqList [initStmt; HL.seqList cPre; HL.While(cBool, HL.seqList [bodyStmt; incrStmt; HL.seqList cPre])]

    | SForIn(varDecl, obj, body) ->
        // for-in: iterate over property names
        let varName = match varDecl with ForVar n | ForLet n | ForConst n -> n
        ctx.DeclaredVars <- Set.add varName ctx.DeclaredVars
        ctx.StringVars <- Set.add varName ctx.StringVars

        // Helper: emit dynamic for-in loop using __obj_keys
        let emitDynamicForIn (objExpr: HL.Expr) (objPre: HL.Expr list) =
            let keysTmp = fresh ctx "forInKeys"
            let lenTmp = fresh ctx "forInLen"
            let iTmp = fresh ctx "forInIdx"
            ctx.DeclaredVars <- Set.add keysTmp ctx.DeclaredVars
            ctx.ArrayVars <- Set.add keysTmp ctx.ArrayVars
            ctx.DeclaredVars <- Set.add lenTmp ctx.DeclaredVars
            ctx.DeclaredVars <- Set.add iTmp ctx.DeclaredVars
            let savedLoopDepth = ctx.LoopDepth
            let savedForLoopIncr = ctx.ForLoopIncr
            ctx.LoopDepth <- ctx.LoopDepth + 1
            ctx.ForLoopIncr <- None
            let isConst = match varDecl with ForConst _ -> true | _ -> false
            let savedConstVars = ctx.ConstVars
            if isConst then ctx.ConstVars <- Set.add varName ctx.ConstVars
            let bodyStmt = compileStmt ctx body
            ctx.ConstVars <- savedConstVars
            ctx.ForLoopIncr <- savedForLoopIncr
            ctx.LoopDepth <- savedLoopDepth
            let loopBody = HL.seqList [
                HL.Set(varName, HL.Builtin("arr_get", [HL.Var keysTmp; HL.Var iTmp]))
                bodyStmt
                HL.Set(iTmp, HL.Op(IAdd W64, [HL.Var iTmp; HL.Const 8L]))
            ]
            let cond = HL.JsOp(JsLt, [HL.Var iTmp; HL.Var lenTmp])
            HL.seqList (objPre @ [
                HL.Set(keysTmp, HL.Builtin("obj_keys_enum", [objExpr]))
                HL.Set(lenTmp, HL.Builtin("arr_len_smi", [HL.Var keysTmp]))
                HL.Set(iTmp, HL.Const 1L)  // Smi(0)
                HL.While(cond, loopBody)
            ])

        // Try to get property names from compile-time layout if available
        match obj with
        | EVar objName ->
            match Map.tryFind objName ctx.ObjectLayouts with
            | Some layout ->
                // Known layout - unroll loop with compile-time string keys
                let propNames = layout |> Map.toList |> List.map fst
                let isConst = match varDecl with ForConst _ -> true | _ -> false
                let savedConstVars = ctx.ConstVars
                if isConst then ctx.ConstVars <- Set.add varName ctx.ConstVars
                let stmts =
                    propNames |> List.collect (fun propName ->
                        let (strVal, strPre) = emitStringAlloc ctx propName
                        let bodyStmt = compileStmt ctx body
                        strPre @ [HL.Set(varName, strVal); bodyStmt]
                    )
                ctx.ConstVars <- savedConstVars
                HL.seqList stmts
            | None ->
                // Unknown layout - use __obj_keys runtime loop
                let (objE, objPre) = compileExpr ctx obj
                emitDynamicForIn objE objPre
        | _ ->
            // Complex object expression - use __obj_keys runtime loop
            let (objE, objPre) = compileExpr ctx obj
            emitDynamicForIn objE objPre

    | SForOf(varDecl, iterable, body) ->
        // for-of is desugared to a regular for loop in the parser
        failwith "SForOf should have been desugared by parser"

    | SReturn expr ->
        match ctx.GeneratorStateVar with
        | Some genStateVar ->
            // In generator function: mark done, return the value directly
            let (value, pre) =
                match expr with
                | Some e -> compileExpr ctx e
                | None -> (HL.Const(SpecialValues.undefinedValue()), [])
            let doneTmp = fresh ctx "_done"
            HL.seqList(pre @ [
                HL.Set(doneTmp, HL.Builtin("gen_set_done", [HL.Var genStateVar]))
                HL.Return [value]
            ])
        | None ->
        match ctx.AsyncPromiseVar with
        | Some promiseVar ->
            // In async function: resolve the promise and return it
            let (valueExpr, pre) =
                match expr with
                | Some e -> compileExpr ctx e
                | None -> (HL.Const(SpecialValues.undefinedValue()), [])

            // Promise resolution: set state=0 (resolved) and value
            // Promise layout (uniform header):
            // [header:4][shapeId:4][state:4][value:4][continuation:4] = 24 bytes
            let ptrTmp = fresh ctx "promisePtr"
            let valTmp = fresh ctx "resolveVal"
            let resolveStmts = [
                // Capture value first
                HL.Set(valTmp, valueExpr)
                // Convert promise offset to absolute address for memory access
                HL.Set(ptrTmp, HL.Op(IAdd W64, [HL.Var promiseVar; HL.HeapBase]))
                // Store state=0 (resolved) at offset 8
                HL.Store(W32, HL.Op(IAdd W64, [HL.Var ptrTmp; HL.Const 8L]), HL.Const 0L)
                // Store value at offset 12 (ptr + 12)
                HL.Store(W32, HL.Op(IAdd W64, [HL.Var ptrTmp; HL.Const 12L]),
                         HL.Op(IAnd W64, [HL.Var valTmp; HL.Const 0xFFFFFFFFL]))
            ]

            HL.seqList(pre @ resolveStmts @ [HL.Return [HL.Var promiseVar]])

        | None ->
            // Normal function: just return the value
            match expr with
            | Some e ->
                let (v, pre) = compileExpr ctx e
                HL.seqList(pre @ [HL.Return [v]])
            | None ->
                HL.Return [HL.Const(SpecialValues.undefinedValue())]

    | SFunction(origName, parameters, body) ->
        // Apply function rename if inside a function expression body (avoids name collisions)
        let name =
            match Map.tryFind origName ctx.FuncRenames with
            | Some uniqueName -> uniqueName
            | None -> origName
        // Detect and strip rest parameter (marked with "..." prefix by parser)
        let hasRest = parameters |> List.exists (fun p -> p.StartsWith("..."))
        let (nonRestParams, restParamName) =
            if hasRest then
                let rest = parameters |> List.find (fun p -> p.StartsWith("..."))
                let restName = rest.Substring(3) // strip "..."
                let nonRest = parameters |> List.filter (fun p -> not (p.StartsWith("...")))
                ctx.RestParamFunctions <- Map.add name (List.length nonRest) ctx.RestParamFunctions
                (nonRest, Some restName)
            else
                (parameters, None)
        // For non-escaping functions, rest param is in params list (caller packs).
        // For escaping functions, rest param is built from frame in prologue.
        // We decide which later; for now keep nonRestParams as base.
        let parameters = nonRestParams

        // Record parameter count for missing-argument padding
        ctx.FunctionParamCounts <- Map.add name (List.length parameters) ctx.FunctionParamCounts

        // Compute free variables (captured from enclosing scope)
        // Use pre-computed transitive captures if available (set by EFunction handler
        // for function declarations inside function expression bodies).
        // Otherwise compute from scratch using freeVarsStmts.
        let paramSet = Set.ofList parameters

        // Check if this function escapes (use origName since escape analysis uses original names)
        let escapes = Set.contains origName ctx.EscapingFunctions

        let captured =
            match Map.tryFind origName ctx.PrecomputedCaptures with
            | Some precomputed ->
                precomputed
            | None ->
                // Compute from scratch (no pre-computed data available)
                let bodyFreeVars = freeVarsStmts body
                let nonEscapingKnown = Set.difference ctx.KnownFunctions ctx.EscapingFunctions
                // Expand bodyFreeVars with captures of called non-escaping known functions
                // (same lambda-lifting expansion fix as in EFunction handler)
                let calledNonEsc = calledKnownFuncsStmts nonEscapingKnown body
                let transitiveVars =
                    calledNonEsc |> Set.fold (fun acc calledOrig ->
                        let renamedName =
                            match Map.tryFind calledOrig ctx.FuncRenames with
                            | Some n -> n
                            | None -> calledOrig
                        match Map.tryFind renamedName ctx.FunctionCaptures with
                        | Some caps -> Set.union acc (Set.ofList caps)
                        | None -> acc
                    ) Set.empty
                let bodyFreeVars = Set.union bodyFreeVars transitiveVars
                // Remove locally declared names: var declarations shadow outer captures
                let bodyFreeVars = Set.difference bodyFreeVars (collectAllDeclaredNames body)
                let funcNameOpt = if escapes then None else Some origName
                computeCaptures bodyFreeVars funcNameOpt paramSet nonEscapingKnown ctx.DeclaredVars ctx.BoxedVars ctx.Globals

        // Check if this function body uses 'this' (constructor pattern)
        let bodyUsesThis = usesThisStmts body
        if bodyUsesThis then
            ctx.ThisFunctions <- Set.add name ctx.ThisFunctions

        if escapes then
            // Escaping function: create closure object at runtime (even without captures)
            // The function takes __this as first parameter (JsCall this slot), closure as second
            // ALL functions have __this as first param in the JsCall convention
            let closureParam = "__closure"
            let liftedParams = "__this" :: closureParam :: parameters

            // Detect mutable captures: vars that are both captured and assigned in body,
            // OR already boxed at the outer scope (e.g., vars captured by hoisted functions
            // that are assigned later in mainStmts)
            let bodyAssigned = assignedVarsStmts body
            let mutableCaptures = captured |> List.filter (fun v -> Set.contains v bodyAssigned || Map.containsKey v ctx.BoxedVars) |> Set.ofList

            // Store closure layout for accessing captures
            let closureLayout =
                captured |> List.mapi (fun i v -> (v, i)) |> Map.ofList
            ctx.ClosureLayouts <- Map.add name closureLayout ctx.ClosureLayouts

            // Build BoxedVars map for inner function context
            let innerBoxedVars =
                captured
                |> List.choose (fun v ->
                    if Set.contains v mutableCaptures then
                        Some (v, "__box_" + v)
                    else None)
                |> Map.ofList

            // Compile function body - captures are loaded from closure
            // Reset __this__ layout so constructors don't pollute each other
            let savedThisLayout = Map.tryFind "__this__" ctx.ObjectLayouts
            ctx.ObjectLayouts <- Map.remove "__this__" ctx.ObjectLayouts
            if bodyUsesThis then
                ctx.ObjectLayouts <- Map.add "__this__" (Map.ofList [("__proto__", 0)]) ctx.ObjectLayouts
            // Parameters shadow outer-scope known functions
            let paramNameSet = Set.ofList parameters |> fun s -> match restParamName with Some rp -> Set.add rp s | None -> s
            // Locals = non-function body declarations. These shadow inherited FuncRenames,
            // preventing e.g. `var r = []` from being renamed to `r_fn4` when the parent
            // scope has `function r(...)` renamed via FuncRenames.
            let bodyFuncDeclNames = body |> List.choose (function SFunction(n, _, _) | SAsyncFunction(n, _, _) | SGeneratorFunction(n, _, _) -> Some n | _ -> None) |> Set.ofList
            // Rename function declarations in this body to avoid collisions with inherited renames.
            // Without this, an inner `function e(...)` can reuse an outer `e_fnN` name and clobber it.
            let bodyFuncRenames =
                body |> List.choose (function
                    | SFunction(n, _, _) | SAsyncFunction(n, _, _) | SGeneratorFunction(n, _, _) ->
                        ctx.FreshCounter <- ctx.FreshCounter + 1
                        Some (n, n + "_fn" + string ctx.FreshCounter)
                    | _ -> None)
                |> Map.ofList
            let bodyVarOnlyDecls = Set.difference (collectAllDeclaredNames body) bodyFuncDeclNames

            // Inner-scope boxing: local var declarations captured by closure-creating functions
            let allCapturedInSFunc = varsCapturedByNestedFuncs ctx.EscapingFunctions body
            let varsCapturedByEscInSFunc =
                allCapturedInSFunc
                |> Set.filter (fun v ->
                    not (Set.contains v bodyFuncDeclNames) &&
                    Set.contains v bodyVarOnlyDecls &&
                    not (isPreludeGlobal v) &&
                    not (Map.containsKey v ctx.Globals))

            let (innerScopeBoxAllocEsc, innerScopeBoxMapEsc) =
                varsCapturedByEscInSFunc |> Set.toList |> List.fold (fun (stmts, bmap) varName ->
                    let boxPtrVar = fresh ctx ("__isbox_" + varName)
                    let boxAbsVar = fresh ctx ("__isboxabs_" + varName)
                    let newPtrVar = fresh ctx "__isboxnewptr"
                    let allocStmts = [
                        HL.Set(boxAbsVar, HL.AllocPtr)
                        HL.Set(fresh ctx "_", HL.Store(W64, HL.Var boxAbsVar, HL.Const(SpecialValues.undefinedValue())))
                        HL.Set(newPtrVar, HL.AllocPtrSet(HL.Op(IAdd W64, [HL.Var boxAbsVar; HL.Const 8L])))
                        HL.Set(boxPtrVar, HL.Op(ISub W64, [HL.Var boxAbsVar; HL.HeapBase]))
                    ]
                    (stmts @ allocStmts, Map.add varName boxPtrVar bmap)
                ) ([], Map.empty)

            // Include box pointer variable names in DeclaredVars for lambda-lifted call sites
            let escBoxPtrVarNames = innerScopeBoxMapEsc |> Map.toList |> List.map snd |> Set.ofList
            let funcCtx = { ctx with
                              Params = Set.ofList liftedParams
                              Locals = bodyVarOnlyDecls
                              KnownFunctions = Set.add origName ctx.KnownFunctions |> fun s -> Set.difference s paramNameSet
                              BoxedVars = Map.foldBack Map.add innerScopeBoxMapEsc innerBoxedVars
                              InThisFunction = bodyUsesThis
                              InEscapingFunction = true
                              // DeclaredVars for escaping function: lifted params + captured vars + body declarations + rest param + box pointers.
                              // NOT inheriting parent DeclaredVars - only closure captures are available from outer scope.
                              DeclaredVars = Set.ofList liftedParams |> Set.union (Set.ofList captured) |> Set.union (collectAllDeclaredNames body) |> Set.union escBoxPtrVarNames |> fun s -> match restParamName with Some rp -> Set.add rp s | None -> s
                              FuncRenames = Map.foldBack Map.add bodyFuncRenames ctx.FuncRenames
                              PrecomputedCaptures = Map.empty
                              PreAllocatedClosures = Map.empty }
            // Mark rest param as ArrayVar so array methods work on it
            match restParamName with
            | Some rp -> funcCtx.ArrayVars <- Set.add rp funcCtx.ArrayVars
            | None -> ()
            // Mark array-destructured params (__aparam_N) as ArrayVars
            for p in parameters do
                if p.StartsWith("__aparam_") then
                    funcCtx.ArrayVars <- Set.add p funcCtx.ArrayVars

            // Generate capture loading preamble
            let captureLoads =
                captured |> List.mapi (fun i capturedVar ->
                    let (loadExpr, loadStmts) = emitClosureGetCapture funcCtx (HL.Var closureParam) i
                    if Set.contains capturedVar mutableCaptures then
                        // Mutable capture: closure holds box pointer, load it into box var
                        let boxVar = "__box_" + capturedVar
                        loadStmts @ [HL.Set(boxVar, loadExpr)]
                    else
                        // Apply FuncRenames: EVar resolves through FuncRenames, so the loaded
                        // capture must be stored under the renamed name to match
                        let resolvedName =
                            match Map.tryFind capturedVar funcCtx.FuncRenames with
                            | Some renamed -> renamed
                            | None -> capturedVar
                        loadStmts @ [HL.Set(resolvedName, loadExpr)]
                ) |> List.concat

            // Initialize all var/function-declared names to undefined (JS hoisting).
            // Needed because escaping inner functions may capture these before assignment.
            // Use RENAMED names for function declarations (FuncRenames) so the init
            // matches the variable name that compileExpr/compileStmt will produce.
            let allBodyDeclsEsc = collectAllDeclaredNames body
            let varInitStmtsEsc =
                allBodyDeclsEsc
                |> Set.toList
                |> List.choose (fun declName ->
                    // Don't init params (already set) or captures (loaded above)
                    if Set.contains declName (Set.ofList liftedParams) || List.contains declName captured then None
                    else
                        // Only apply FuncRenames for function declarations in the body.
                        // Var declarations that shadow outer function names must use the
                        // original name (isShadowed prevents renaming in the body).
                        let resolvedName =
                            if Set.contains declName bodyVarOnlyDecls then declName
                            else
                                match Map.tryFind declName funcCtx.FuncRenames with
                                | Some rn -> rn
                                | None -> declName
                        Some (HL.Set(resolvedName, jsUndefined)))
            let bodyStmts = body |> List.map (compileStmt funcCtx)
            // Save constructor layout before restoring (use funcCtx since that's what the body modifies)
            if bodyUsesThis then
                match Map.tryFind "__this__" funcCtx.ObjectLayouts with
                | Some layout -> ctx.ConstructorLayouts <- Map.add name layout ctx.ConstructorLayouts
                | None -> ()
            // Restore __this__ layout
            match savedThisLayout with
            | Some l -> ctx.ObjectLayouts <- Map.add "__this__" l ctx.ObjectLayouts
            | None -> ctx.ObjectLayouts <- Map.remove "__this__" ctx.ObjectLayouts
            // Build rest param prologue if needed
            // For escaping functions, frame args are: [__closure, param1, param2, ..., restArgs...]
            // skipCount = 1 (__closure) + number of non-rest user params
            let restPrologue =
                match restParamName with
                | Some rp ->
                    emitRestParamPrologue funcCtx rp (1 + parameters.Length)
                | None -> []
            let funcBody = HL.seqList (restPrologue @ captureLoads @ varInitStmtsEsc @ innerScopeBoxAllocEsc @ bodyStmts @ [HL.Return [HL.Const(SpecialValues.undefinedValue())]])

            // Merge any functions added by inner (escaping) functions back to parent
            ctx.Functions <- funcCtx.Functions
            ctx.FuncTableIndices <- funcCtx.FuncTableIndices
            ctx.FreshCounter <- funcCtx.FreshCounter

            ctx.Functions <- (name, liftedParams, restParamName, funcBody) :: ctx.Functions

            // Check if closure was pre-allocated by EFunction handler's two-phase init
            let preAllocClosureTmp = Map.tryFind origName ctx.PreAllocatedClosures

            // Closure variable: use pre-allocated or create new
            let (closureTmp, closureAllocStmts) =
                match preAllocClosureTmp with
                | Some preTmp ->
                    // Closure already allocated and name assigned; just use it
                    (preTmp, [])
                | None ->
                    // Normal path: allocate closure + set func ptr + assign name
                    let tmp = fresh ctx "clos"
                    let (closureAlloc, allocStmts) = emitClosureAlloc ctx (List.length captured)
                    let funcPtrStmts = emitClosureSetFunc ctx (HL.Var tmp) name
                    (tmp, allocStmts @ [HL.Set(tmp, closureAlloc)] @ funcPtrStmts)

            // For mutable captures: allocate box in enclosing scope, store initial value,
            // then put box pointer into closure slot.
            // Skip variables already boxed at outer scope (they share the existing box).
            let (boxAllocStmts, boxVarMap) =
                captured
                |> List.choose (fun v ->
                    if Set.contains v mutableCaptures && not (Map.containsKey v ctx.BoxedVars) then Some v else None)
                |> List.fold (fun (stmts, bmap) v ->
                    let boxPtrVar = fresh ctx ("box_" + v)
                    let boxAbsVar = fresh ctx ("boxabs_" + v)
                    let newPtrVar = fresh ctx "newboxptr"
                    // Resolve through FuncRenames + boxed vars for initial value
                    let (initValExpr, initValPre) = compileExpr ctx (EVar v)
                    let initValTmp = fresh ctx "boxinit"
                    let allocStmts = initValPre @ [
                        HL.Set(initValTmp, initValExpr)
                        // Allocate box: get absolute address, store initial value, bump alloc ptr
                        HL.Set(boxAbsVar, HL.AllocPtr)
                        // Store initial value into box
                        HL.Set(fresh ctx "_", HL.Store(W64, HL.Var boxAbsVar, HL.Var initValTmp))
                        // Bump alloc pointer by 8 bytes (one 64-bit cell)
                        HL.Set(newPtrVar, HL.AllocPtrSet(HL.Op(IAdd W64, [HL.Var boxAbsVar; HL.Const 8L])))
                        // Convert to offset for storage in closure captures
                        HL.Set(boxPtrVar, HL.Op(ISub W64, [HL.Var boxAbsVar; HL.HeapBase]))
                    ]
                    (stmts @ allocStmts, Map.add v boxPtrVar bmap)
                ) ([], Map.empty)

            // Update outer scope to read/write mutable captures through box pointers
            if not boxVarMap.IsEmpty then
                ctx.BoxedVars <- Map.foldBack Map.add boxVarMap ctx.BoxedVars

            let captureStmts =
                captured |> List.mapi (fun i capturedVar ->
                    if Set.contains capturedVar mutableCaptures then
                        // Store box pointer (not value) into closure.
                        // Use newly allocated box if available, otherwise use existing outer box.
                        match Map.tryFind capturedVar boxVarMap with
                        | Some boxPtrVar ->
                            emitClosureSetCapture ctx (HL.Var closureTmp) i (HL.Var boxPtrVar)
                        | None ->
                            match Map.tryFind capturedVar ctx.BoxedVars with
                            | Some outerBoxPtr ->
                                emitClosureSetCapture ctx (HL.Var closureTmp) i (HL.Var outerBoxPtr)
                            | None -> failwithf "Mutable capture '%s' has no box" capturedVar
                    else
                        // Use compileExpr to properly resolve FuncRenames, globals, boxed vars
                        let (valExpr, valPre) = compileExpr ctx (EVar capturedVar)
                        let valTmp = fresh ctx "capval"
                        valPre @ [HL.Set(valTmp, valExpr)] @ emitClosureSetCapture ctx (HL.Var closureTmp) i (HL.Var valTmp)
                ) |> List.concat

            let nameAssign =
                match preAllocClosureTmp with
                | Some _ -> [] // Already assigned in pre-allocation phase
                | None -> [HL.Set(name, HL.Var closureTmp)]
            HL.seqList (boxAllocStmts @ closureAllocStmts @ captureStmts @ nameAssign)
        else
            // Non-escaping or no captures: use lambda lifting (more efficient)

            // Detect mutable captures: vars that are both captured and assigned in body
            let bodyAssigned = assignedVarsStmts body
            let mutableCaptures = captured |> List.filter (fun v -> Set.contains v bodyAssigned) |> Set.ofList

            // Determine which captures need box pointers:
            // - Mutable captures (assigned in this function's body)
            // - Captures already boxed in outer scope (mutated by other functions)
            let needsBoxPtr =
                captured |> List.filter (fun v ->
                    Set.contains v mutableCaptures || Map.containsKey v ctx.BoxedVars
                ) |> Set.ofList

            // Allocate boxes for mutable captures not yet boxed in outer scope
            let (boxAllocStmts, newBoxVarMap) =
                captured
                |> List.choose (fun v ->
                    if Set.contains v mutableCaptures && not (Map.containsKey v ctx.BoxedVars) then Some v else None)
                |> List.fold (fun (stmts, bmap) v ->
                    let boxPtrVar = fresh ctx ("box_" + v)
                    let boxAbsVar = fresh ctx ("boxabs_" + v)
                    let newPtrVar = fresh ctx "newboxptr"
                    // Resolve through FuncRenames + boxed vars for initial value
                    let (initValExpr, initValPre) = compileExpr ctx (EVar v)
                    let initValTmp = fresh ctx "boxinit"
                    let allocStmts = initValPre @ [
                        HL.Set(initValTmp, initValExpr)
                        HL.Set(boxAbsVar, HL.AllocPtr)
                        HL.Set(fresh ctx "__discard", HL.Store(W64, HL.Var boxAbsVar, HL.Var initValTmp))
                        HL.Set(newPtrVar, HL.AllocPtrSet(HL.Op(IAdd W64, [HL.Var boxAbsVar; HL.Const 8L])))
                        HL.Set(boxPtrVar, HL.Op(ISub W64, [HL.Var boxAbsVar; HL.HeapBase]))
                    ]
                    (stmts @ allocStmts, Map.add v boxPtrVar bmap)
                ) ([], Map.empty)

            // Update outer BoxedVars for newly allocated boxes
            if not newBoxVarMap.IsEmpty then
                ctx.BoxedVars <- Map.foldBack Map.add newBoxVarMap ctx.BoxedVars

            // Store original variable names in FunctionCaptures.
            // At call sites, the caller resolves box pointers from its own BoxedVars map.
            // This avoids name mismatches when intermediate functions use different box pointer
            // variable names (e.g., "__isbox_jn" in outer scope vs "__box_jn" in a lambda-lifted caller).
            ctx.FunctionCaptures <- Map.add name captured ctx.FunctionCaptures

            // Lambda lifting: use __box_v param names for boxed captures
            let liftedCaptures =
                captured |> List.map (fun v ->
                    if Set.contains v needsBoxPtr then "__box_" + v
                    else v
                )

            // Lambda lifting: add captured vars as extra parameters
            // ALL functions have __this as first param in the JsCall convention
            // For non-escaping functions with rest params, include rest param in params list
            // (caller packs rest args into an array at the call site)
            let restInParams = match restParamName with Some rp -> [rp] | None -> []
            let liftedParams = "__this" :: parameters @ restInParams @ liftedCaptures

            // Build BoxedVars for inner function context (don't inherit parent's BoxedVars)
            let innerBoxedVars =
                captured
                |> List.choose (fun v ->
                    if Set.contains v needsBoxPtr then
                        Some (v, "__box_" + v)
                    else None)
                |> Map.ofList

            // Compile function body with lifted parameters
            // Reset __this__ layout so constructors don't pollute each other
            let savedThisLayout2 = Map.tryFind "__this__" ctx.ObjectLayouts
            ctx.ObjectLayouts <- Map.remove "__this__" ctx.ObjectLayouts
            if bodyUsesThis then
                ctx.ObjectLayouts <- Map.add "__this__" (Map.ofList [("__proto__", 0)]) ctx.ObjectLayouts
            // Parameters shadow outer-scope known functions
            let paramNameSetNE = Set.ofList parameters |> fun s -> match restParamName with Some rp -> Set.add rp s | None -> s
            // Locals = non-function body declarations. These shadow inherited FuncRenames,
            // preventing e.g. `var r = []` from being renamed to `r_fn4` when the parent
            // scope has `function r(...)` renamed via FuncRenames.
            let bodyFuncDeclNamesNE = body |> List.choose (function SFunction(n, _, _) | SAsyncFunction(n, _, _) | SGeneratorFunction(n, _, _) -> Some n | _ -> None) |> Set.ofList
            // Rename function declarations in this body to avoid collisions with inherited renames.
            let bodyFuncRenamesNE =
                body |> List.choose (function
                    | SFunction(n, _, _) | SAsyncFunction(n, _, _) | SGeneratorFunction(n, _, _) ->
                        ctx.FreshCounter <- ctx.FreshCounter + 1
                        Some (n, n + "_fn" + string ctx.FreshCounter)
                    | _ -> None)
                |> Map.ofList
            let bodyVarOnlyDeclsNE = Set.difference (collectAllDeclaredNames body) bodyFuncDeclNamesNE
            let funcCtx = { ctx with
                              Params = Set.ofList liftedParams
                              Locals = bodyVarOnlyDeclsNE
                              KnownFunctions = Set.add origName ctx.KnownFunctions |> fun s -> Set.difference s paramNameSetNE
                              BoxedVars = innerBoxedVars
                              InThisFunction = bodyUsesThis
                              InEscapingFunction = false
                              // DeclaredVars for lambda-lifted function: only lifted params + body declarations.
                              // NOT inheriting parent DeclaredVars because only captured vars are available,
                              // and those are already in liftedParams as extra parameters.
                              DeclaredVars = Set.ofList liftedParams |> Set.union (collectAllDeclaredNames body) |> fun s -> match restParamName with Some rp -> Set.add rp s | None -> s
                              FuncRenames = Map.foldBack Map.add bodyFuncRenamesNE ctx.FuncRenames
                              PrecomputedCaptures = Map.empty
                              PreAllocatedClosures = Map.empty }
            // Mark rest param as ArrayVar so array methods work on it
            match restParamName with
            | Some rp -> funcCtx.ArrayVars <- Set.add rp funcCtx.ArrayVars
            | None -> ()
            // Mark array-destructured params (__aparam_N) as ArrayVars
            for p in parameters do
                if p.StartsWith("__aparam_") then
                    funcCtx.ArrayVars <- Set.add p funcCtx.ArrayVars

            // Initialize all var/function-declared names to undefined (JS hoisting).
            // Needed because escaping inner functions may capture these variables before assignment.
            // Use RENAMED names for function declarations (FuncRenames) so the init
            // matches the variable name that compileExpr/compileStmt will produce.
            let allBodyDeclsNE = collectAllDeclaredNames body
            let varInitStmtsNE =
                allBodyDeclsNE
                |> Set.toList
                |> List.choose (fun declName ->
                    if Set.contains declName (Set.ofList liftedParams) then None
                    else
                        // Only apply FuncRenames for function declarations in the body.
                        // Var declarations that shadow outer function names must use the
                        // original name (isShadowed prevents renaming in the body).
                        let resolvedName =
                            if Set.contains declName bodyVarOnlyDeclsNE then declName
                            else
                                match Map.tryFind declName funcCtx.FuncRenames with
                                | Some rn -> rn
                                | None -> declName
                        Some (HL.Set(resolvedName, jsUndefined)))
            let bodyStmts = body |> List.map (compileStmt funcCtx)
            // Save constructor layout before restoring (use funcCtx since that's what the body modifies)
            if bodyUsesThis then
                match Map.tryFind "__this__" funcCtx.ObjectLayouts with
                | Some layout ->
                    ctx.ConstructorLayouts <- Map.add name layout ctx.ConstructorLayouts
                | None -> ()
            // Restore __this__ layout
            match savedThisLayout2 with
            | Some l -> ctx.ObjectLayouts <- Map.add "__this__" l ctx.ObjectLayouts
            | None -> ctx.ObjectLayouts <- Map.remove "__this__" ctx.ObjectLayouts
            let funcBody = HL.seqList (varInitStmtsNE @ bodyStmts @ [HL.Return [HL.Const(SpecialValues.undefinedValue())]])

            // Merge any functions added by inner (escaping) functions back to parent
            ctx.Functions <- funcCtx.Functions
            ctx.FuncTableIndices <- funcCtx.FuncTableIndices
            ctx.FreshCounter <- funcCtx.FreshCounter

            ctx.Functions <- (name, liftedParams, restParamName, funcBody) :: ctx.Functions

            // Return box allocation stmts (if any needed for mutable captures)
            HL.seqList boxAllocStmts

    | SAsyncFunction(name, parameters, body) ->
        // Async function declaration: similar to regular function but returns a promise
        // Use freeVarsStmts to properly track local variable declarations
        let bodyFreeVars = freeVarsStmts body
        let paramSet = Set.ofList parameters
        let nonEscapingKnown = Set.difference ctx.KnownFunctions ctx.EscapingFunctions
        let captured = computeCaptures bodyFreeVars (Some name) paramSet nonEscapingKnown ctx.DeclaredVars ctx.BoxedVars ctx.Globals

        // Always use closure approach for async functions (they need to capture state)
        let closureParam = "__closure"
        let liftedParams = closureParam :: parameters

        let closureLayout =
            captured |> List.mapi (fun i v -> (v, i)) |> Map.ofList
        ctx.ClosureLayouts <- Map.add name closureLayout ctx.ClosureLayouts

        // Generate promise variable name BEFORE creating funcCtx
        let promiseTmp = fresh ctx "asyncPromise"

        let funcCtx = { ctx with
                          Params = Set.ofList liftedParams
                          Locals = Set.empty
                          KnownFunctions = Set.add name ctx.KnownFunctions
                          AsyncPromiseVar = Some promiseTmp
                          InEscapingFunction = true
                          DeclaredVars = ctx.DeclaredVars |> Set.union (Set.ofList liftedParams) |> Set.union (Set.ofList captured) |> Set.union (collectAllDeclaredNames body) }

        let captureLoads =
            captured |> List.mapi (fun i capturedVar ->
                let (loadExpr, loadStmts) = emitClosureGetCapture funcCtx (HL.Var closureParam) i
                loadStmts @ [HL.Set(capturedVar, loadExpr)]
            ) |> List.concat

        // Create promise via builtin call
        let promiseCreateExpr = HL.Builtin("promise_create", [HL.Const 0L])

        // Compile body statements - SReturn will handle promise resolution
        let bodyStmts = body |> List.map (compileStmt funcCtx)

        let asyncBody = HL.seqList (
            captureLoads @
            [HL.Set(promiseTmp, promiseCreateExpr)] @
            bodyStmts @
            // Fallback return if body falls through
            [HL.Return [HL.Var promiseTmp]]
        )

        ctx.Functions <- (name, liftedParams, None, asyncBody) :: ctx.Functions

        // Mark the async function name as a closure variable so calls use closure calling convention
        ctx.ClosureVars <- Set.add name ctx.ClosureVars

        // At runtime, allocate closure
        let closureTmp = fresh ctx "asyncClos"
        let (closureAlloc, allocStmts) = emitClosureAlloc ctx (List.length captured)
        let funcPtrStmts = emitClosureSetFunc ctx (HL.Var closureTmp) name
        let captureStmts =
            captured |> List.mapi (fun i capturedVar ->
                emitClosureSetCapture ctx (HL.Var closureTmp) i (HL.Var capturedVar)
            ) |> List.concat

        HL.seqList (allocStmts @ [HL.Set(closureTmp, closureAlloc)] @ funcPtrStmts @ captureStmts @ [HL.Set(name, HL.Var closureTmp)])

    | SGeneratorFunction(name, parameters, body) ->
        // Generator function declaration: compile as EGeneratorFunction then bind to name
        let (genExpr, genStmts) = compileExpr ctx (EGeneratorFunction(Some name, parameters, body))
        ctx.ClosureVars <- Set.add name ctx.ClosureVars
        HL.seqList(genStmts @ [HL.Set(name, genExpr)])

    | SThrow expr ->
        let (e, pre) = compileExpr ctx expr
        // Use tag 0 for JS exceptions (generic exception)
        HL.seqList(pre @ [HL.Throw(0, [e])])

    | STry(tryBody, exnVar, catchBody, finallyBody) ->
        // Compile a statement list preserving the last expression's value
        let compileStmtsAsExpr stmts =
            match List.rev stmts with
            | [] -> HL.seqList []
            | last :: restRev ->
                let rest = List.rev restRev
                let restCompiled = rest |> List.map (compileStmt ctx)
                let lastCompiled =
                    match last with
                    | SExpr expr ->
                        let (e, pre) = compileExpr ctx expr
                        HL.seqList(pre @ [e])
                    | other -> compileStmt ctx other
                HL.seqList(restCompiled @ [lastCompiled])
        match finallyBody with
        | Some finBody ->
            // Lower finally to a letrec called in both paths.
            // With catch:  letrec _fin() = finBody in try { body; _fin() } catch(e) { catchBody; _fin() }
            // Without:     letrec _fin() = finBody in try { body; _fin() } catch(e) { _fin(); throw e }
            let finName = fresh ctx "_finally"
            let finallyStmt = HL.seqList(finBody |> List.map (compileStmt ctx))
            let hasCatch = not catchBody.IsEmpty
            let finCall = HL.Call(HL.Var finName, [])
            let tryStmt = HL.seqList((tryBody |> List.map (compileStmt ctx)) @ [finCall])
            let catchStmt =
                if hasCatch then
                    HL.seqList((catchBody |> List.map (compileStmt ctx)) @ [finCall])
                else
                    HL.seqList([finCall; HL.Throw(0, [HL.Var exnVar])])
            let tryCatch = HL.Try(tryStmt, [(0, [exnVar], catchStmt)], None)
            HL.LetRec([(finName, [], None, finallyStmt)], tryCatch)
        | None ->
            let tryStmt = compileStmtsAsExpr tryBody
            let catchStmt = compileStmtsAsExpr catchBody
            HL.Try(tryStmt, [(0, [exnVar], catchStmt)], None)

    | SSwitch(expr, cases) ->
        // Compile switch as chained if-else with fall-through
        // switch(x) { case 1: a; case 2: b; default: c }
        // → if (x == 1) { a; b; c } else if (x == 2) { b; c } else { c }
        let (switchVal, switchPre) = compileExpr ctx expr
        let switchTmp = fresh ctx "switch"

        // Group cases: each case falls through to subsequent cases unless there's a break
        // For simplicity, we'll collect all statements from each case onwards
        let collectFallThrough (cases: SwitchCase list) (startIdx: int) : Stmt list =
            cases
            |> List.skip startIdx
            |> List.collect (fun c -> c.Body)

        // Find default case index
        let defaultIdx = cases |> List.tryFindIndex (fun c -> c.Test.IsNone)

        // Build if-else chain
        let rec buildChain idx =
            if idx >= List.length cases then
                // No more cases - emit default if exists
                match defaultIdx with
                | Some di ->
                    let defaultStmts = collectFallThrough cases di
                    HL.seqList(defaultStmts |> List.map (compileStmt ctx))
                | None -> HL.seqList []
            else
                let case = cases.[idx]
                match case.Test with
                | Some testExpr ->
                    // case X: ...
                    let (testVal, testPre) = compileExpr ctx testExpr
                    let cond = HL.Op(ICmp(W64, Eq), [HL.Var switchTmp; testVal])
                    let thenBranch =
                        let stmts = collectFallThrough cases idx
                        HL.seqList(stmts |> List.map (compileStmt ctx))
                    let elseBranch = buildChain (idx + 1)
                    HL.seqList(testPre @ [HL.If(cond, thenBranch, elseBranch)])
                | None ->
                    // default: - skip it here, handled at the end of chain
                    buildChain (idx + 1)

        HL.seqList(switchPre @ [HL.Set(switchTmp, switchVal)] @ [buildChain 0])

    | SBreak None -> HL.Break(0, [])
    | SBreak(Some label) ->
        match Map.tryFind label ctx.Labels with
        | Some(labelDepth, _) -> HL.Break(ctx.LoopDepth - labelDepth - 1, [])
        | None -> failwithf "Unknown label: %s" label
    | SContinue None ->
        match ctx.ForLoopIncr with
        | Some incr -> HL.seqList [incr; HL.Continue 0]
        | None -> HL.Continue 0
    | SContinue(Some label) ->
        match Map.tryFind label ctx.Labels with
        | Some(labelDepth, Some incrExpr) ->
            // For labeled continue on for-loops: emit increment before continuing
            HL.seqList [incrExpr; HL.Continue(ctx.LoopDepth - labelDepth - 1)]
        | Some(labelDepth, None) ->
            HL.Continue(ctx.LoopDepth - labelDepth - 1)
        | None -> failwithf "Unknown label: %s" label
    | SLabel(label, inner) ->
        // For for-loops, capture the increment expression for labeled continue
        let incrExpr =
            match inner with
            | SFor(_, _, Some incr, _) ->
                let savedLoopDepth = ctx.LoopDepth
                ctx.LoopDepth <- ctx.LoopDepth + 1
                let (_, pre) = compileExpr ctx incr
                ctx.LoopDepth <- savedLoopDepth
                Some(HL.seqList pre)
            | _ -> None
        let isLoop =
            match inner with
            | SFor _ | SWhile _ | SDoWhile _ | SForIn _ | SForOf _ -> true
            | _ -> false
        let savedLabels = ctx.Labels
        ctx.Labels <- Map.add label (ctx.LoopDepth, incrExpr) ctx.Labels
        if isLoop then
            // Loops already increment LoopDepth and create a LoopFrame
            let result = compileStmt ctx inner
            ctx.Labels <- savedLabels
            result
        else
            // Non-loop labeled statements need a Block frame so break targets them
            let savedLoopDepth = ctx.LoopDepth
            ctx.LoopDepth <- ctx.LoopDepth + 1
            let result = compileStmt ctx inner
            ctx.LoopDepth <- savedLoopDepth
            ctx.Labels <- savedLabels
            HL.Block(result)
    | SEmpty -> HL.seqList []

// ============================================================================
// Program Compilation
// ============================================================================

/// Pre-register shapes from all object literals in the program
/// This ensures shapes exist before compiling functions (which are hoisted)
let rec private preRegisterShapesExpr (ctx: CompileCtx) (expr: Js.Lang.Ast.Expr) : unit =
    match expr with
    | Js.Lang.Ast.EObject props ->
        // Register shape for this object literal (only if all keys are PropName)
        let hasComputed = props |> List.exists (fun (k, _) -> match k with Js.Lang.Ast.PropExpr _ -> true | _ -> false)
        let hasSpread = props |> List.exists (fun (k, _) -> match k with Js.Lang.Ast.PropSpread -> true | _ -> false)
        if not hasComputed && not hasSpread then
            let layout = props |> List.mapi (fun i (k, _) -> (match k with Js.Lang.Ast.PropName n -> n | Js.Lang.Ast.PropExpr _ | Js.Lang.Ast.PropSpread -> ""), i) |> Map.ofList
            ctx.Shapes.GetOrCreate(layout) |> ignore
        // Also scan property keys and values
        props |> List.iter (fun (k, v) ->
            match k with Js.Lang.Ast.PropExpr e -> preRegisterShapesExpr ctx e | _ -> ()
            preRegisterShapesExpr ctx v)
    | Js.Lang.Ast.EArray elems ->
        elems |> List.iter (preRegisterShapesExpr ctx)
    | Js.Lang.Ast.EBinary(_, l, r) ->
        preRegisterShapesExpr ctx l
        preRegisterShapesExpr ctx r
    | Js.Lang.Ast.EUnary(_, e) -> preRegisterShapesExpr ctx e
    | Js.Lang.Ast.ECall(callee, args) ->
        preRegisterShapesExpr ctx callee
        args |> List.iter (preRegisterShapesExpr ctx)
    | Js.Lang.Ast.EProperty(e, _) -> preRegisterShapesExpr ctx e
    | Js.Lang.Ast.EAssign(Js.Lang.Ast.EIndex(Js.Lang.Ast.EVar arrName, Js.Lang.Ast.ENumber n), r) when canBeSmi n ->
        // Reserve slot in ObjectLayouts for constant numeric index assignments
        // to prevent collision with named properties (e.g. arr[0] vs arr.length)
        // Only track declared vars here; unknown/global bindings must stay runtime-driven.
        if Set.contains arrName ctx.DeclaredVars then
            let intIdx = int n
            let idxKey = string intIdx
            let layout = defaultArg (Map.tryFind arrName ctx.ObjectLayouts) Map.empty
            if not (Map.containsKey idxKey layout) then
                ctx.ObjectLayouts <- Map.add arrName (Map.add idxKey intIdx layout) ctx.ObjectLayouts
        preRegisterShapesExpr ctx r
    | Js.Lang.Ast.EAssign(l, r) ->
        preRegisterShapesExpr ctx l
        preRegisterShapesExpr ctx r
    | Js.Lang.Ast.ECompoundAssign(_, l, r) ->
        preRegisterShapesExpr ctx l
        preRegisterShapesExpr ctx r
    | Js.Lang.Ast.ETernary(c, t, e) ->
        preRegisterShapesExpr ctx c
        preRegisterShapesExpr ctx t
        preRegisterShapesExpr ctx e
    | Js.Lang.Ast.EIndex(a, i) ->
        preRegisterShapesExpr ctx a
        preRegisterShapesExpr ctx i
    | Js.Lang.Ast.ENew(c, args) ->
        preRegisterShapesExpr ctx c
        args |> List.iter (preRegisterShapesExpr ctx)
    | Js.Lang.Ast.EFunction(_, _, body) ->
        body |> List.iter (preRegisterShapesStmt ctx)
    | _ -> ()

and private preRegisterShapesStmt (ctx: CompileCtx) (stmt: Js.Lang.Ast.Stmt) : unit =
    match stmt with
    | Js.Lang.Ast.SVar(name, Some e) | Js.Lang.Ast.SLet(name, Some e) ->
        // Keep declared-var tracking in sync during pre-scan so numeric
        // index reservations are recorded for later statements.
        ctx.DeclaredVars <- Set.add name ctx.DeclaredVars
        preRegisterShapesExpr ctx e
    | Js.Lang.Ast.SVar(name, None) | Js.Lang.Ast.SLet(name, None) ->
        ctx.DeclaredVars <- Set.add name ctx.DeclaredVars
    | Js.Lang.Ast.SConst(name, e) ->
        ctx.DeclaredVars <- Set.add name ctx.DeclaredVars
        preRegisterShapesExpr ctx e
    | Js.Lang.Ast.SExpr e -> preRegisterShapesExpr ctx e
    | Js.Lang.Ast.SBlock stmts -> stmts |> List.iter (preRegisterShapesStmt ctx)
    | Js.Lang.Ast.SIf(c, t, e) ->
        preRegisterShapesExpr ctx c
        preRegisterShapesStmt ctx t
        e |> Option.iter (preRegisterShapesStmt ctx)
    | Js.Lang.Ast.SWhile(c, b) ->
        preRegisterShapesExpr ctx c
        preRegisterShapesStmt ctx b
    | Js.Lang.Ast.SDoWhile(b, c) ->
        preRegisterShapesExpr ctx c
        preRegisterShapesStmt ctx b
    | Js.Lang.Ast.SFor(init, cond, incr, body) ->
        init |> Option.iter (preRegisterShapesStmt ctx)
        cond |> Option.iter (preRegisterShapesExpr ctx)
        incr |> Option.iter (preRegisterShapesExpr ctx)
        preRegisterShapesStmt ctx body
    | Js.Lang.Ast.SReturn(Some e) -> preRegisterShapesExpr ctx e
    | Js.Lang.Ast.SReturn None -> ()
    | Js.Lang.Ast.SFunction(_, _, body) -> body |> List.iter (preRegisterShapesStmt ctx)
    | Js.Lang.Ast.SAsyncFunction(_, _, body) -> body |> List.iter (preRegisterShapesStmt ctx)
    | Js.Lang.Ast.SGeneratorFunction(_, _, body) -> body |> List.iter (preRegisterShapesStmt ctx)
    | Js.Lang.Ast.SThrow e -> preRegisterShapesExpr ctx e
    | Js.Lang.Ast.STry(tryBody, _, catchBody, finallyBody) ->
        tryBody |> List.iter (preRegisterShapesStmt ctx)
        catchBody |> List.iter (preRegisterShapesStmt ctx)
        finallyBody |> Option.iter (List.iter (preRegisterShapesStmt ctx))
    | Js.Lang.Ast.SSwitch(expr, cases) ->
        preRegisterShapesExpr ctx expr
        for case in cases do
            case.Test |> Option.iter (preRegisterShapesExpr ctx)
            case.Body |> List.iter (preRegisterShapesStmt ctx)
    | Js.Lang.Ast.SForIn(_, obj, body) ->
        preRegisterShapesExpr ctx obj
        preRegisterShapesStmt ctx body
    | Js.Lang.Ast.SForOf(_, iterable, body) ->
        preRegisterShapesExpr ctx iterable
        preRegisterShapesStmt ctx body
    | Js.Lang.Ast.SBreak _ | Js.Lang.Ast.SContinue _ | Js.Lang.Ast.SEmpty -> ()
    | Js.Lang.Ast.SLabel(_, inner) -> preRegisterShapesStmt ctx inner

/// Compile JS program to IR Module (functions + main)
/// Last compilation's function name → FuncTable index mapping
let mutable private lastFuncTableIndices: Map<string, int> = Map.empty

/// Get the FuncTable indices from the last compileProgramToIR call
let getLastFuncTableIndices () = lastFuncTableIndices

/// When true, suppress emitting obj_set_prop(globalThis, ...) for top-level vars.
/// Used by compilePrelude to avoid polluting globalThis's shape via the JIT path.
let mutable suppressGlobalVarAssign = false

let compileProgramToIR (program: Js.Lang.Ast.Program) : HL.Module =
    // Run escape analysis first to determine which functions need closures
    let escaping = analyzeEscaping program
    let ctx = makeCtx escaping

    // Pre-register shapes from all object literals
    // This ensures shapes exist before compiling functions (which are hoisted)
    program |> List.iter (preRegisterShapesStmt ctx)

    // Flatten top-level SBlocks that start with SFunction (e.g. class with static methods)
    let program =
        program |> List.collect (function
            | SBlock(stmts) when (match stmts with SFunction _ :: _ -> true | _ -> false) -> stmts
            | s -> [s])

    // Separate function declarations from other statements
    let (funcStmts, mainStmts) =
        program |> List.partition (function SFunction _ -> true | _ -> false)

    // First pass: collect all function names
    let funcNames =
        funcStmts
        |> List.choose (function SFunction(name, _, _) -> Some name | _ -> None)
        |> Set.ofList

    // Collect all declared names in the top-level scope (for free variable detection)
    let declaredVars = collectAllDeclaredNames program

    // Initialize context with known function names and declared vars
    let ctx = { ctx with KnownFunctions = funcNames; DeclaredVars = declaredVars }

    // Pre-compute outer-scope boxing: variables declared in mainStmts that are captured
    // by hoisted escaping function declarations need boxing (capture by reference).
    // Without this, closures created at hoist time capture undefined for vars not yet assigned.
    let mainDeclaredVarNames =
        Set.difference (collectAllDeclaredNames mainStmts) funcNames
    let allCapturedAtTopLevel = varsCapturedByNestedFuncs escaping (funcStmts @ mainStmts)
    let varsCapturedByEscaping =
        allCapturedAtTopLevel
        |> Set.filter (fun v ->
            not (Set.contains v funcNames) &&
            Set.contains v mainDeclaredVarNames &&
            not (Map.containsKey v ctx.Globals))
    let outerBoxAllocCode =
        varsCapturedByEscaping |> Set.toList |> List.collect (fun varName ->
            let boxPtrVar = fresh ctx ("__outerbox_" + varName)
            let boxAbsVar = fresh ctx ("__outerboxabs_" + varName)
            let newPtrVar = fresh ctx "__newboxptr"
            ctx.BoxedVars <- Map.add varName boxPtrVar ctx.BoxedVars
            [
                HL.Set(boxAbsVar, HL.AllocPtr)
                HL.Set(fresh ctx "_", HL.Store(W64, HL.Var boxAbsVar, HL.Const(SpecialValues.undefinedValue())))
                HL.Set(newPtrVar, HL.AllocPtrSet(HL.Op(IAdd W64, [HL.Var boxAbsVar; HL.Const 8L])))
                HL.Set(boxPtrVar, HL.Op(ISub W64, [HL.Var boxAbsVar; HL.HeapBase]))
            ])
    // Include box pointer variable names in DeclaredVars for lambda-lifted call sites
    for KeyValue(_, boxPtrVar) in ctx.BoxedVars do
        ctx.DeclaredVars <- Set.add boxPtrVar ctx.DeclaredVars

    // Two-phase closure creation for escaping top-level function declarations.
    // Phase 1: Pre-allocate closures for ALL escaping functions so forward references work.
    // Without this, if function A captures function B and A is declared before B,
    // A's capture of B would store 0 (uninitialized) because B's closure hasn't been allocated yet.
    let escapingFuncStmts =
        funcStmts |> List.choose (function
            | SFunction(origName, parameters, body) when Set.contains origName escaping ->
                let name =
                    match Map.tryFind origName ctx.FuncRenames with
                    | Some n -> n
                    | None -> origName
                // Compute captures for sizing the closure
                let paramSet = Set.ofList parameters
                let bodyFreeVars = freeVarsStmts body
                let nonEscapingKnown = Set.difference ctx.KnownFunctions ctx.EscapingFunctions
                let calledNonEsc = calledKnownFuncsStmts nonEscapingKnown body
                let transitiveVars =
                    calledNonEsc |> Set.fold (fun acc calledOrig ->
                        let renamedName =
                            match Map.tryFind calledOrig ctx.FuncRenames with
                            | Some n -> n
                            | None -> calledOrig
                        match Map.tryFind renamedName ctx.FunctionCaptures with
                        | Some caps -> Set.union acc (Set.ofList caps)
                        | None -> acc
                    ) Set.empty
                let bodyFreeVars = Set.union bodyFreeVars transitiveVars
                let bodyFreeVars = Set.difference bodyFreeVars (collectAllDeclaredNames body)
                let captured = computeCaptures bodyFreeVars None paramSet nonEscapingKnown ctx.DeclaredVars ctx.BoxedVars ctx.Globals
                ctx.PrecomputedCaptures <- Map.add origName captured ctx.PrecomputedCaptures
                // Pre-register parameter count so emitClosureSetFunc can set function.length
                let nonRestParams = parameters |> List.filter (fun p -> not (p.StartsWith("...")))
                ctx.FunctionParamCounts <- Map.add name (List.length nonRestParams) ctx.FunctionParamCounts
                Some (origName, name, captured)
            | _ -> None)
    let (funcPreAllocCode, preAllocMap) =
        escapingFuncStmts |> List.fold (fun (stmts, pmap) (origName, renamedName, captures) ->
            let closureTmp = fresh ctx ("preclos_" + origName)
            let (closureAlloc, allocStmts) = emitClosureAlloc ctx (List.length captures)
            let funcPtrStmts = emitClosureSetFunc ctx (HL.Var closureTmp) renamedName
            let code = allocStmts @ [HL.Set(closureTmp, closureAlloc)] @ funcPtrStmts @ [HL.Set(renamedName, HL.Var closureTmp)]
            (stmts @ code, Map.add origName closureTmp pmap)
        ) ([], Map.empty)
    ctx.PreAllocatedClosures <- preAllocMap

    // Compile function declarations (adds to ctx.Functions with lambda lifting)
    // For escaping functions, this returns closure allocation code that must run
    let funcInitCode = funcStmts |> List.map (compileStmt ctx)

    // Emit globalThis assignment for escaping top-level functions (script scope)
    // Suppressed during prelude compilation (same reason as topLevelVarNames)
    let escapingTopLevel =
        if suppressGlobalVarAssign then []
        else funcNames |> Set.filter (fun name -> Set.contains name escaping) |> Set.toList
    let globalSets =
        if escapingTopLevel.IsEmpty then []
        else
            let globalThisOff = NetRuntime.getGlobalThis()
            escapingTopLevel |> List.collect (fun name ->
                let (nameStr, namePre) = emitStringAlloc ctx name
                let tmp = fresh ctx "gs"
                namePre @ [HL.Set(tmp, HL.Builtin("obj_set_prop",
                    [HL.Const globalThisOff; nameStr; HL.Var name]))])

    // Collect top-level var names for globalThis assignment (script scope)
    // Only var declarations, not let/const (per spec)
    // When suppressGlobalVarAssign is true (prelude compilation), skip this
    // to avoid creating JIT shapes on globalThis that the F# registry can't find.
    let topLevelVarNames =
        if suppressGlobalVarAssign then Set.empty
        else
            mainStmts |> List.collect (function
                | SVar(name, _) -> [name]
                | SBlock(stmts) ->
                    stmts |> List.choose (function SVar(n, _) -> Some n | _ -> None)
                | _ -> [])
            |> Set.ofList

    // Compile main code - last expression becomes return value
    // For top-level var declarations, emit __obj_set_prop(globalThis, name, value)
    // inline right after the assignment
    let compileMainStmt stmt =
        let compiled = compileStmt ctx stmt
        // If this is a top-level var, append globalThis set
        match stmt with
        | SVar(name, _) when Set.contains name topLevelVarNames ->
            HL.seqList([compiled] @ emitGlobalVarSet ctx name)
        | SBlock(stmts) ->
            let varSets = stmts |> List.collect (function
                | SVar(n, _) when Set.contains n topLevelVarNames -> emitGlobalVarSet ctx n
                | _ -> [])
            if varSets.IsEmpty then compiled
            else HL.seqList([compiled] @ varSets)
        | _ -> compiled

    let compileMainStmts stmts =
        match List.rev stmts with
        | [] -> HL.seqList []
        | lastStmt :: restRev ->
            let rest = List.rev restRev
            let restCompiled = rest |> List.map compileMainStmt
            let lastCompiled =
                match lastStmt with
                | SExpr expr ->
                    let (e, pre) = compileExpr ctx expr
                    HL.seqList(pre @ [HL.Return [e]])
                | other -> compileMainStmt other
            HL.seqList(restCompiled @ [lastCompiled])

    // Set __this to globalThis for top-level 'this' references (e.g., IIFE .call(this))
    let globalThisInit = [HL.Set("__this", HL.Const(NetRuntime.getGlobalThis()))]

    // Prepend outer box allocation + function initialization (closure allocation) + globalSets to main body
    let mainBody = HL.seqList (globalThisInit @ outerBoxAllocCode @ funcPreAllocCode @ funcInitCode @ globalSets @ [compileMainStmts mainStmts])

    let funcs = List.rev ctx.Functions
    // Save FuncTable indices for post-JIT patching
    lastFuncTableIndices <- ctx.FuncTableIndices
    let mainWithFuncs =
        if List.isEmpty funcs then mainBody
        else HL.LetRec(funcs, mainBody)
    { HL.Main = mainWithFuncs }

/// Compile JS program (Stmt list) to HL.Expr (legacy, for simple expressions)
let compileProgram (program: Js.Lang.Ast.Program) : HL.Expr =
    let escaping = analyzeEscaping program
    let ctx = makeCtx escaping
    // Compile with last expression as return value
    let compileWithReturn stmts =
        match List.rev stmts with
        | [] -> HL.seqList []
        | lastStmt :: restRev ->
            let rest = List.rev restRev
            let restCompiled = rest |> List.map (compileStmt ctx)
            let lastCompiled =
                match lastStmt with
                | SExpr expr ->
                    let (e, pre) = compileExpr ctx expr
                    HL.seqList(pre @ [HL.Return [e]])
                | other -> compileStmt ctx other
            HL.seqList(restCompiled @ [lastCompiled])
    compileWithReturn program

/// Compile to expression (legacy API)
let compileToExpr (program: Js.Lang.Ast.Program) : HL.Expr =
    compileProgram program

/// Compile to full Module
let compileToModule (program: Js.Lang.Ast.Program) : HL.Module =
    compileProgramToIR program

/// Mangle variable names in a statement for module scoping
let private mangleStmtNames (idx: int) (stmt: Stmt) : Stmt =
    match stmt with
    | SFunction(name, ps, body) -> SFunction(sprintf "__m%d_%s" idx name, ps, body)
    | SAsyncFunction(name, ps, body) -> SAsyncFunction(sprintf "__m%d_%s" idx name, ps, body)
    | SGeneratorFunction(name, ps, body) -> SGeneratorFunction(sprintf "__m%d_%s" idx name, ps, body)
    | SVar(name, init) -> SVar(sprintf "__m%d_%s" idx name, init)
    | SLet(name, init) -> SLet(sprintf "__m%d_%s" idx name, init)
    | SConst(name, init) -> SConst(sprintf "__m%d_%s" idx name, init)
    | other -> other

/// Compile a module graph (from ModuleLoader) to a single HL.Module.
/// Strategy: desugar import/export at AST level, concatenate modules in topological order,
/// then compile as a single program. Import bindings become variable aliases.
let compileModuleGraph (modules: Js.Compile.ModuleLoader.ResolvedModule list) : HL.Module =
    // Build export variable name map: (modulePath, exportedName) -> internalVarName
    // To avoid collisions, prefix internal names with module index
    let moduleIndex = modules |> List.mapi (fun i m -> (m.Path, i)) |> Map.ofList

    let mangle (modIdx: int) (name: string) =
        if modIdx = modules.Length - 1 then name  // entry module: no mangling
        else sprintf "__m%d_%s" modIdx name

    // Build export resolution map: (modulePath, exportedName) -> mangled internal name
    let exportMap =
        modules |> List.collect (fun m ->
            let idx = moduleIndex.[m.Path]
            m.Exports |> Map.toList |> List.map (fun (exported, internalName) ->
                ((m.Path, exported), mangle idx internalName)))
        |> Map.ofList

    // Transform each module's AST: strip import/export, add import bindings, mangle names
    let allStmts =
        modules |> List.collect (fun m ->
            let idx = moduleIndex.[m.Path]
            let isEntry = idx = modules.Length - 1

            // Generate import binding statements
            let importBindings =
                m.Imports |> List.collect (fun (depPath, clause) ->
                    match clause with
                    | ImportNamed specs ->
                        specs |> List.map (fun (imported, local) ->
                            let resolvedName =
                                match Map.tryFind (depPath, imported) exportMap with
                                | Some n -> n
                                | None -> failwithf "Module '%s' does not export '%s'" depPath imported
                            let localName = if isEntry then local else mangle idx local
                            SVar(localName, Some (EVar resolvedName)))
                    | ImportDefault local ->
                        // Default export is resolved as the "default" key
                        let resolvedName =
                            match Map.tryFind (depPath, "default") exportMap with
                            | Some n -> n
                            | None -> failwithf "Module '%s' has no default export" depPath
                        let localName = if isEntry then local else mangle idx local
                        [SVar(localName, Some (EVar resolvedName))]
                    | ImportNamespace local ->
                        // Create an object with all exports as properties
                        let depMod = modules |> List.find (fun dm -> dm.Path = depPath)
                        let props =
                            depMod.Exports |> Map.toList |> List.map (fun (exported, _) ->
                                let resolvedName = Map.find (depPath, exported) exportMap
                                (PropName exported, EVar resolvedName))
                        let localName = if isEntry then local else mangle idx local
                        [SVar(localName, Some (EObject props))]
                    | ImportSideEffect -> [])

            // Transform module statements: strip import/export, mangle names
            let bodyStmts =
                m.Ast |> List.choose (fun stmt ->
                    match stmt with
                    | SImport _ -> None  // handled by importBindings above
                    | SExport(ExportDecl decl) ->
                        // Unwrap: export function foo() {} -> function foo() {}
                        // Mangle names for non-entry modules
                        if isEntry then Some decl
                        else Some (mangleStmtNames idx decl)
                    | SExport(ExportNames _) -> None  // re-export metadata, no codegen needed
                    | SExport(ExportFrom _) -> None    // re-export from other module
                    | SExport(ExportAllFrom _) -> None  // re-export all
                    | SExportDefault expr ->
                        // export default expr -> var __m{idx}_default = expr
                        let name = mangle idx "default"
                        Some (SVar(name, Some expr))
                    | other ->
                        if isEntry then Some other
                        else Some (mangleStmtNames idx other))

            importBindings @ bodyStmts)

    // Compile the concatenated program
    compileProgramToIR allStmts
