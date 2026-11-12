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
    | Neg | Pos | Not | TypeOf | BitNot | Void | Delete
    | PreInc | PreDec | PostInc | PostDec

/// Engine intrinsics the front end calls to implement language constructs.
///
/// An intrinsic is not a name: it is reached through a runtime-context slot
/// (compiler/QuoteLang/LangIntrinsicsRuntime.fs `Slot`, CoroutineLayout.ContextSlot)
/// that page code cannot read or replace. The parser builds `ECall(EIntrinsic i, args)`
/// where it used to build `Object.defineProperty(...)`, `fn.call(...)` and the like.
type Intrinsic =
    /// Not a function: `ECall(EIntrinsic CallWithThis, fn :: thisArg :: args)` is a call of
    /// `fn` with an explicit `this` (what `fn.call(thisArg, ...args)` was used for). The
    /// arguments may contain spreads.
    | CallWithThis
    /// classInherit(ctor, parent)
    | ClassInherit
    /// classDefineMembers(ctor, [kind, key, a, b, ...]) - groups of four, see
    /// LangIntrinsicsRuntime.MemberKind
    | ClassDefineMembers
    /// classCallCheck(this, ctor)
    | ClassCallCheck
    /// derivedConstructorCheck(superCalled)
    | DerivedConstructorCheck
    /// defineAccessor(obj, key, getter, setter) -> obj
    | DefineAccessor
    /// defineData(obj, key, value) -> obj
    | DefineData
    /// templateObject(cooked, raw) -> cooked
    | TemplateObject
    /// arrayRest(source, start) -> array
    | ArrayRest
    /// arrayAppend(target, items) -> target
    | ArrayAppend
    /// spreadAppend(target, iterable) -> target
    | SpreadAppend

/// The rest parameter of the constructor the compiler writes for a derived class that
/// has none (`constructor(...args) { super(...args) }`). A compiler-internal marker,
/// not a name: `%` cannot appear in an identifier. The HL tier, which has no rest
/// parameters, recognises this one function by it (JsIRToHL.lowerFuncDef).
let [<Literal>] ImplicitConstructorArguments = "%classArgs"

/// Property key for object literals
type PropKey = PropName of string | PropExpr of Expr | PropSpread | PropGetter of string | PropSetter of string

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
    | EArrowFunction of string list * Stmt list  // (params) => { body } — captures this from enclosing scope
    // Async/await
    | EAwait of Expr                     // await expr
    | EAsyncFunction of string option * string list * Stmt list  // async function name(params) { body }
    | EAsyncArrowFunction of string list * Stmt list  // async (params) => { body } — `this` is the enclosing scope's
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
    // Builtin call (only available in prelude via $ syntax)
    | EBuiltinCall of string * Expr list  // $name(args) → calls registered builtin
    // Private class field symbol reference (unique int ID per #field per class)
    | EPrivateSymbol of int
    // An engine intrinsic (never produced from source text; see `Intrinsic`)
    | EIntrinsic of Intrinsic

/// Statement AST
and Stmt =
    // Variable declarations
    | SVar of string * Expr option       // var x = expr; (function-scoped, hoisted)
    | SLet of string * Expr option       // let x = expr; (block-scoped)
    | SConst of string * Expr            // const x = expr; (block-scoped, immutable)
    // A parser-generated temporary, never a source-level declaration.
    | SSyntheticDecl of string * Expr
    // Expression statement
    | SExpr of Expr                      // expr;
    // Block
    | SBlock of Stmt list                // { stmts }
    // Non-scoping sequence (for destructuring desugaring — no block scope)
    | SSeq of Stmt list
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
    // With statement (dynamically scoped)
    | SWith of Expr * Stmt list          // with (expr) { body }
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
    | ForExisting of string // x (no declaration, existing variable)

/// Source type (script vs module)
type SourceType = Script | Module

/// Program is a list of statements
type Program = Stmt list

/// Function metadata the parser hands to the lowering without widening the function
/// AST nodes: directive-like string statements at the top level of a function body.
/// `JsAstToJsIR.lowerFuncDef` removes them and records them in the FuncDef; no later
/// stage sees them. (A page cannot write the leading U+0001 in a directive by accident,
/// and a forged one only changes that function's own `length` / toString text.)
module FunctionInfo =
    let private lengthPrefix = "\u0001fn-length "
    let private spanPrefix = "\u0001fn-span "

    /// `length`: the number of parameters before the first default or rest parameter.
    let lengthStmt (formalLength: int) : Stmt = SExpr(EString(lengthPrefix + string formalLength))

    /// Source span [startOffset, endOffset) in source `sourceId` (FuncTable.registerSource).
    let spanStmt (sourceId: int) (startOffset: int) (endOffset: int) : Stmt =
        SExpr(EString(spanPrefix + string sourceId + " " + string startOffset + " " + string endOffset))

    let private paramsEndText = "\u0001fn-params-end"

    /// End of the statements that bind the parameters (defaults, destructuring): what
    /// precedes it in the body runs when the function is CALLED, also for a generator.
    let paramsEndStmt : Stmt = SExpr(EString paramsEndText)

    let private isParamsEnd (stmt: Stmt) =
        match stmt with
        | SExpr(EString text) -> text = paramsEndText
        | _ -> false

    let private isInfo (stmt: Stmt) =
        match stmt with
        | SExpr(EString text) -> text.Length > 4 && text.[0] = '\u0001' && (text.StartsWith(lengthPrefix, System.StringComparison.Ordinal) || text.StartsWith(spanPrefix, System.StringComparison.Ordinal) || text = paramsEndText)
        | _ -> false

    /// How many statements of `extract`'s result body bind the parameters (0 when the
    /// function has no defaults or patterns).
    let parameterPrologueLength (body: Stmt list) : int =
        match List.tryFindIndex isParamsEnd body with
        | Some index -> body |> List.take index |> List.filter (isInfo >> not) |> List.length
        | None -> 0

    let private isSpan (stmt: Stmt) =
        match stmt with
        | SExpr(EString text) -> text.StartsWith(spanPrefix, System.StringComparison.Ordinal)
        | _ -> false

    /// Drop the span statements (a class constructor's member span gives way to the
    /// span of the whole class).
    let withoutSpan (body: Stmt list) : Stmt list =
        if List.exists isSpan body then List.filter (isSpan >> not) body else body

    /// (formalLength or -1, sourceId or -1, startOffset, endOffset, body without the
    /// info statements). The first statement of each kind wins.
    let extract (body: Stmt list) : int * int * int * int * Stmt list =
        if not (List.exists isInfo body) then (-1, -1, 0, 0, body)
        else
            let mutable formalLength = -1
            let mutable sourceId = -1
            let mutable startOffset = 0
            let mutable endOffset = 0
            for stmt in body do
                match stmt with
                | SExpr(EString text) when text.StartsWith(lengthPrefix, System.StringComparison.Ordinal) ->
                    if formalLength < 0 then
                        match System.Int32.TryParse(text.Substring lengthPrefix.Length) with
                        | true, n when n >= 0 -> formalLength <- n
                        | _ -> ()
                | SExpr(EString text) when text.StartsWith(spanPrefix, System.StringComparison.Ordinal) ->
                    if sourceId < 0 then
                        let parts = text.Substring(spanPrefix.Length).Split(' ')
                        if parts.Length = 3 then
                            match System.Int32.TryParse parts.[0], System.Int32.TryParse parts.[1], System.Int32.TryParse parts.[2] with
                            | (true, id), (true, s), (true, e) when id >= 0 && s >= 0 && e > s ->
                                sourceId <- id
                                startOffset <- s
                                endOffset <- e
                            | _ -> ()
                | _ -> ()
            (formalLength, sourceId, startOffset, endOffset, List.filter (isInfo >> not) body)

/// An elision in an array literal (`[a, , b]`): an expression that evaluates to
/// undefined wherever a stage does not know about it, and that the lowering of an array
/// literal turns into a hole (the index is absent). A destructuring pattern skips it.
module Elision =
    let private text = "\u0001elision"
    let expr : Expr = EUnary(Void, EString text)
    let isElision (e: Expr) =
        match e with
        | EUnary(Void, EString t) -> t = text
        | _ -> false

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
            let kVars = match k with PropExpr e -> exprFreeVars e | PropName _ | PropSpread | PropGetter _ | PropSetter _ -> Set.empty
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
        Set.difference bodyVars (Set.ofList ("arguments" :: cleanParams))
    | EArrowFunction(parameters, body) ->
        let bodyVars = body |> List.collect stmtFreeVars |> Set.ofList
        let cleanParams = parameters |> List.map (fun p -> if p.StartsWith("...") then p.Substring(3) else p)
        Set.difference bodyVars (Set.ofList cleanParams)  // no "arguments" exclusion for arrows
    | EAwait expr -> exprFreeVars expr
    | EAsyncFunction(_, parameters, body) ->
        let bodyVars = body |> List.collect stmtFreeVars |> Set.ofList
        let cleanParams = parameters |> List.map (fun p -> if p.StartsWith("...") then p.Substring(3) else p)
        Set.difference bodyVars (Set.ofList ("arguments" :: cleanParams))
    | EAsyncArrowFunction(parameters, body) ->
        // An async arrow has no `arguments` of its own: it is the enclosing function's.
        let bodyVars = body |> List.collect stmtFreeVars |> Set.ofList
        let cleanParams = parameters |> List.map (fun p -> if p.StartsWith("...") then p.Substring(3) else p)
        Set.difference bodyVars (Set.ofList cleanParams)
    | EYield expr -> exprFreeVars expr
    | EYieldStar expr -> exprFreeVars expr
    | EGeneratorFunction(_, parameters, body) ->
        let bodyVars = body |> List.collect stmtFreeVars |> Set.ofList
        let cleanParams = parameters |> List.map (fun p -> if p.StartsWith("...") then p.Substring(3) else p)
        Set.difference bodyVars (Set.ofList ("arguments" :: cleanParams))
    | ETemplateLiteral(_, exprs) ->
        exprs |> List.map exprFreeVars |> List.fold Set.union Set.empty
    | ESpread e -> exprFreeVars e
    | EComma exprs -> exprs |> List.map exprFreeVars |> List.fold Set.union Set.empty
    | ERegex _ -> Set.empty
    | EBuiltinCall(_, args) -> args |> List.map exprFreeVars |> List.fold Set.union Set.empty
    | EPrivateSymbol _ -> Set.empty
    | EIntrinsic _ -> Set.empty

and stmtFreeVars (stmt: Stmt) : string list =
    match stmt with
    | SVar(name, Some expr) -> Set.remove name (exprFreeVars expr) |> Set.toList
    | SVar(_, None) -> []
    | SLet(name, Some expr) -> Set.remove name (exprFreeVars expr) |> Set.toList
    | SLet(_, None) -> []
    | SConst(name, expr) -> Set.remove name (exprFreeVars expr) |> Set.toList
    | SSyntheticDecl(name, expr) -> Set.remove name (exprFreeVars expr) |> Set.toList
    | SExpr e -> exprFreeVars e |> Set.toList
    | SBlock stmts -> stmts |> List.collect stmtFreeVars
    // SSeq is a non-scoping statement list wrapper used by desugaring passes.
    | SSeq stmts -> stmts |> List.collect stmtFreeVars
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
        let varName = match varDecl with ForVar n | ForLet n | ForConst n | ForExisting n -> n
        let objVars = exprFreeVars obj
        let bodyVars = stmtFreeVars body |> Set.ofList |> Set.remove varName
        Set.union objVars bodyVars |> Set.toList
    | SForOf(varDecl, iterable, body) ->
        let varName = match varDecl with ForVar n | ForLet n | ForConst n | ForExisting n -> n
        let iterVars = exprFreeVars iterable
        let bodyVars = stmtFreeVars body |> Set.ofList |> Set.remove varName
        Set.union iterVars bodyVars |> Set.toList
    | SFunction(name, parameters, body) ->
        let bodyVars = body |> List.collect stmtFreeVars |> Set.ofList
        // Strip "..." prefix from rest params for free var analysis
        let cleanParams = parameters |> List.map (fun p -> if p.StartsWith("...") then p.Substring(3) else p)
        Set.difference bodyVars (Set.ofList ("arguments" :: name :: cleanParams)) |> Set.toList
    | SAsyncFunction(name, parameters, body) ->
        let bodyVars = body |> List.collect stmtFreeVars |> Set.ofList
        Set.difference bodyVars (Set.ofList ("arguments" :: name :: parameters)) |> Set.toList
    | SGeneratorFunction(name, parameters, body) ->
        let bodyVars = body |> List.collect stmtFreeVars |> Set.ofList
        let cleanParams = parameters |> List.map (fun p -> if p.StartsWith("...") then p.Substring(3) else p)
        Set.difference bodyVars (Set.ofList ("arguments" :: name :: cleanParams)) |> Set.toList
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
    | SWith(expr, body) ->
        let exprVars = exprFreeVars expr
        let bodyVars = body |> List.collect stmtFreeVars |> Set.ofList
        Set.union exprVars bodyVars |> Set.toList
    | SImport _ -> []  // imports introduce bindings, no free vars
    | SExport(ExportNames _) -> []
    | SExport(ExportDecl s) -> stmtFreeVars s
    | SExport(ExportFrom _) -> []
    | SExport(ExportAllFrom _) -> []
    | SExportDefault e -> exprFreeVars e |> Set.toList

/// Rewrite $name calls to EBuiltinCall nodes (prelude-only AST pass)
/// Converts ECall(EVar "$name", args) → EBuiltinCall("name", args)
let private isCompatibilityBuiltinName (name: string) =
    // Compatibility prelude path: __arr_alloc, __promise_create, etc.
    // Keep compatibility for lowercase snake-case names only and avoid
    // rewriting arbitrary helper identifiers such as __bridgeFoo.
    if name.Length <= 2 then false
    else
        let mutable ok = true
        let mutable i = 2
        while ok && i < name.Length do
            let c = name.[i]
            if not ((c >= 'a' && c <= 'z') || (c >= '0' && c <= '9') || c = '_') then
                ok <- false
            i <- i + 1
        ok

let rec private rewriteExpr (expr: Expr) : Expr =
    match expr with
    | ECall(EVar name, args) when name.Length > 1 && name.[0] = '$' ->
        EBuiltinCall(name.Substring(1), args |> List.map rewriteExpr)
    | ECall(EVar name, args) when name.Length > 2 && name.[0] = '_' && name.[1] = '_' && isCompatibilityBuiltinName name ->
        EBuiltinCall(name.Substring(2), args |> List.map rewriteExpr)
    | ECall(fn, args) -> ECall(rewriteExpr fn, args |> List.map rewriteExpr)
    | ENew(ctor, args) -> ENew(rewriteExpr ctor, args |> List.map rewriteExpr)
    | EBinary(op, a, b) -> EBinary(op, rewriteExpr a, rewriteExpr b)
    | EUnary(op, e) -> EUnary(op, rewriteExpr e)
    | EProperty(obj, name) -> EProperty(rewriteExpr obj, name)
    | EIndex(obj, idx) -> EIndex(rewriteExpr obj, rewriteExpr idx)
    | EObject props -> EObject(props |> List.map (fun (k, v) ->
        let k' = match k with PropExpr e -> PropExpr(rewriteExpr e) | other -> other
        (k', rewriteExpr v)))
    | EArray items -> EArray(items |> List.map rewriteExpr)
    | EAssign(lhs, rhs) -> EAssign(rewriteExpr lhs, rewriteExpr rhs)
    | ECompoundAssign(op, lhs, rhs) -> ECompoundAssign(op, rewriteExpr lhs, rewriteExpr rhs)
    | ETernary(c, t, f) -> ETernary(rewriteExpr c, rewriteExpr t, rewriteExpr f)
    | EFunction(name, parms, body) -> EFunction(name, parms, body |> List.map rewriteStmt)
    | EArrowFunction(parms, body) -> EArrowFunction(parms, body |> List.map rewriteStmt)
    | EAsyncFunction(name, parms, body) -> EAsyncFunction(name, parms, body |> List.map rewriteStmt)
    | EAsyncArrowFunction(parms, body) -> EAsyncArrowFunction(parms, body |> List.map rewriteStmt)
    | EGeneratorFunction(name, parms, body) -> EGeneratorFunction(name, parms, body |> List.map rewriteStmt)
    | EAwait e -> EAwait(rewriteExpr e)
    | EYield e -> EYield(rewriteExpr e)
    | EYieldStar e -> EYieldStar(rewriteExpr e)
    | ETemplateLiteral(parts, exprs) -> ETemplateLiteral(parts, exprs |> List.map rewriteExpr)
    | ESpread e -> ESpread(rewriteExpr e)
    | EComma exprs -> EComma(exprs |> List.map rewriteExpr)
    | EBuiltinCall(name, args) -> EBuiltinCall(name, args |> List.map rewriteExpr)
    | ENumber _ | EString _ | EBool _ | ENull | EUndefined | EThis | EVar _ | ERegex _ | EPrivateSymbol _ | EIntrinsic _ -> expr

and private rewriteStmt (stmt: Stmt) : Stmt =
    match stmt with
    | SVar(name, Some e) -> SVar(name, Some(rewriteExpr e))
    | SLet(name, Some e) -> SLet(name, Some(rewriteExpr e))
    | SConst(name, e) -> SConst(name, rewriteExpr e)
    | SSyntheticDecl(name, e) -> SSyntheticDecl(name, rewriteExpr e)
    | SExpr e -> SExpr(rewriteExpr e)
    | SBlock stmts -> SBlock(stmts |> List.map rewriteStmt)
    | SSeq stmts -> SSeq(stmts |> List.map rewriteStmt)
    | SIf(cond, t, e) -> SIf(rewriteExpr cond, rewriteStmt t, e |> Option.map rewriteStmt)
    | SWhile(cond, body) -> SWhile(rewriteExpr cond, rewriteStmt body)
    | SDoWhile(body, cond) -> SDoWhile(rewriteStmt body, rewriteExpr cond)
    | SFor(init, cond, incr, body) ->
        SFor(init |> Option.map rewriteStmt, cond |> Option.map rewriteExpr, incr |> Option.map rewriteExpr, rewriteStmt body)
    | SForIn(v, obj, body) -> SForIn(v, rewriteExpr obj, rewriteStmt body)
    | SForOf(v, iter, body) -> SForOf(v, rewriteExpr iter, rewriteStmt body)
    | SFunction(name, parms, body) -> SFunction(name, parms, body |> List.map rewriteStmt)
    | SAsyncFunction(name, parms, body) -> SAsyncFunction(name, parms, body |> List.map rewriteStmt)
    | SGeneratorFunction(name, parms, body) -> SGeneratorFunction(name, parms, body |> List.map rewriteStmt)
    | SReturn(Some e) -> SReturn(Some(rewriteExpr e))
    | SThrow e -> SThrow(rewriteExpr e)
    | SLabel(lbl, s) -> SLabel(lbl, rewriteStmt s)
    | STry(body, exn, catch, fin) ->
        STry(body |> List.map rewriteStmt, exn, catch |> List.map rewriteStmt, fin |> Option.map (List.map rewriteStmt))
    | SSwitch(e, cases) ->
        SSwitch(rewriteExpr e, cases |> List.map (fun c ->
            { Test = c.Test |> Option.map rewriteExpr; Body = c.Body |> List.map rewriteStmt }))
    | SWith(e, body) -> SWith(rewriteExpr e, body |> List.map rewriteStmt)
    | SExport(ExportDecl s) -> SExport(ExportDecl(rewriteStmt s))
    | SExportDefault e -> SExportDefault(rewriteExpr e)
    | other -> other

/// Rewrite a program's $name(...) calls into EBuiltinCall nodes (for prelude compilation)
let rewriteBuiltins (program: Program) : Program =
    program |> List.map rewriteStmt

// ============================================================================
// With Statement Desugaring
// ============================================================================

/// Collect all names declared directly in a statement list (var, let, const, function).
/// These are local bindings and should NOT be rewritten by with-desugaring.
let private collectDeclaredNamesInBody (stmts: Stmt list) : Set<string> =
    let names = ResizeArray<string>()
    let rec walkStmt s =
        match s with
        | SVar(name, _) | SLet(name, _) | SConst(name, _) | SSyntheticDecl(name, _) -> names.Add(name)
        | SFunction(name, _, _) | SAsyncFunction(name, _, _) | SGeneratorFunction(name, _, _) -> names.Add(name)
        | SBlock stmts | SSeq stmts -> stmts |> List.iter walkStmt
        | SIf(_, t, e) -> walkStmt t; e |> Option.iter walkStmt
        | SWhile(_, body) | SDoWhile(body, _) -> walkStmt body
        | SFor(init, _, _, body) -> init |> Option.iter walkStmt; walkStmt body
        | SForIn(v, _, body) | SForOf(v, _, body) ->
            (match v with ForVar n | ForLet n | ForConst n -> names.Add(n) | ForExisting _ -> ())
            walkStmt body
        | STry(tb, ev, cb, fb) ->
            tb |> List.iter walkStmt; names.Add(ev); cb |> List.iter walkStmt
            fb |> Option.iter (List.iter walkStmt)
        | SSwitch(_, cases) -> cases |> List.iter (fun c -> c.Body |> List.iter walkStmt)
        | SLabel(_, inner) -> walkStmt inner
        | _ -> ()
    stmts |> List.iter walkStmt
    Set.ofSeq names

/// Desugar with(obj) { body } at the AST level.
/// Rewrites EVar "x" → ("x" in __with ? __with.x : x) for free references in body.
/// Assignments EAssign(EVar "x", rhs) → ("x" in __with ? (__with.x = rhs) : (x = rhs)).
/// Function/arrow parameters and local declarations shadow the with scope.
/// `enclosingScope` contains names from enclosing scopes (parameters, vars) that should not be rewritten.
let desugarWithBody (withVarName: string) (enclosingScope: Set<string>) (body: Stmt list) : Stmt list =
    let topDeclared = Set.union enclosingScope (collectDeclaredNamesInBody body)
    let withObj = EVar withVarName

    /// Collect parameter names from a param list (stripping rest '...' prefix and destructuring)
    let collectParamNames (parms: string list) =
        parms |> List.map (fun p -> if p.StartsWith("...") then p.Substring(3) else p)
              |> Set.ofList

    /// Collect names declared in a function body (var/let/const/function names)
    let collectBodyDeclared (stmts: Stmt list) =
        collectDeclaredNamesInBody stmts

    let rec rExpr (excluded: Set<string>) (expr: Expr) : Expr =
        let shouldRewrite name =
            name <> withVarName && not (Set.contains name excluded)
        match expr with
        | EVar name when shouldRewrite name ->
            ETernary(
                EBinary(In, EString name, withObj),
                EProperty(withObj, name),
                EVar name)
        | EUnary(Delete, EVar name) when shouldRewrite name ->
            ETernary(
                EBinary(In, EString name, withObj),
                EUnary(Delete, EProperty(withObj, name)),
                EUnary(Delete, EVar name))
        | EAssign(EVar name, rhs) when shouldRewrite name ->
            let rhs' = rExpr excluded rhs
            ETernary(
                EBinary(In, EString name, withObj),
                EAssign(EProperty(withObj, name), rhs'),
                EAssign(EVar name, rhs'))
        | ECompoundAssign(op, EVar name, rhs) when shouldRewrite name ->
            let rhs' = rExpr excluded rhs
            ETernary(
                EBinary(In, EString name, withObj),
                ECompoundAssign(op, EProperty(withObj, name), rhs'),
                ECompoundAssign(op, EVar name, rhs'))
        // Method calls: preserve this binding — greet() → (in obj ? obj.greet() : greet())
        | ECall(EVar name, args) when shouldRewrite name ->
            let args' = args |> List.map (rExpr excluded)
            ETernary(
                EBinary(In, EString name, withObj),
                ECall(EProperty(withObj, name), args'),
                ECall(EVar name, args'))
        | ECall(fn, args) -> ECall(rExpr excluded fn, args |> List.map (rExpr excluded))
        | ENew(ctor, args) -> ENew(rExpr excluded ctor, args |> List.map (rExpr excluded))
        | EBinary(op, a, b) -> EBinary(op, rExpr excluded a, rExpr excluded b)
        | EUnary(op, e) -> EUnary(op, rExpr excluded e)
        | EProperty(obj, name) -> EProperty(rExpr excluded obj, name)
        | EIndex(obj, idx) -> EIndex(rExpr excluded obj, rExpr excluded idx)
        | EObject props -> EObject(props |> List.map (fun (k, v) ->
            let k' = match k with PropExpr e -> PropExpr(rExpr excluded e) | other -> other
            (k', rExpr excluded v)))
        | EArray items -> EArray(items |> List.map (rExpr excluded))
        | EAssign(lhs, rhs) -> EAssign(rExpr excluded lhs, rExpr excluded rhs)
        | ECompoundAssign(op, lhs, rhs) -> ECompoundAssign(op, rExpr excluded lhs, rExpr excluded rhs)
        | ETernary(c, t, f) -> ETernary(rExpr excluded c, rExpr excluded t, rExpr excluded f)
        | EFunction(name, parms, body) ->
            let innerExcl = Set.union excluded (collectParamNames parms)
            let innerExcl = match name with Some n -> Set.add n innerExcl | None -> innerExcl
            let innerExcl = Set.union innerExcl (collectBodyDeclared body)
            EFunction(name, parms, body |> List.map (rStmt innerExcl))
        | EArrowFunction(parms, body) ->
            let innerExcl = Set.union excluded (collectParamNames parms)
            let innerExcl = Set.union innerExcl (collectBodyDeclared body)
            EArrowFunction(parms, body |> List.map (rStmt innerExcl))
        | EAsyncFunction(name, parms, body) ->
            let innerExcl = Set.union excluded (collectParamNames parms)
            let innerExcl = match name with Some n -> Set.add n innerExcl | None -> innerExcl
            let innerExcl = Set.union innerExcl (collectBodyDeclared body)
            EAsyncFunction(name, parms, body |> List.map (rStmt innerExcl))
        | EAsyncArrowFunction(parms, body) ->
            let innerExcl = Set.union excluded (collectParamNames parms)
            let innerExcl = Set.union innerExcl (collectBodyDeclared body)
            EAsyncArrowFunction(parms, body |> List.map (rStmt innerExcl))
        | EGeneratorFunction(name, parms, body) ->
            let innerExcl = Set.union excluded (collectParamNames parms)
            let innerExcl = match name with Some n -> Set.add n innerExcl | None -> innerExcl
            let innerExcl = Set.union innerExcl (collectBodyDeclared body)
            EGeneratorFunction(name, parms, body |> List.map (rStmt innerExcl))
        | EAwait e -> EAwait(rExpr excluded e)
        | EYield e -> EYield(rExpr excluded e)
        | EYieldStar e -> EYieldStar(rExpr excluded e)
        | ETemplateLiteral(parts, exprs) -> ETemplateLiteral(parts, exprs |> List.map (rExpr excluded))
        | ESpread e -> ESpread(rExpr excluded e)
        | EComma exprs -> EComma(exprs |> List.map (rExpr excluded))
        | EBuiltinCall(name, args) -> EBuiltinCall(name, args |> List.map (rExpr excluded))
        | other -> other  // ENumber, EString, EBool, ENull, EUndefined, EThis, ERegex

    and rStmt (excluded: Set<string>) (stmt: Stmt) : Stmt =
        match stmt with
        | SExpr e -> SExpr(rExpr excluded e)
        | SVar(name, init) -> SVar(name, init |> Option.map (rExpr excluded))
        | SLet(name, init) -> SLet(name, init |> Option.map (rExpr excluded))
        | SConst(name, init) -> SConst(name, rExpr excluded init)
        | SSyntheticDecl(name, init) -> SSyntheticDecl(name, rExpr excluded init)
        | SReturn(Some e) -> SReturn(Some(rExpr excluded e))
        | SBlock stmts -> SBlock(stmts |> List.map (rStmt excluded))
        | SSeq stmts -> SSeq(stmts |> List.map (rStmt excluded))
        | SIf(cond, t, e) -> SIf(rExpr excluded cond, rStmt excluded t, e |> Option.map (rStmt excluded))
        | SWhile(cond, body) -> SWhile(rExpr excluded cond, rStmt excluded body)
        | SDoWhile(body, cond) -> SDoWhile(rStmt excluded body, rExpr excluded cond)
        | SFor(init, cond, incr, body) ->
            SFor(init |> Option.map (rStmt excluded), cond |> Option.map (rExpr excluded), incr |> Option.map (rExpr excluded), rStmt excluded body)
        | SForIn(v, obj, body) -> SForIn(v, rExpr excluded obj, rStmt excluded body)
        | SForOf(v, iter, body) -> SForOf(v, rExpr excluded iter, rStmt excluded body)
        | SFunction(name, parms, body) ->
            let innerExcl = Set.union excluded (collectParamNames parms)
            let innerExcl = Set.add name innerExcl
            let innerExcl = Set.union innerExcl (collectBodyDeclared body)
            SFunction(name, parms, body |> List.map (rStmt innerExcl))
        | SAsyncFunction(name, parms, body) ->
            let innerExcl = Set.union excluded (collectParamNames parms)
            let innerExcl = Set.add name innerExcl
            let innerExcl = Set.union innerExcl (collectBodyDeclared body)
            SAsyncFunction(name, parms, body |> List.map (rStmt innerExcl))
        | SGeneratorFunction(name, parms, body) ->
            let innerExcl = Set.union excluded (collectParamNames parms)
            let innerExcl = Set.add name innerExcl
            let innerExcl = Set.union innerExcl (collectBodyDeclared body)
            SGeneratorFunction(name, parms, body |> List.map (rStmt innerExcl))
        | SThrow e -> SThrow(rExpr excluded e)
        | STry(tb, ev, cb, fb) ->
            let catchExcl = Set.add ev excluded
            STry(tb |> List.map (rStmt excluded), ev, cb |> List.map (rStmt catchExcl), fb |> Option.map (List.map (rStmt excluded)))
        | SSwitch(expr, cases) ->
            SSwitch(rExpr excluded expr, cases |> List.map (fun c ->
                { Test = c.Test |> Option.map (rExpr excluded); Body = c.Body |> List.map (rStmt excluded) }))
        | SLabel(lbl, s) -> SLabel(lbl, rStmt excluded s)
        | SWith(e, b) -> SWith(rExpr excluded e, b |> List.map (rStmt excluded))
        | other -> other

    body |> List.map (rStmt topDeclared)

/// Classify a program as Script or Module based on presence of import/export
let classifySource (program: Program) : SourceType =
    let hasModule =
        program |> List.exists (fun s ->
            match s with
            | SImport _ | SExport _ | SExportDefault _ -> true
            | _ -> false)
    if hasModule then Module else Script
