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
    /// Not produced by the parser: the JsIR's ToNumeric, the old value of a postfix update
    /// (a BigInt stays a BigInt). In the JsIR, `EUnary(PreInc, v)` / `EUnary(PreDec, v)` are
    /// values, not stores: ToNumeric(v) plus or minus one of its own type
    /// (JsAstToJsIR lowers every update to a read, this value and a write).
    | ToNumeric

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
    /// Not a function: `ECall(EIntrinsic NamedEvaluation, [EString name; definition])` is
    /// `definition`, an anonymous function or class definition, evaluated as bound to
    /// `name` (it gets that `name`): a destructuring default (`{ f = function () {} }`).
    | NamedEvaluation
    /// A syntactically direct eval candidate, not a call of a statically known
    /// function. The lowered call compares the resolved value to the realm's eval.
    | DirectEval
    /// classInherit(ctor, parent)
    | ClassInherit
    /// classDefineMembers(ctor, [kind, key, a, b, ...]) - groups of four, see
    /// LangIntrinsicsRuntime.MemberKind
    | ClassDefineMembers
    /// TypeError for an ordinary call of a class constructor.
    | ClassCallError
    /// superConstructor(parent) -> the parent's construction entry.
    | SuperConstructor
    /// derivedConstructorCheck(superCalled)
    | DerivedConstructorCheck
    /// derivedConstructorReturn(value, thisValue, superCalled) -> what `return value`
    /// in a derived constructor returns: value when it is an object; thisValue when it
    /// is undefined (ReferenceError unless super(...) ran); a TypeError otherwise
    | DerivedConstructorReturn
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
    /// Private names (`#x`). A private member lives in the object's hidden storage
    /// (slot `PrivateNames.slotBase + id`), never among its properties: no key a page can
    /// write reaches it and nothing that enumerates or reflects sees it. These are
    /// entries of the realm-intrinsics array, not runtime-context slots (JsAstToJsIR).
    /// privateGet(obj, id) -> value; TypeError when obj has no such member
    | PrivateGet
    /// privateSet(obj, id, value) -> value; TypeError when obj has no such member
    | PrivateSet
    /// privateDefine(obj, id, value) -> undefined; a field or method; TypeError when obj
    /// already has it
    | PrivateDefine
    /// privateDefineAccessor(obj, id, getter, setter) -> undefined; `get #x` / `set #x`
    | PrivateDefineAccessor
    /// privateHas(obj, id) -> boolean; `#x in obj`, TypeError when obj is not an object
    | PrivateHas
    /// privateNameAlloc() -> a fresh private-name id (a number never handed out before in
    /// this realm). Each evaluation of a class body allocates one per private name it
    /// declares and binds it to `privateNameBinding n`; every `#x` of the body reads
    /// that binding, so two evaluations of a class (or classes of two scripts whose
    /// parser numbers coincide) never share a private name.
    | PrivateNameAlloc
    /// copyDataProperties(target, source) -> target; object spread `{...source}`:
    /// source's own enumerable properties are defined on target, never set through
    /// its prototype chain. A realm-intrinsics array entry.
    | CopyDataProperties
    /// objectLiteralProto(target, value) -> target; an object literal's `__proto__: value`
    /// (B.3.1): an object or null becomes target's [[Prototype]], anything else is
    /// ignored. A realm-intrinsics array entry.
    | ObjectLiteralProto
    /// strictFailure(this = reason, key, obj): throws the TypeError of a strict-mode
    /// assignment or delete the object refused. A realm-intrinsics array entry.
    | StrictFailure
    /// Array destructuring steps its source's iterator one element at a time
    /// (ForOfRuntime). destructOpen(source) -> the source itself when it is an array
    /// whose iteration cannot be observed (the pattern indexes it), otherwise an
    /// iterator record; TypeError when the source is not iterable.
    | DestructOpen
    /// destructStep(record, index) -> the next value, undefined once the iterator is done
    /// (`next` is not called again)
    | DestructStep
    /// destructRest(record, index) -> a new array of the remaining values
    | DestructRest
    /// destructClose(record, isThrow) -> undefined; IteratorClose of a record that is not
    /// done (quietly for a throw completion); nothing for an array or undefined
    | DestructClose
    /// Async iterator record operations used by for-await-of.
    | ForAwaitOpen
    | ForAwaitNext
    | ForAwaitReturn
    | ForAwaitResult
    /// copyDataExcluding(target, source, excludedKeys) -> target; CopyDataProperties: the
    /// source's own enumerable properties except the excluded keys, each read once, in
    /// key order. RequireObjectCoercible(source) first; an undefined target only checks.
    | CopyDataExcluding
    /// withHasBinding(obj, name) -> boolean; HasBinding of the object environment record of
    /// `with (obj)`: HasProperty, unless obj[@@unscopables][name] is truthy. A
    /// realm-intrinsics array entry.
    | WithHasBinding
    /// tdzError(name) -> never returns; ReferenceError "Cannot access 'name' before
    /// initialization" (a `let` / `const` used before its declaration ran). A
    /// realm-intrinsics array entry.
    | TdzError
    /// makeArguments(array, callee, strict) -> undefined; turns the arguments array of a
    /// function (its `...arguments` rest parameter) into its Arguments object in place:
    /// [[Prototype]] %Object.prototype%, `[object Arguments]`, not an Array, own
    /// `callee` (the function; for a strict function an accessor that throws) and own
    /// @@iterator %Array.prototype.values%. A realm-intrinsics array entry.
    | MakeArguments
    /// Dynamic import(specifier, sourceId); the source identifies its lexically enclosing script.
    | DynamicImport
    /// Evaluate a module body once per URL in this realm, returning its namespace.
    | EvaluateModule
    /// getNewTarget(thisValue) -> new.target if constructed via js_construct_apply, else undefined.
    | NewTarget

/// The binding of the function object being called (FuncDef.CalleeBinding): the
/// `callee` the parser passes to makeArguments. A compiler-internal marker, not a
/// name: `%` cannot appear in an identifier.
let [<Literal>] CalleeBindingName = "%callee"

/// The rest parameter of the constructor the compiler writes for a derived class that
/// has none (`constructor(...args) { super(...args) }`). A compiler-internal marker,
/// not a name: `%` cannot appear in an identifier.
let [<Literal>] ImplicitConstructorArguments = "%classArgs"

/// The one parameter of the function a class expression without a name is wrapped in
/// (`(%className) => { ...class body...; return C }`): the class's `name`, "" unless the
/// expression is bound to a name (NamedEvaluation: `const C = class {}`), which
/// JsAstToJsIR puts in the call's argument. A compiler-internal marker, not a name.
let [<Literal>] ClassExpressionName = "%className"

/// The compiler-generated binding that holds the runtime id of the private name the
/// parser numbered `n` (`EPrivateSymbol n`), declared by the class body (see
/// Intrinsic.PrivateNameAlloc). `%` cannot appear in an identifier.
let privateNameBinding (n: int) = sprintf "%%%%private_%d" n

[<RequireQualifiedAccess>]
type ModuleImportTarget =
    | Prop of modVar: string * prop: string
    | Namespace of modVar: string

/// A body validated by the statement/expression grammar. Offsets are absolute
/// UTF-16 indices, including the braces of a braced body. A child is keyed by
/// its opening token, not by its position in a subsequently rebuilt syntax tree.
type DeferredBody = {
    Source: string
    Tokens: Js.Lang.Lexer.TokenInfo[]
    StartToken: int
    EndToken: int
    Start: int
    Finish: int
    StartLine: int
    StartColumn: int
    /// Lexer cursor at the first token following the completed production.
    ResumeOffset: int
    ResumeLine: int
    ResumeColumn: int
    EndsDivisionContext: bool
    References: string list
    Assigned: string list
    HasPatternAssign: bool
    VarNames: string list
    LexicalNames: string list
    IsExpression: bool
    IsStrict: bool
    /// Dynamic lookup is needed by this body or a descendant (direct eval or with).
    HasDirectEval: bool
    UsesArguments: bool
    UsesThis: bool
    HasAwait: bool
    /// The class home of a body inside a class member that uses `super` or (in a derived
    /// constructor) `this`: (home name, static member, derived constructor). The last is
    /// 0 outside a derived constructor, 1 for an arrow function in one (`this` is the
    /// constructor's rebindable `%this`) and 2 for the derived constructor's own body
    /// (its `return` statements are rewritten too).
    SuperHome: (string * bool * int) option
    SourceId: int
    ModuleUrl: string voption
    PrivateStart: int
    PrivateFinish: int
    PrivateNames: Map<string,int>
    PrivateScopes: Map<string,int> list
    Children: DeferredBody list
    ModuleImports: Map<string, ModuleImportTarget> option
}
/// Property key for object literals
/// PropProto: `__proto__: value` (identifier or string key, not computed, shorthand or
/// method), which sets the literal's [[Prototype]] instead of defining a property.
/// PropComputedAccessor: `get [key]() {}` (getter true) / `set [key](v) {}`.
type PropKey =
    | PropName of string | PropExpr of Expr | PropSpread | PropGetter of string | PropSetter of string | PropProto
    | PropComputedAccessor of getter: bool * key: Expr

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
    | EAsyncGeneratorFunction of string option * string list * Stmt list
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
    // Compiler temporaries (never produced from source text): the expression, with these
    // names declared as locals of the function that evaluates it. A lowering that needs
    // scratch bindings inside an expression (destructuring assignment) uses them instead
    // of an invoked closure, so an `await` or `yield` in the expression belongs to that
    // function. The names are synthetic (`isSyntheticName`).
    | ETemps of string list * Expr

/// Statement AST
and Stmt =
    // Variable declarations
    | SVar of string * Expr option       // var x = expr; (function-scoped, hoisted)
    | SLet of string * Expr option       // let x = expr; (block-scoped)
    | SConst of string * Expr            // const x = expr; (block-scoped, immutable)
    // A parser-generated temporary, never a source-level declaration.
    | SSyntheticDecl of string * Expr
    /// The actual raw Use Strict Directive in a directive prologue.
    | SUseStrict
    // Expression statement
    | SExpr of Expr                      // expr;
    // Block
    | SBlock of Stmt list                // { stmts }
    // Non-scoping sequence (for destructuring desugaring — no block scope)
    | SSeq of Stmt list
    // The steps of an array destructuring (never from source text), non-scoping like SSeq:
    // their declarations belong to the enclosing block. When they complete abruptly, each
    // iterator record the named temporaries hold (Intrinsic.DestructOpen results) is
    // closed, last first (Intrinsic.DestructClose: quietly for a throw).
    | SIteratorGuard of Stmt list * string list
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
    | SAsyncGeneratorFunction of string * string list * Stmt list
    // Return
    | SReturn of Expr option             // return [expr];
    | SDeferredBody of DeferredBody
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

/// Where a statement starts: its source (FuncTable.registerSource), line and column (from 1).
[<AllowNullLiteral; Sealed>]
type SourcePosition(sourceId: int, line: int, column: int) =
    member _.SourceId = sourceId
    member _.Line = line
    member _.Column = column

/// The source positions of statements, kept beside the syntax trees (the parser records
/// those of the AST, the lowering copies them to the statements it makes, a tier reads
/// them as it compiles): the trees keep their shape, and a statement without a position
/// is compiled the same. Keyed by the statement object.
module StatementPositions =
    let private table = System.Runtime.CompilerServices.ConditionalWeakTable<obj, SourcePosition>()
    let record (stmt: obj) (position: SourcePosition) =
        if not (isNull position) then table.AddOrUpdate(stmt, position)
    /// The position recorded for `stmt`, or null.
    let tryFind (stmt: obj) : SourcePosition =
        match table.TryGetValue stmt with
        | true, position -> position
        | false, _ -> null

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

    let private methodText = "\u0001fn-method"

    /// The function is a method (object literal or class member, accessor included):
    /// not a constructor, so it has no own `prototype`, `arguments` or `caller`.
    let methodStmt : Stmt = SExpr(EString methodText)

    /// Whether `body` (before `extract`) holds the method statement.
    let isMethod (body: Stmt list) =
        body |> List.exists (function SExpr(EString text) -> text = methodText | _ -> false)

    /// End of the statements that bind the parameters (defaults, destructuring): what
    /// precedes it in the body runs when the function is CALLED, also for a generator.
    let paramsEndStmt : Stmt = SExpr(EString paramsEndText)

    let private isParamsEnd (stmt: Stmt) =
        match stmt with
        | SExpr(EString text) -> text = paramsEndText
        | _ -> false

    let private isInfo (stmt: Stmt) =
        match stmt with
        | SExpr(EString text) -> text.Length > 4 && text.[0] = '\u0001' && (text.StartsWith(lengthPrefix, System.StringComparison.Ordinal) || text.StartsWith(spanPrefix, System.StringComparison.Ordinal) || text = paramsEndText || text = methodText)
        | _ -> false

    /// How many statements of `extract`'s result body bind the parameters (0 when the
    /// function has no defaults or patterns).
    let parameterPrologueLength (body: Stmt list) : int =
        match List.tryFindIndex isParamsEnd body with
        | Some index -> body |> List.take index |> List.filter (isInfo >> not) |> List.length
        | None -> 0

    /// A class's public function has the constructor's length, but none of its
    /// parameter initializers. Its source span is the whole class.
    let classLengthInfo (body: Stmt list) : Stmt list =
        body |> List.tryFind (function
            | SExpr(EString text) -> text.StartsWith(lengthPrefix, System.StringComparison.Ordinal)
            | _ -> false)
        |> Option.toList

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

let rec private collectDeclaredNamesInBody includeLexical (stmts: Stmt list) : Set<string> =
    collectDeclaredNames true includeLexical stmts

/// The names a body declares: `var` ones (and function declarations) when `includeVar`,
/// lexical ones when `includeLexical`.
and private collectDeclaredNames includeVar includeLexical (stmts: Stmt list) : Set<string> =
    let mutable names = Set.empty
    let pending = System.Collections.Generic.Stack<Stmt>()
    let push s = pending.Push s
    List.iter push stmts
    while pending.Count <> 0 do
        match pending.Pop() with
        | SLet(n, _) | SConst(n, _) | SSyntheticDecl(n, _) when includeLexical -> names <- Set.add n names
        | SVar(n, _) when includeVar -> names <- Set.add n names
        | SFunction(n, _, _) | SAsyncFunction(n, _, _) | SGeneratorFunction(n, _, _)
        | SAsyncGeneratorFunction(n, _, _) -> names <- Set.add n names
        | SDeferredBody span ->
            if includeVar then names <- Set.union names (Set.ofList span.VarNames)
            if includeLexical then names <- Set.union names (Set.ofList span.LexicalNames)
        | SBlock body | SSeq body | SIteratorGuard(body, _) -> List.iter push body
        | SIf(_, yes, no) -> push yes; Option.iter push no
        | SWhile(_, body) | SDoWhile(body, _) | SLabel(_, body) -> push body
        | SFor(init, _, _, body) -> Option.iter push init; push body
        | SForIn(v, _, body) | SForOf(v, _, body) ->
            match v with
            | ForVar n when includeVar -> names <- Set.add n names
            | ForLet n | ForConst n when includeLexical -> names <- Set.add n names
            | _ -> ()
            push body
        | STry(body, n, handler, cleanup) ->
            if includeLexical then names <- Set.add n names
            List.iter push body; List.iter push handler; Option.iter (List.iter push) cleanup
        | SSwitch(_, cases) -> for c in cases do List.iter push c.Body
        | _ -> ()
    names
// Both rewrites copy the same syntax, but with different lexical boundaries.
// Keep children on two typed result stacks; a finish frame records the first
// child slot on each. No recursive callbacks, including inside list maps.
type private Rewrite =
    | Builtins of (DeferredBody -> Stmt list)
    | WithObject of string * Expr * (DeferredBody -> Stmt list)
    | EvalEnvironment of string * (DeferredBody -> Stmt list)
    /// The parameters of a sloppy function with a simple parameter list that uses
    /// `arguments`: each parameter (name -> index) is the element of the arguments
    /// array (the binding named here) at its index (a mapped arguments object).
    | MappedArguments of Map<string, int> * string * (DeferredBody -> Stmt list)
    /// Live ES module imports rewritten to reads on the module namespace binding
    /// (`%module_k.exported` or `%module_k` for namespace imports).
    | ModuleImports of Map<string, ModuleImportTarget> * (DeferredBody -> Stmt list)
type private RewriteFrame =
    | VisitExpr of Set<string> * Expr
    | VisitStmt of Set<string> * Stmt
    | FinishExpr of Expr * int * int
    | FinishStmt of Stmt * int * int
    | FinishFreeAssign of Expr * string
    | FinishFreeCall of string * int

/// A name the compiler made (a lowering temporary, a `with` object, a private-name binding):
/// never looked up on a `with` object.
let isSyntheticName (name: string) = name.StartsWith "$bc$" || name.Contains "%"

/// The names a `with` body binds itself, ahead of the object: its lexical declarations and
/// function declarations. A `var` binds in the enclosing function: the object comes first.
let private withBodyNames (body: Stmt list) = collectDeclaredNames false true body

let rec private rewriteSyntax mode initialScope (program: Stmt list) =
    let work = ResizeArray<RewriteFrame>()
    let exprs = ResizeArray<Expr>()
    let stmts = ResizeArray<Stmt>()
    let push f = work.Add f
    let mutable ep = 0
    let mutable sp = 0
    let takeExpr (_: Expr) = let v = exprs.[ep] in ep <- ep + 1; v
    let takeStmt (_: Stmt) = let v = stmts.[sp] in sp <- sp + 1; v
    let takeBody body =
        body |> List.collect (fun original ->
            match original, takeStmt original with
            | SDeferredBody _, SSeq materialized -> materialized
            | _, stmt -> [stmt])
    let lexicalScope scope body =
        match mode with
        | EvalEnvironment _ | ModuleImports _ ->
            let isModule = match mode with ModuleImports _ -> true | _ -> false
            let pending = System.Collections.Generic.Stack<Stmt>(body : Stmt list)
            let mutable names = scope
            while pending.Count <> 0 do
                match pending.Pop() with
                | SLet(n,_) | SConst(n,_) | SSyntheticDecl(n,_) -> names <- Set.add n names
                | SFunction(n,_,_) | SAsyncFunction(n,_,_) | SGeneratorFunction(n,_,_) | SAsyncGeneratorFunction(n,_,_) when isModule ->
                    names <- Set.add n names
                | SDeferredBody span -> names <- Set.union names (Set.ofList span.LexicalNames)
                | SSeq stmts | SIteratorGuard(stmts,_) -> List.iter pending.Push stmts
                | _ -> ()
            names
        | _ -> scope
    let functionScope scope name parms body =
        match mode with
        | Builtins _ -> scope
        | WithObject _ | EvalEnvironment _ | MappedArguments _ | ModuleImports _ ->
            let locals = parms |> List.fold (fun st (p:string) -> Set.add (if p.StartsWith("...") then p.Substring 3 else p) st) scope
            let includeLexical = match mode with WithObject _ -> true | _ -> false
            let declared = collectDeclaredNamesInBody includeLexical body
            lexicalScope (Set.union (match name with Some n -> Set.add n locals | None -> locals) declared) body
    let mutable withName = ""
    let mutable withObj = EUndefined
    match mode with
    | WithObject(n,obj,_) -> withName <- n; withObj <- obj
    | EvalEnvironment(n,_) -> withName <- n; withObj <- EVar n
    | MappedArguments(_,n,_) -> withName <- n; withObj <- EVar n
    | Builtins _ | ModuleImports _ -> ()
    let free scope name =
        match mode with
        | Builtins _ -> false
        | MappedArguments(map,_,_) -> Map.containsKey name map && not (Set.contains name scope)
        | ModuleImports(map,_) -> Map.containsKey name map && not (Set.contains name scope)
        | _ -> name <> withName && not (Set.contains name scope) && not (isSyntheticName name)
    let guard n yes no =
        match mode with
        | WithObject _ -> ETernary(ECall(EIntrinsic WithHasBinding, [withObj; EString n]), yes, no)
        | MappedArguments _ | ModuleImports _ -> yes
        | _ -> ETernary(EBinary(In, EString n, withObj), yes, no)
    /// Where a free name lives: a property of the object, or (mapped arguments) the
    /// element of the arguments array, or an ES module namespace binding.
    let target n =
        match mode with
        | MappedArguments(map,_,_) -> EIndex(withObj, ENumber(float map.[n]))
        | ModuleImports(map,_) ->
            match map.[n] with
            | ModuleImportTarget.Prop(m, p) -> EProperty(EVar m, p)
            | ModuleImportTarget.Namespace m -> EVar m
        | _ -> EProperty(withObj,n)
    let mutable nestedWiths = 0
    let reverseChildren start = if work.Count > start + 1 then work.Reverse(start, work.Count - start)
    let initialScope = lexicalScope initialScope program
    for stmt in program do push (VisitStmt(initialScope, stmt))
    reverseChildren 0
    while work.Count <> 0 do
        let last = work.Count - 1
        let frame = work.[last]
        work.RemoveAt last
        match frame with
        | VisitExpr(scope, x) ->
            let ve x = push (VisitExpr(scope, x))
            match x with
            | EVar n when free scope n -> exprs.Add(guard n (target n) x)
            | EUnary(TypeOf,EVar n) when free scope n ->
                exprs.Add(guard n (EUnary(TypeOf,target n)) x)
            | EUnary((PreInc | PostInc | PreDec | PostDec) as op,EVar n) when free scope n ->
                let mutated =
                    match mode with
                    | ModuleImports(map, _) ->
                        match map.[n] with
                        | ModuleImportTarget.Namespace m -> ECall(EIntrinsic StrictFailure, [ENumber 0.0; EString n; EVar m])
                        | ModuleImportTarget.Prop(m, p) -> EUnary(op, EProperty(EVar m, p))
                    | _ -> EUnary(op, target n)
                exprs.Add(guard n mutated x)
            | EUnary(Delete,EVar n) when free scope n ->
                let bound = match mode with EvalEnvironment _ | MappedArguments _ | ModuleImports _ -> EBool false | _ -> EUnary(Delete,target n)
                exprs.Add(guard n bound x)
            | EAssign(EVar n,rhs) | ECompoundAssign(_,EVar n,rhs) when free scope n ->
                push (FinishFreeAssign(x,n)); ve rhs
            | ECall(EVar n,args) when free scope n ->
                push (FinishFreeCall(n,exprs.Count))
                let start = work.Count
                List.iter ve args
                reverseChildren start
            | ENumber _ | EString _ | EBool _ | ENull | EUndefined | EThis | EVar _ | ERegex _ | EPrivateSymbol _ | EIntrinsic _ -> exprs.Add x
            | _ ->
                push (FinishExpr(x,exprs.Count,stmts.Count))
                let start = work.Count
                match x with
                | EBinary(_,a,b) | EAssign(a,b) | ECompoundAssign(_,a,b) | EIndex(a,b) -> ve a; ve b
                | EUnary(_,a) | EProperty(a,_) | EAwait a | EYield a | EYieldStar a | ESpread a -> ve a
                | ECall(fn,args) | ENew(fn,args) -> ve fn; List.iter ve args
                | EObject props ->
                    for k,v in props do
                        match k with PropExpr a | PropComputedAccessor(_,a) -> ve a | _ -> ()
                        ve v
                | EArray xs | EComma xs | EBuiltinCall(_,xs) | ETemplateLiteral(_,xs) -> List.iter ve xs
                | ETernary(c,t,f) -> ve c; ve t; ve f
                | ETemps(_,a) -> ve a
                | EFunction(n,ps,b) | EAsyncFunction(n,ps,b) | EGeneratorFunction(n,ps,b) | EAsyncGeneratorFunction(n,ps,b) ->
                    let sc = functionScope scope n ps b
                    for stmt in b do push (VisitStmt(sc,stmt))
                | EArrowFunction(ps,b) | EAsyncArrowFunction(ps,b) ->
                    let sc = functionScope scope None ps b
                    for stmt in b do push (VisitStmt(sc,stmt))
                | _ -> invalidOp "unexpected expression rewrite frame"
                reverseChildren start
        | FinishFreeAssign(lhs,n) ->
            let i = exprs.Count - 1
            let rhs = exprs.[i]
            let assign target = match lhs with ECompoundAssign(op,_,_) -> ECompoundAssign(op,target,rhs) | _ -> EAssign(target,rhs)
            match mode with
            | ModuleImports(map, _) ->
                match map.[n] with
                | ModuleImportTarget.Namespace m ->
                    exprs.[i] <- EComma [rhs; ECall(EIntrinsic StrictFailure, [ENumber 0.0; EString n; EVar m])]
                | ModuleImportTarget.Prop(m, p) ->
                    exprs.[i] <- assign (EProperty(EVar m, p))
            | _ ->
                exprs.[i] <- guard n (assign (target n)) (assign (EVar n))
        | FinishFreeCall(n,start) ->
            let mutable args = []
            for i = exprs.Count - 1 downto start do args <- exprs.[i] :: args
            exprs.RemoveRange(start,exprs.Count - start)
            let target = target n
            match mode with
            | MappedArguments _ ->
                // A plain call: `this` is undefined, not the arguments array.
                exprs.Add(ECall(EIntrinsic CallWithThis, target :: EUndefined :: args))
            | ModuleImports(map, _) ->
                match map.[n] with
                | ModuleImportTarget.Prop(m, p) ->
                    exprs.Add(ECall(EIntrinsic CallWithThis, EProperty(EVar m, p) :: EUndefined :: args))
                | ModuleImportTarget.Namespace m ->
                    exprs.Add(ECall(EVar m, args))
            | EvalEnvironment _ ->
                // Select the reference, not two copies of the argument list.
                // f(f(...)) must not double in size at every level.
                exprs.Add(ECall(EIntrinsic CallWithThis,guard n target (EVar n) :: EUndefined :: args))
            | _ -> exprs.Add(guard n (ECall(target,args)) (ECall(EVar n,args)))
        | FinishExpr(x,ei,si) ->
            ep <- ei; sp <- si
            let value =
                match x with
                | ECall(fn, args) ->
                    let callee = takeExpr fn
                    let args = List.map takeExpr args
                    match mode,fn with
                    | EvalEnvironment _,EIntrinsic DirectEval ->
                        match args with
                        | [fn;receiver;_;actuals] -> ECall(callee,[fn;receiver;withObj;actuals])
                        | _ -> invalidOp "malformed direct eval call"
                    | Builtins _,EVar name when name.Length > 1 && name.[0] = '$' -> EBuiltinCall(name.Substring(1),args)
                    | Builtins _,EVar name when name.StartsWith("__",System.StringComparison.Ordinal) && isCompatibilityBuiltinName name -> EBuiltinCall(name.Substring(2),args)
                    | _ -> ECall(callee,args)
                | ENew(ctor, args) -> ENew(takeExpr ctor, args |> List.map takeExpr)
                | EBinary(op, a, b) -> EBinary(op, takeExpr a, takeExpr b)
                | EUnary(op, e) -> EUnary(op, takeExpr e)
                | EProperty(obj, name) -> EProperty(takeExpr obj, name)
                | EIndex(obj, idx) -> EIndex(takeExpr obj, takeExpr idx)
                | EObject props -> EObject(props |> List.map (fun (k, v) ->
                    let k' =
                        match k with
                        | PropExpr e -> PropExpr(takeExpr e)
                        | PropComputedAccessor(g,e) -> PropComputedAccessor(g,takeExpr e)
                        | other -> other
                    (k', takeExpr v)))
                | EArray items -> EArray(items |> List.map takeExpr)
                | EAssign(lhs, rhs) -> EAssign(takeExpr lhs, takeExpr rhs)
                | ECompoundAssign(op, lhs, rhs) -> ECompoundAssign(op, takeExpr lhs, takeExpr rhs)
                | ETernary(c, t, f) -> ETernary(takeExpr c, takeExpr t, takeExpr f)
                | ETemps(names, e) -> ETemps(names, takeExpr e)
                | EFunction(name, parms, body) -> EFunction(name, parms, takeBody body)
                | EArrowFunction(parms, body) -> EArrowFunction(parms, takeBody body)
                | EAsyncFunction(name, parms, body) -> EAsyncFunction(name, parms, takeBody body)
                | EAsyncArrowFunction(parms, body) -> EAsyncArrowFunction(parms, takeBody body)
                | EGeneratorFunction(name, parms, body) -> EGeneratorFunction(name, parms, takeBody body)
                | EAsyncGeneratorFunction(name, parms, body) -> EAsyncGeneratorFunction(name, parms, takeBody body)
                | EAwait e -> EAwait(takeExpr e)
                | EYield e -> EYield(takeExpr e)
                | EYieldStar e -> EYieldStar(takeExpr e)
                | ETemplateLiteral(parts, exprs) -> ETemplateLiteral(parts, exprs |> List.map takeExpr)
                | ESpread e -> ESpread(takeExpr e)
                | EComma exprs -> EComma(exprs |> List.map takeExpr)
                | EBuiltinCall(name, args) -> EBuiltinCall(name, args |> List.map takeExpr)
                | ENumber _ | EString _ | EBool _ | ENull | EUndefined | EThis | EVar _ | ERegex _ | EPrivateSymbol _ | EIntrinsic _ -> x
            exprs.RemoveRange(ei,exprs.Count - ei)
            stmts.RemoveRange(si,stmts.Count - si)
            exprs.Add value
        | VisitStmt(scope,x) ->
            match x,mode with
            | (SExport _ | SExportDefault _), WithObject _ -> stmts.Add x
            // A `with` nested in the body this rewrite covers: its object comes first on the
            // scope chain. Its body is rewritten for its own object (bound to a fresh name)
            // FIRST, then this rewrite continues over the result, so each guard of this
            // object sits in the fall-through of the inner one: `"x" in inner ? inner.x :
            // ("x" in outer ? outer.x : x)`.
            | SWith(e,b), (WithObject(_,_,materialize) | EvalEnvironment(_,materialize)) ->
                nestedWiths <- nestedWiths + 1
                let inner = withName + "%with" + string nestedWiths
                let innerBody =
                    rewriteSyntax (WithObject(inner,EVar inner,materialize))
                        (Set.union (Set.filter isSyntheticName scope) (withBodyNames b)) b
                push (VisitStmt(Set.add inner scope, SBlock [SLet(inner, Some e); SBlock innerBody]))
            // `var n = e` in a with body: the declaration hoists to the function, the
            // initialization is an assignment that resolves through the object. An anonymous
            // function keeps the binding's name (NamedEvaluation).
            | SVar(n, Some e), (WithObject _ | MappedArguments _) when free scope n ->
                let named =
                    match e with
                    | EFunction(None,_,_) | EAsyncFunction(None,_,_) | EGeneratorFunction(None,_,_) | EAsyncGeneratorFunction(None,_,_)
                    | EArrowFunction _ | EAsyncArrowFunction _ -> EProperty(EObject [ PropName n, e ], n)
                    | _ -> e
                push (VisitStmt(scope, SSeq [ SVar(n, None); SExpr(EAssign(EVar n, named)) ]))
            // `for (a in o)` / `for (var a of xs)` with a mapped parameter `a`: the loop
            // binds a fresh name and assigns it to `a` (which the rewrite then maps).
            | (SForIn((ForExisting n | ForVar n) as head, source, body) | SForOf((ForExisting n | ForVar n) as head, source, body)), (MappedArguments _ | ModuleImports _) when free scope n ->
                let fresh = n + "%forTarget"
                let assignBody = SBlock [ SExpr(EAssign(EVar n, EVar fresh)); body ]
                let loop =
                    match x with
                    | SForIn _ -> SForIn(ForLet fresh, source, assignBody)
                    | _ -> SForOf(ForLet fresh, source, assignBody)
                let declare = match head with ForVar _ -> [ SVar(n, None) ] | _ -> []
                push (VisitStmt(scope, SSeq(declare @ [ loop ])))
            | SDeferredBody span, Builtins materialize -> push (VisitStmt(scope,SSeq(materialize span)))
            | SDeferredBody span, (WithObject(_,_,materialize) | EvalEnvironment(_,materialize) | MappedArguments(_,_,materialize))
                when span.HasDirectEval || List.exists (free scope) span.References ->
                let body = materialize span
                let sc = functionScope scope None [] body
                push (VisitStmt(sc,SSeq body))
            | SDeferredBody span, ModuleImports(map,_) ->
                let baseMap =
                    match span.ModuleImports with
                    | Some existing -> Map.fold (fun acc k v -> Map.add k v acc) map existing
                    | None -> map
                let filtered =
                    if span.HasDirectEval then
                        baseMap |> Map.filter (fun name _ -> not (Set.contains name scope))
                    else
                        span.References
                        |> List.fold (fun acc name ->
                            if free scope name then
                                match Map.tryFind name baseMap with
                                | Some target -> Map.add name target acc
                                | None -> acc
                            else acc) Map.empty
                if Map.isEmpty filtered then
                    stmts.Add x
                else
                    let seen = System.Collections.Generic.HashSet<string>(System.StringComparer.Ordinal)
                    let updatedRefs = ResizeArray<string>()
                    for r in span.References do
                        match Map.tryFind r filtered with
                        | Some (ModuleImportTarget.Prop(modVar, _))
                        | Some (ModuleImportTarget.Namespace modVar) ->
                            if seen.Add modVar then updatedRefs.Add modVar
                        | None ->
                            if seen.Add r then updatedRefs.Add r
                    stmts.Add(SDeferredBody { span with References = List.ofSeq updatedRefs; ModuleImports = Some filtered })
            | _ ->
                push (FinishStmt(x,exprs.Count,stmts.Count))
                let start = work.Count
                let ve x = push (VisitExpr(scope,x))
                let vs x = push (VisitStmt(scope,x))
                match x with
                | SVar(_,v) | SLet(_,v) | SReturn v -> Option.iter ve v
                | SConst(_,v) | SSyntheticDecl(_,v) | SExpr v | SThrow v | SExportDefault v -> ve v
                | SBlock b | SWith(_,b) ->
                    let sc = lexicalScope scope b
                    match x with SWith(e,_) -> ve e | _ -> ()
                    for stmt in b do push (VisitStmt(sc,stmt))
                | SSeq b | SIteratorGuard(b,_) -> List.iter vs b
                | SIf(c,t,f) -> ve c; vs t; Option.iter vs f
                | SWhile(c,b) -> ve c; vs b
                | SForIn(d,c,b) | SForOf(d,c,b) ->
                    let sc = match mode,d with (EvalEnvironment _ | ModuleImports _),(ForLet n | ForConst n) -> Set.add n scope | _ -> scope
                    ve c; push (VisitStmt(sc,b))
                | SDoWhile(b,c) -> vs b; ve c
                | SFor(i,c,p,b) ->
                    let sc = lexicalScope scope (Option.toList i)
                    Option.iter (fun s -> push (VisitStmt(sc,s))) i
                    Option.iter (fun e -> push (VisitExpr(sc,e))) c
                    Option.iter (fun e -> push (VisitExpr(sc,e))) p
                    push (VisitStmt(sc,b))
                | SFunction(n,p,b) | SAsyncFunction(n,p,b) | SGeneratorFunction(n,p,b) | SAsyncGeneratorFunction(n,p,b) ->
                    let sc = functionScope scope (Some n) p b
                    for stmt in b do push (VisitStmt(sc,stmt))
                | SLabel(_,b) | SExport(ExportDecl b) -> vs b
                | STry(b,n,h,f) ->
                    let bs = lexicalScope scope b
                    for stmt in b do push (VisitStmt(bs,stmt))
                    let sc = match mode with Builtins _ -> scope | _ -> Set.add n scope
                    let hs = lexicalScope sc h
                    for stmt in h do push (VisitStmt(hs,stmt))
                    f |> Option.iter (fun final ->
                        let sc = lexicalScope scope final
                        for stmt in final do push (VisitStmt(sc,stmt)))
                | SSwitch(e,cases) ->
                    ve e
                    let sc =
                        match mode with
                        | EvalEnvironment _ | ModuleImports _ -> List.fold (fun names c -> lexicalScope names c.Body) scope cases
                        | _ -> scope
                    for c in cases do
                        c.Test |> Option.iter (fun e -> push (VisitExpr(sc,e)))
                        for stmt in c.Body do push (VisitStmt(sc,stmt))
                | SImport _ | SExport _ | SBreak _ | SContinue _ | SEmpty | SUseStrict | SDeferredBody _ -> ()
                reverseChildren start
        | FinishStmt(x,ei,si) ->
            ep <- ei; sp <- si
            let value =
                match x with
                | SVar(name, Some e) -> SVar(name, Some(takeExpr e))
                | SLet(name, Some e) -> SLet(name, Some(takeExpr e))
                | SConst(name, e) -> SConst(name, takeExpr e)
                | SSyntheticDecl(name, e) -> SSyntheticDecl(name, takeExpr e)
                | SExpr e -> SExpr(takeExpr e)
                | SBlock stmts -> SBlock(stmts |> List.map takeStmt)
                | SSeq stmts -> SSeq(stmts |> List.map takeStmt)
                | SIteratorGuard(stmts, records) -> SIteratorGuard(stmts |> List.map takeStmt, records)
                | SIf(cond, t, e) -> SIf(takeExpr cond, takeStmt t, e |> Option.map takeStmt)
                | SWhile(cond, body) -> SWhile(takeExpr cond, takeStmt body)
                | SDoWhile(body, cond) -> SDoWhile(takeStmt body, takeExpr cond)
                | SFor(init, cond, incr, body) ->
                    SFor(init |> Option.map takeStmt, cond |> Option.map takeExpr, incr |> Option.map takeExpr, takeStmt body)
                | SForIn(v, obj, body) -> SForIn(v, takeExpr obj, takeStmt body)
                | SForOf(v, iter, body) -> SForOf(v, takeExpr iter, takeStmt body)
                | SFunction(name, parms, body) -> SFunction(name, parms, takeBody body)
                | SAsyncFunction(name, parms, body) -> SAsyncFunction(name, parms, takeBody body)
                | SGeneratorFunction(name, parms, body) -> SGeneratorFunction(name, parms, takeBody body)
                | SAsyncGeneratorFunction(name, parms, body) -> SAsyncGeneratorFunction(name, parms, takeBody body)
                | SReturn(Some e) -> SReturn(Some(takeExpr e))
                | SThrow e -> SThrow(takeExpr e)
                | SLabel(lbl, s) -> SLabel(lbl, takeStmt s)
                | STry(body, exn, catch, fin) ->
                    STry(takeBody body, exn, catch |> List.map takeStmt, fin |> Option.map (List.map takeStmt))
                | SSwitch(e, cases) ->
                    SSwitch(takeExpr e, cases |> List.map (fun c ->
                        { Test = c.Test |> Option.map takeExpr; Body = c.Body |> List.map takeStmt }))
                | SWith(e, body) -> SWith(takeExpr e, takeBody body)
                | SExport(ExportDecl s) -> SExport(ExportDecl(takeStmt s))
                | SExportDefault e -> SExportDefault(takeExpr e)
                | other -> other
            exprs.RemoveRange(ei,exprs.Count - ei)
            stmts.RemoveRange(si,stmts.Count - si)
            stmts.Add value
    List.ofSeq stmts
/// Rewrite prelude calls to engine builtins.
let rewriteBuiltins materialize (program: Program) : Program = rewriteSyntax (Builtins materialize) Set.empty program
/// Desugar free references in a with body, preserving lexical bindings and method receivers.
let desugarWithBody materialize (withVarName: string) (enclosingScope: Set<string>) (body: Stmt list) : Stmt list =
    rewriteSyntax (WithObject(withVarName,EVar withVarName,materialize)) (Set.union enclosingScope (withBodyNames body)) body

/// A sloppy function with simple parameters that uses `arguments`: its parameters are the
/// elements of the arguments array `argumentsName` (a write to one is seen by the other).
let mapParametersToArguments materialize (argumentsName: string) (parameters: string list) (body: Stmt list) : Stmt list =
    let map = parameters |> List.mapi (fun i p -> p, i) |> Map.ofList
    rewriteSyntax (MappedArguments(map,argumentsName,materialize)) Set.empty body

/// Rewrite ES module import references using pre-built `ModuleImportTarget` entries.
let rewriteModuleImportTargets materialize (imports: Map<string, ModuleImportTarget>) (body: Stmt list) : Stmt list =
    if imports.IsEmpty then body
    else rewriteSyntax (ModuleImports(imports, materialize)) Set.empty body

/// Rewrite ES module import references into live property reads on the dependency namespace objects.
let rewriteModuleImports materialize (imports: Map<string, string * string option>) (body: Stmt list) : Stmt list =
    if imports.IsEmpty then body
    else
        let map =
            imports |> Map.map (fun _ (modVar, propOpt) ->
                match propOpt with
                | Some prop -> ModuleImportTarget.Prop(modVar, prop)
                | None -> ModuleImportTarget.Namespace modVar)
        rewriteSyntax (ModuleImports(map, materialize)) Set.empty body

/// Classify a program as Script or Module based on presence of import/export
let classifySource (program: Program) : SourceType =
    let hasModule =
        program |> List.exists (fun s ->
            match s with
            | SImport _ | SExport _ | SExportDefault _ -> true
            | _ -> false)
    if hasModule then Module else Script

/// A direct eval runs in a function accepting a private environment of
/// accessors for the caller's live bindings. Indirect eval uses script scope;
/// its lexical declarations live only for the duration of this evaluation.
let prepareEvalProgram materialize direct inheritedStrict (program: Program) : Program =
    if classifySource program = Module then invalidArg "program" "Module syntax is not valid in eval"
    let env = "%evalEnvironment"
    let completion = "%evalCompletion"
    let slot = EVar completion
    let clear = SExpr(EAssign(slot,EUndefined))
    let strict =
        inheritedStrict || List.contains SUseStrict program
    let shareVars = direct && not strict
    let functions = ResizeArray<string>()
    // Label targets and finally completions survive the transformation. Walk
    // statement children with explicit stacks; arbitrary eval text can contain
    // a control-flow spine deeper than the managed stack.
    let pending = System.Collections.Generic.Stack<struct(bool * Stmt)>()
    let results = System.Collections.Generic.Stack<Stmt>()
    let push s = pending.Push(struct(false,s))
    let pop _ = results.Pop()
    let take stmts = List.map pop stmts
    let control s = SSeq [clear;s]
    List.iter push program
    while pending.Count > 0 do
        let struct(finish,s) = pending.Pop()
        if not finish then
            pending.Push(struct(true,s))
            match s with
            | SBlock b | SSeq b | SWith(_,b) | SIteratorGuard(b,_) -> List.iter push b
            | SIf(_,t,f) -> push t; Option.iter push f
            | SWhile(_,b) | SDoWhile(b,_) | SFor(_,_,_,b) | SForIn(_,_,b) | SForOf(_,_,b)
            | SLabel(_,b) -> push b
            | SSwitch(_,cs) -> for c in cs do List.iter push c.Body
            | STry(b,_,h,f) -> List.iter push b; List.iter push h; Option.iter (List.iter push) f
            | _ -> ()
        else
            let stmt =
                match s with
                | SVar(n,Some e) when shareVars ->
                    // EvalDeclarationInstantiation reuses the caller's var
                    // binding when present, rather than shadowing parameters
                    // (including the implicit arguments binding).
                    SSeq [SVar(n,None); SExpr(EAssign(EVar n,e))]
                | SFunction(n,_,_) | SGeneratorFunction(n,_,_) | SAsyncFunction(n,_,_)
                | SAsyncGeneratorFunction(n,_,_) when shareVars ->
                    functions.Add n
                    s
                | SUseStrict -> SExpr(EAssign(slot,EString "use strict"))
                | SExpr e -> SExpr(EAssign(slot,e))
                | SBlock b -> SBlock(take b)
                | SSeq b -> SSeq(take b)
                | SIteratorGuard(b,records) -> SIteratorGuard(take b,records)
                | SIf(c,t,f) -> control (SIf(c,pop t,Option.map pop f))
                | SWhile(c,b) -> control (SWhile(c,pop b))
                | SDoWhile(b,c) -> control (SDoWhile(pop b,c))
                | SFor(i,c,p,b) -> control (SFor(i,c,p,pop b))
                | SForIn(d,c,b) -> control (SForIn(d,c,pop b))
                | SForOf(d,c,b) -> control (SForOf(d,c,pop b))
                | SSwitch(e,cs) -> control (SSwitch(e,List.map (fun c -> {c with Body=take c.Body}) cs))
                | SWith(e,b) -> control (SWith(e,take b))
                | STry(b,n,h,f) ->
                    let body = take b
                    let handler = if n = "" && h.IsEmpty then [] else clear :: take h
                    let cleanup = f |> Option.map (fun f ->
                        let saved = "%evalFinallyCompletion"
                        [SBlock(SSyntheticDecl(saved,slot) :: clear :: (take f @ [SExpr(EAssign(slot,EVar saved))]))])
                    control (STry(body,n,handler,cleanup))
                | SLabel(n,b) ->
                    match pop b with
                    | SSeq [reset;target] when obj.ReferenceEquals(reset,clear) -> SSeq [reset;SLabel(n,target)]
                    | body -> SLabel(n,body)
                | SReturn _ | SDeferredBody _ -> invalidArg "program" "Return is not valid in eval"
                | _ -> s
            results.Push stmt
    let installFunctions =
        [for name in functions do
            let target = EProperty(EVar env,name)
            yield SIf(EBinary(In,EString name,EVar env),SExpr(EAssign(target,EVar name)),None)]
    let directive = if strict then [SUseStrict] else []
    let body = take program
    let local = SSyntheticDecl(completion,EUndefined)
    if direct then
        let own = if shareVars then Set.empty else collectDeclaredNamesInBody false program
        let rewritten = rewriteSyntax (EvalEnvironment(env,materialize)) (Set.add completion own) body
        [SExpr(EFunction(None,[env],directive @ [local] @ installFunctions @ rewritten @ [SReturn(Some slot)]))]
    elif strict then
        // Strict eval owns its var environment too.
        [SExpr(ECall(EIntrinsic CallWithThis,[EFunction(None,[],directive @ [local] @ body @ [SReturn(Some slot)]); EThis]))]
    else [local; SBlock body; SExpr slot]
