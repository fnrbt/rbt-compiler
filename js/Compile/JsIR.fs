/// JavaScript-semantic IR.
///
/// This sits between the parsed JS AST and the lower-level HighLang IR.
/// The purpose is to preserve JS semantics without eagerly expanding them into
/// large imperative HL.Seq/Set/Store chains.
module Js.Compile.JsIR

module Ast = Js.Lang.Ast

type BindingKind =
    | Var
    | Let
    | Const

type FuncKind =
    | Ordinary
    | Async
    | Generator

type CallKind =
    /// fn(args...)
    | Plain
    /// obj.m(args...) or obj[key](args...) where JS this must be preserved
    | Method
    /// new C(args...)
    | Construct

type IterationKind =
    | While
    | DoWhile
    | For
    | ForIn
    | ForOf

type Literal =
    | LUndefined
    | LNull
    | LBool of bool
    | LNumber of float
    | LString of string
    | LBigInt of string
    /// An elided array-literal element (`[a, , b]`): the index is absent (a hole).
    | LHole

type Expr =
    | ELiteral of Literal
    | EVar of string
    | EThis
    | EGlobalThis
    /// An engine intrinsic: a function held in a runtime-context slot (`intrinsicSlot`).
    /// It is not a binding - nothing the page does to a global or a property changes
    /// what this evaluates to. Language constructs are implemented by calling these.
    | EIntrinsic of Ast.Intrinsic
    | EObject of (PropertyKey * Expr) list
    | EArray of Expr list
    | EFunction of FuncDef
    | ERead of baseExpr: Expr * key: PropertyKey * isOptional: bool
    | EWrite of baseExpr: Expr * key: PropertyKey * value: Expr * isStrict: bool
    | EDelete of baseExpr: Expr * key: PropertyKey
    | ECall of target: Expr * thisArg: Expr option * args: Expr list * kind: CallKind * isOptional: bool
    | EBuiltinCall of name: string * args: Expr list
    /// Suspension points carry the identity stamped by JsAstToJsIR. The id is a
    /// field on the node so it survives structural rewrites (pruning, lifting,
    /// resume-continuation extraction). Nothing downstream re-derives it.
    | EAwait of siteId: int * Expr
    | EYield of siteId: int * Expr option
    | EYieldStar of siteId: int * Expr
    | EUnary of Ast.UnaryOp * Expr
    | EBinary of Ast.BinOp * Expr * Expr
    | EConditional of Expr * Expr * Expr
    | EAssign of Expr * Expr
    | ESequence of Expr list
    | ETypeOf of Expr
    | EInstanceOf of Expr * Expr
    | EIn of Expr * Expr

and PropertyKey =
    | Named of string
    | Computed of Expr
    | Private of int

and FuncDef = {
    /// Identity stamped by JsAstToJsIR. Dense, deterministic (same AST => same
    /// ids), and stable across structural rewrites. 0 is the top-level program
    /// body. Never re-derive function identity from names or reference tables.
    FuncId: int
    /// The name written in the source: a declaration's name, or a *named* function
    /// expression's name. This is also the function's self-binding scope name and
    /// the canonical label, so it is the source text's name and nothing else.
    Name: string option
    /// ES2015 NamedEvaluation (SetFunctionName): the name an *anonymous* function
    /// takes from the binding it is being bound to — `const f = () => {}` gives the
    /// arrow the name "f". Stamped by JsAstToJsIR, the single construction point,
    /// where the binding context is known; nothing downstream re-derives it from a
    /// label or a side table. Only ever `Some` when `Name` is `None`, and it is NOT
    /// a binding: it never enters the function's scope and never names its label.
    InferredName: string option
    SelfBinding: string option
    Kind: FuncKind
    Parameters: string list
    RestParameter: string option
    Body: Stmt list
    /// Generators: how many leading statements of `Body` bind the parameters (defaults,
    /// destructuring). They run when the generator function is called, before the
    /// generator object exists; the rest runs on the first `next()`. 0 otherwise.
    PrologueLength: int
    IsStrict: bool
    /// The spec `length`: parameters before the first default / rest parameter
    /// (recorded by the parser; `Parameters` may have been rewritten since).
    FormalLength: int
    /// Source text span for Function.prototype.toString: id in the function-source
    /// registry (FuncTable.registerSource; -1 = none) and UTF-16 offsets [start, end).
    SourceId: int
    SourceStart: int
    SourceEnd: int
}

and CatchClause = {
    Binding: string option
    Body: Stmt list
}

and VarInit = {
    Name: string
    Kind: BindingKind
    Value: Expr option
}

and SwitchCase = {
    Test: Expr option
    Body: Stmt list
}

and Stmt =
    | SExpr of Expr
    | SBlock of Stmt list
    | SVarDecl of VarInit list
    | SFunctionDecl of string * FuncDef
    | SReturn of Expr option
    | SThrow of Expr
    | SIf of Expr * Stmt list * Stmt list option
    | SBreak of string option
    | SContinue of string option
    | SLabel of string * Stmt list
    | STry of Stmt list * CatchClause option * Stmt list option
    | SSwitch of Expr * SwitchCase list
    | SLoop of IterationKind * init: Stmt option * cond: Expr option * step: Expr option * body: Stmt list
    | SWith of Expr * Stmt list
    | SExportDefault of Expr
    | SExportNamed of string list

type ProgramKind =
    | Script
    | Module

type Program = {
    Kind: ProgramKind
    IsStrict: bool
    Body: Stmt list
}

/// The runtime-context slot an intrinsic's function lives in
/// (compiler/QuoteLang/LangIntrinsicsRuntime.fs, CoroutineLayout.ContextSlot).
let intrinsicSlot (intrinsic: Ast.Intrinsic) : int64 =
    match intrinsic with
    | Ast.ClassInherit -> Js.QuoteLang.LangIntrinsicsRuntime.Slot.classInherit
    | Ast.ClassDefineMembers -> Js.QuoteLang.LangIntrinsicsRuntime.Slot.classDefineMembers
    | Ast.ClassCallCheck -> Js.QuoteLang.LangIntrinsicsRuntime.Slot.classCallCheck
    | Ast.DerivedConstructorCheck -> Js.QuoteLang.LangIntrinsicsRuntime.Slot.derivedConstructorCheck
    | Ast.DefineAccessor -> Js.QuoteLang.LangIntrinsicsRuntime.Slot.defineAccessor
    | Ast.DefineData -> Js.QuoteLang.LangIntrinsicsRuntime.Slot.defineData
    | Ast.TemplateObject -> Js.QuoteLang.LangIntrinsicsRuntime.Slot.templateObject
    | Ast.ArrayRest -> Js.QuoteLang.LangIntrinsicsRuntime.Slot.arrayRest
    | Ast.ArrayAppend -> Js.QuoteLang.LangIntrinsicsRuntime.Slot.arrayAppend
    | Ast.SpreadAppend -> Js.QuoteLang.CoroutineLayout.ContextSlot.spreadAppend
    | Ast.CallWithThis -> failwith "Intrinsic.CallWithThis is a call form, not a function: JsAstToJsIR lowers it to a call with an explicit this"

/// Canonical FuncId of the top-level program body. Function stamping starts at 1.
let [<Literal>] ProgramFuncId = 0

/// The one canonical function name. Both tiers derive it from the JsIR FuncId,
/// so a rewritten (pruned/lifted) tree still names the same function.
let canonicalFunctionName (fn: FuncDef) =
    fn.Name |> Option.defaultValue (sprintf "<b4-fn-%d>" fn.FuncId)

let [<Literal>] ScriptFunctionName = "<script>"

/// The value of `fn.name`: the source name if the function has one, otherwise the
/// NamedEvaluation name inferred from its binding context. A *named* function
/// expression keeps its own name, so `Name` wins. THE one place both tiers ask
/// what a function is called at runtime — never re-derive this elsewhere.
let jsVisibleName (fn: FuncDef) : string option =
    match fn.Name with
    | Some _ as declared -> declared
    | None -> fn.InferredName

module Analysis =
    let rec exprNodeCount (expr: Expr) =
        match expr with
        | ELiteral _
        | EVar _
        | EThis
        | EGlobalThis
        | EIntrinsic _ -> 1
        | EObject props ->
            1 + (props |> List.sumBy (fun (_, v) -> exprNodeCount v))
        | EArray items
        | ESequence items ->
            1 + (items |> List.sumBy exprNodeCount)
        | EFunction fn ->
            1 + stmtListNodeCount fn.Body
        | ERead(baseExpr, PropertyKey.Computed key, _)
        | EDelete(baseExpr, PropertyKey.Computed key) ->
            1 + exprNodeCount baseExpr + exprNodeCount key
        | ERead(baseExpr, _, _)
        | EDelete(baseExpr, _) ->
            1 + exprNodeCount baseExpr
        | EWrite(baseExpr, PropertyKey.Computed key, value, _) ->
            1 + exprNodeCount baseExpr + exprNodeCount key + exprNodeCount value
        | EWrite(baseExpr, _, value, _) ->
            1 + exprNodeCount baseExpr + exprNodeCount value
        | ECall(target, thisArg, args, _, _) ->
            1
            + exprNodeCount target
            + (thisArg |> Option.map exprNodeCount |> Option.defaultValue 0)
            + (args |> List.sumBy exprNodeCount)
        | EBuiltinCall(_, args) ->
            1 + (args |> List.sumBy exprNodeCount)
        | EAwait(_, inner)
        | EYieldStar(_, inner)
        | ETypeOf inner
        | EUnary(_, inner) ->
            1 + exprNodeCount inner
        | EYield(_, inner) ->
            1 + (inner |> Option.map exprNodeCount |> Option.defaultValue 0)
        | EBinary(_, a, b)
        | EAssign(a, b)
        | EInstanceOf(a, b)
        | EIn(a, b) ->
            1 + exprNodeCount a + exprNodeCount b
        | EConditional(c, t, e) ->
            1 + exprNodeCount c + exprNodeCount t + exprNodeCount e

    and stmtNodeCount (stmt: Stmt) =
        match stmt with
        | SExpr expr -> 1 + exprNodeCount expr
        | SBlock body
        | SLabel(_, body)
        | SWith(_, body) -> 1 + stmtListNodeCount body
        | SVarDecl decls ->
            1 + (decls |> List.sumBy (fun d -> 1 + (d.Value |> Option.map exprNodeCount |> Option.defaultValue 0)))
        | SFunctionDecl(_, fn) ->
            1 + stmtListNodeCount fn.Body
        | SReturn value ->
            1 + (value |> Option.map exprNodeCount |> Option.defaultValue 0)
        | SThrow expr -> 1 + exprNodeCount expr
        | SIf(cond, thn, els) ->
            1 + exprNodeCount cond + stmtListNodeCount thn + (els |> Option.map stmtListNodeCount |> Option.defaultValue 0)
        | SBreak _
        | SContinue _ -> 1
        | STry(body, catchClause, finallyBody) ->
            1
            + stmtListNodeCount body
            + (catchClause |> Option.map (fun c -> stmtListNodeCount c.Body) |> Option.defaultValue 0)
            + (finallyBody |> Option.map stmtListNodeCount |> Option.defaultValue 0)
        | SSwitch(expr, cases) ->
            1 + exprNodeCount expr + (cases |> List.sumBy (fun c -> (c.Test |> Option.map exprNodeCount |> Option.defaultValue 0) + stmtListNodeCount c.Body))
        | SLoop(_, init, cond, step, body) ->
            1
            + (init |> Option.map stmtNodeCount |> Option.defaultValue 0)
            + (cond |> Option.map exprNodeCount |> Option.defaultValue 0)
            + (step |> Option.map exprNodeCount |> Option.defaultValue 0)
            + stmtListNodeCount body
        | SExportDefault expr -> 1 + exprNodeCount expr
        | SExportNamed names -> 1 + names.Length

    and stmtListNodeCount (stmts: Stmt list) =
        stmts |> List.sumBy stmtNodeCount

module Traversal =
    /// Every function declared directly in `stmts`, in JsIR declaration order.
    /// Nested function bodies are separate scopes: a function inside a collected
    /// function is NOT collected here (walk its body to reach those).
    let collectChildFunctions (stmts: Stmt list) : FuncDef list =
        let funcs = ResizeArray<FuncDef>()
        let rec walkExpr expr =
            match expr with
            | EFunction fn ->
                funcs.Add fn
            | EObject props ->
                props
                |> List.iter (fun (key, value) ->
                    match key with
                    | Computed keyExpr -> walkExpr keyExpr
                    | _ -> ()
                    walkExpr value)
            | EArray items
            | ESequence items ->
                items |> List.iter walkExpr
            | ERead(baseExpr, Computed key, _)
            | EDelete(baseExpr, Computed key) ->
                walkExpr baseExpr
                walkExpr key
            | ERead(baseExpr, _, _)
            | EDelete(baseExpr, _) ->
                walkExpr baseExpr
            | EWrite(baseExpr, Computed key, value, _) ->
                walkExpr baseExpr
                walkExpr key
                walkExpr value
            | EWrite(baseExpr, _, value, _) ->
                walkExpr baseExpr
                walkExpr value
            | ECall(ERead(baseExpr, Computed key, false), Some _, args, CallKind.Method, _) ->
                // The `this` argument aliases the receiver node; walk it once.
                walkExpr baseExpr
                walkExpr key
                args |> List.iter walkExpr
            | ECall(ERead(baseExpr, _, false), Some _, args, CallKind.Method, _) ->
                walkExpr baseExpr
                args |> List.iter walkExpr
            | ECall(target, thisArg, args, _, _) ->
                walkExpr target
                thisArg |> Option.iter walkExpr
                args |> List.iter walkExpr
            | EBuiltinCall(_, args) ->
                args |> List.iter walkExpr
            | EAwait(_, inner)
            | EYield(_, Some inner)
            | EYieldStar(_, inner)
            | EUnary(_, inner)
            | ETypeOf inner ->
                walkExpr inner
            | EBinary(_, a, b)
            | EAssign(a, b)
            | EInstanceOf(a, b)
            | EIn(a, b) ->
                walkExpr a
                walkExpr b
            | EConditional(cond, thn, els) ->
                walkExpr cond
                walkExpr thn
                walkExpr els
            | ELiteral _
            | EVar _
            | EThis
            | EGlobalThis
            | EIntrinsic _
            | EYield(_, None) -> ()
        let rec walkStmt stmt =
            match stmt with
            | SExpr expr
            | SThrow expr
            | SExportDefault expr ->
                walkExpr expr
            | SReturn value ->
                value |> Option.iter walkExpr
            | SBlock body
            | SLabel(_, body)
            | SWith(_, body) ->
                body |> List.iter walkStmt
            | SVarDecl decls ->
                decls |> List.iter (fun decl -> decl.Value |> Option.iter walkExpr)
            | SFunctionDecl(_, fn) ->
                funcs.Add fn
            | SIf(cond, thn, els) ->
                walkExpr cond
                thn |> List.iter walkStmt
                els |> Option.iter (List.iter walkStmt)
            | STry(body, catchClause, finallyBody) ->
                body |> List.iter walkStmt
                catchClause |> Option.iter (fun c -> c.Body |> List.iter walkStmt)
                finallyBody |> Option.iter (List.iter walkStmt)
            | SSwitch(expr, cases) ->
                walkExpr expr
                cases
                |> List.iter (fun case ->
                    case.Test |> Option.iter walkExpr
                    case.Body |> List.iter walkStmt)
            | SLoop(_, init, cond, step, body) ->
                init |> Option.iter walkStmt
                cond |> Option.iter walkExpr
                step |> Option.iter walkExpr
                body |> List.iter walkStmt
            | SBreak _
            | SContinue _
            | SExportNamed _ -> ()
        stmts |> List.iter walkStmt
        funcs |> List.ofSeq

module Pretty =
    let private propKey = function
        | Named name -> "." + name
        | Computed _ -> "[...]"
        | Private id -> sprintf "#%d" id

    let rec exprShape depth expr =
        if depth <= 0 then "..."
        else
            match expr with
            | ELiteral _ -> "Literal"
            | EVar name -> sprintf "Var(%s)" name
            | EThis -> "This"
            | EGlobalThis -> "GlobalThis"
            | EIntrinsic intrinsic -> sprintf "Intrinsic(%A)" intrinsic
            | EObject props -> sprintf "Object(%d)" props.Length
            | EArray elems -> sprintf "Array(%d)" elems.Length
            | EFunction fn -> sprintf "Function(%A,%d)" fn.Kind fn.Parameters.Length
            | ERead(baseExpr, key, opt) -> sprintf "Read(%s%s,%b)" (exprShape (depth - 1) baseExpr) (propKey key) opt
            | EWrite(baseExpr, key, _, strict) -> sprintf "Write(%s%s,%b)" (exprShape (depth - 1) baseExpr) (propKey key) strict
            | EDelete(baseExpr, key) -> sprintf "Delete(%s%s)" (exprShape (depth - 1) baseExpr) (propKey key)
            | ECall(target, _, args, kind, opt) -> sprintf "Call(%A,%b,%s,%d)" kind opt (exprShape (depth - 1) target) args.Length
            | EBuiltinCall(name, args) -> sprintf "Builtin(%s,%d)" name args.Length
            | EAwait(id, inner) -> sprintf "Await#%d(%s)" id (exprShape (depth - 1) inner)
            | EYield(id, inner) -> sprintf "Yield#%d(%s)" id (inner |> Option.map (exprShape (depth - 1)) |> Option.defaultValue "None")
            | EYieldStar(id, inner) -> sprintf "YieldStar#%d(%s)" id (exprShape (depth - 1) inner)
            | EUnary(_, inner) -> sprintf "Unary(%s)" (exprShape (depth - 1) inner)
            | EBinary(_, a, b) -> sprintf "Binary(%s,%s)" (exprShape (depth - 1) a) (exprShape (depth - 1) b)
            | EConditional(c, t, e) -> sprintf "Cond(%s,%s,%s)" (exprShape (depth - 1) c) (exprShape (depth - 1) t) (exprShape (depth - 1) e)
            | EAssign(a, b) -> sprintf "Assign(%s,%s)" (exprShape (depth - 1) a) (exprShape (depth - 1) b)
            | ESequence items -> sprintf "Sequence(%d)" items.Length
            | ETypeOf inner -> sprintf "TypeOf(%s)" (exprShape (depth - 1) inner)
            | EInstanceOf(a, b) -> sprintf "InstanceOf(%s,%s)" (exprShape (depth - 1) a) (exprShape (depth - 1) b)
            | EIn(a, b) -> sprintf "In(%s,%s)" (exprShape (depth - 1) a) (exprShape (depth - 1) b)

    let stmtShape depth stmt =
        if depth <= 0 then "..."
        else
            match stmt with
            | SExpr expr -> sprintf "Expr(%s)" (exprShape (depth - 1) expr)
            | SBlock body -> sprintf "Block(%d)" body.Length
            | SVarDecl decls -> sprintf "VarDecl(%d)" decls.Length
            | SFunctionDecl(name, fn) -> sprintf "FunctionDecl(%s,%A)" name fn.Kind
            | SReturn value -> sprintf "Return(%b)" value.IsSome
            | SThrow _ -> "Throw"
            | SIf _ -> "If"
            | SBreak label -> sprintf "Break(%A)" label
            | SContinue label -> sprintf "Continue(%A)" label
            | SLabel(name, _) -> sprintf "Label(%s)" name
            | STry _ -> "Try"
            | SSwitch(_, cases) -> sprintf "Switch(%d)" cases.Length
            | SLoop(kind, _, _, _, _) -> sprintf "Loop(%A)" kind
            | SWith _ -> "With"
            | SExportDefault _ -> "ExportDefault"
            | SExportNamed names -> sprintf "ExportNamed(%d)" names.Length
