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

type Expr =
    | ELiteral of Literal
    | EVar of string
    | EThis
    | EGlobalThis
    | EObject of (PropertyKey * Expr) list
    | EArray of Expr list
    | EFunction of FuncDef
    | ERead of baseExpr: Expr * key: PropertyKey * isOptional: bool
    | EWrite of baseExpr: Expr * key: PropertyKey * value: Expr * isStrict: bool
    | EDelete of baseExpr: Expr * key: PropertyKey
    | ECall of target: Expr * thisArg: Expr option * args: Expr list * kind: CallKind * isOptional: bool
    | EBuiltinCall of name: string * args: Expr list
    | EAwait of Expr
    | EYield of Expr option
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
    Name: string option
    SelfBinding: string option
    Kind: FuncKind
    Parameters: string list
    RestParameter: string option
    Body: Stmt list
    IsStrict: bool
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

module Analysis =
    let rec exprNodeCount (expr: Expr) =
        match expr with
        | ELiteral _
        | EVar _
        | EThis
        | EGlobalThis -> 1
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
        | EAwait inner
        | ETypeOf inner
        | EUnary(_, inner) ->
            1 + exprNodeCount inner
        | EYield inner ->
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
            | EObject props -> sprintf "Object(%d)" props.Length
            | EArray elems -> sprintf "Array(%d)" elems.Length
            | EFunction fn -> sprintf "Function(%A,%d)" fn.Kind fn.Parameters.Length
            | ERead(baseExpr, key, opt) -> sprintf "Read(%s%s,%b)" (exprShape (depth - 1) baseExpr) (propKey key) opt
            | EWrite(baseExpr, key, _, strict) -> sprintf "Write(%s%s,%b)" (exprShape (depth - 1) baseExpr) (propKey key) strict
            | EDelete(baseExpr, key) -> sprintf "Delete(%s%s)" (exprShape (depth - 1) baseExpr) (propKey key)
            | ECall(target, _, args, kind, opt) -> sprintf "Call(%A,%b,%s,%d)" kind opt (exprShape (depth - 1) target) args.Length
            | EBuiltinCall(name, args) -> sprintf "Builtin(%s,%d)" name args.Length
            | EAwait inner -> sprintf "Await(%s)" (exprShape (depth - 1) inner)
            | EYield inner -> sprintf "Yield(%s)" (inner |> Option.map (exprShape (depth - 1)) |> Option.defaultValue "None")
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
