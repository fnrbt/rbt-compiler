module Js.Compile.BaselineIR

open Js.Lang.Ast

/// Baseline-v2 should execute a resolved, explicit representation.
/// This IR is intentionally small and execution-oriented:
/// - names are resolved before codegen
/// - scopes/environments are explicit
/// - no optimizer-oriented structure
/// - no dependency on JsIR or HL

type SlotId = int

type ScopeId = int

type BindingKind =
    | Parameter
    | Var
    | Let
    | Const
    | FunctionName
    | Catch

type NameRef =
    | Local of slot: SlotId
    | Capture of depth: int * slot: SlotId
    | Global of name: string

type Literal =
    | Number of float
    | String of string
    | Bool of bool
    | Null
    | Undefined

type ScopeLayout = {
    ScopeId: ScopeId
    ParentScopeId: ScopeId option
    Slots: (string * SlotId * BindingKind) list
    NeedsEnvironment: bool
}

type PropertyKey =
    | Named of string
    | Computed of Expr

and Expr =
    | Literal of Literal
    | This
    | Read of NameRef
    | Unary of UnaryOp * Expr
    | Binary of BinOp * Expr * Expr
    | LoadProp of Expr * PropertyKey
    | Call of callee: Expr * thisArg: Expr option * args: Expr list
    | Construct of callee: Expr * args: Expr list
    | ObjectLit of (PropertyKey * Expr) list
    | ArrayLit of Expr list
    | AssignName of NameRef * Expr
    | StoreProp of Expr * PropertyKey * Expr
    | Update of UnaryOp * Expr
    | Conditional of Expr * Expr * Expr
    | Function of FunctionDef
    | Sequence of Expr list
    | Await of Expr
    | Yield of Expr option

and VarDecl = {
    Name: string
    Slot: SlotId
    Kind: BindingKind
    Init: Expr option
}

and FunctionDef = {
    Name: string option
    Parameters: (string * SlotId) list
    RestParameter: (string * SlotId) option
    Scope: ScopeLayout
    Body: Stmt list
    UsesDynamicScope: bool
    IsAsync: bool
    IsGenerator: bool
}

and CatchClause = {
    BindingName: string option
    BindingSlot: SlotId option
    Scope: ScopeLayout
    Body: Stmt list
}

and SwitchCase = {
    Test: Expr option
    Body: Stmt list
}

and Stmt =
    | VarDecls of VarDecl list
    | ExprStmt of Expr
    | Block of ScopeLayout * Stmt list
    | If of Expr * Stmt list * Stmt list option
    | While of Expr * Stmt list
    | DoWhile of Stmt list * Expr
    | For of init: Stmt option * cond: Expr option * step: Expr option * body: Stmt list
    | ForIn of binding: NameRef * source: Expr * body: Stmt list
    | ForOf of binding: NameRef * source: Expr * body: Stmt list
    | FunctionDecl of VarDecl * FunctionDef
    | Return of Expr option
    | Break of string option
    | Continue of string option
    | Label of string * Stmt list
    | Throw of Expr
    | Try of body: Stmt list * catchClause: CatchClause option * finallyBody: Stmt list option
    | Switch of Expr * SwitchCase list
    | Empty

type Program = {
    TopScope: ScopeLayout
    Body: Stmt list
    IsStrict: bool
}

module Pretty =
    let private bindingKind = function
        | Parameter -> "param"
        | Var -> "var"
        | Let -> "let"
        | Const -> "const"
        | FunctionName -> "func"
        | Catch -> "catch"

    let private nameRef = function
        | Local slot -> sprintf "local[%d]" slot
        | Capture(depth, slot) -> sprintf "capture[%d,%d]" depth slot
        | Global name -> sprintf "global[%s]" name

    let rec private expr = function
        | Literal(Number n) -> string n
        | Literal(String s) -> sprintf "%A" s
        | Literal(Bool b) -> if b then "true" else "false"
        | Literal Null -> "null"
        | Literal Undefined -> "undefined"
        | This -> "this"
        | Read r -> nameRef r
        | Unary(op, e) -> sprintf "(%A %s)" op (expr e)
        | Binary(op, a, b) -> sprintf "(%s %A %s)" (expr a) op (expr b)
        | LoadProp(obj, Named name) -> sprintf "%s.%s" (expr obj) name
        | LoadProp(obj, Computed key) -> sprintf "%s[%s]" (expr obj) (expr key)
        | Call(callee, thisArg, args) ->
            let thisText =
                thisArg
                |> Option.map (expr >> sprintf " this=%s")
                |> Option.defaultValue ""
            sprintf "call(%s%s; %s)" (expr callee) thisText (args |> List.map expr |> String.concat ", ")
        | Construct(callee, args) ->
            sprintf "new %s(%s)" (expr callee) (args |> List.map expr |> String.concat ", ")
        | ObjectLit props ->
            let renderProp (k, v) =
                match k with
                | Named name -> sprintf "%s: %s" name (expr v)
                | Computed key -> sprintf "[%s]: %s" (expr key) (expr v)
            sprintf "{%s}" (props |> List.map renderProp |> String.concat "; ")
        | ArrayLit items -> sprintf "[%s]" (items |> List.map expr |> String.concat ", ")
        | AssignName(target, value) -> sprintf "%s = %s" (nameRef target) (expr value)
        | StoreProp(obj, Named name, value) -> sprintf "%s.%s = %s" (expr obj) name (expr value)
        | StoreProp(obj, Computed key, value) -> sprintf "%s[%s] = %s" (expr obj) (expr key) (expr value)
        | Update(op, target) -> sprintf "%A %s" op (expr target)
        | Conditional(cond, thn, els) -> sprintf "(%s ? %s : %s)" (expr cond) (expr thn) (expr els)
        | Function fn -> sprintf "<function %s>" (fn.Name |> Option.defaultValue "<anon>")
        | Sequence exprs -> sprintf "(%s)" (exprs |> List.map expr |> String.concat ", ")
        | Await e -> sprintf "await %s" (expr e)
        | Yield None -> "yield"
        | Yield(Some e) -> sprintf "yield %s" (expr e)

    let private scope (layout: ScopeLayout) =
        let slots =
            layout.Slots
            |> List.map (fun (name, slot, kind) -> sprintf "%s@%d:%s" name slot (bindingKind kind))
            |> String.concat ", "
        sprintf "scope#%d(parent=%s env=%b [%s])"
            layout.ScopeId
            (layout.ParentScopeId |> Option.map string |> Option.defaultValue "-")
            layout.NeedsEnvironment
            slots

    let rec private stmt indent = function
        | VarDecls decls ->
            decls
            |> List.map (fun d ->
                let init = d.Init |> Option.map (fun e -> " = " + expr e) |> Option.defaultValue ""
                sprintf "%s%s %s@%d%s" indent (bindingKind d.Kind) d.Name d.Slot init)
            |> String.concat "\n"
        | ExprStmt e -> sprintf "%sexpr %s" indent (expr e)
        | Block(layout, body) ->
            sprintf "%sblock %s\n%s" indent (scope layout) (stmtList (indent + "  ") body)
        | If(cond, thn, els) ->
            let elseText =
                els
                |> Option.map (fun s -> "\n" + indent + "else\n" + stmtList (indent + "  ") s)
                |> Option.defaultValue ""
            sprintf "%sif %s\n%s%s" indent (expr cond) (stmtList (indent + "  ") thn) elseText
        | While(cond, body) -> sprintf "%swhile %s\n%s" indent (expr cond) (stmtList (indent + "  ") body)
        | DoWhile(body, cond) ->
            sprintf "%sdowhile\n%s\n%scond %s" indent (stmtList (indent + "  ") body) indent (expr cond)
        | For(init, cond, step, body) ->
            let initText = init |> Option.map (stmt "") |> Option.defaultValue "-"
            let condText = cond |> Option.map expr |> Option.defaultValue "-"
            let stepText = step |> Option.map expr |> Option.defaultValue "-"
            sprintf "%sfor init=[%s] cond=[%s] step=[%s]\n%s"
                indent initText condText stepText (stmtList (indent + "  ") body)
        | ForIn(binding, source, body) ->
            sprintf "%sfor-in %s in %s\n%s" indent (nameRef binding) (expr source) (stmtList (indent + "  ") body)
        | ForOf(binding, source, body) ->
            sprintf "%sfor-of %s of %s\n%s" indent (nameRef binding) (expr source) (stmtList (indent + "  ") body)
        | FunctionDecl(decl, fn) ->
            sprintf "%sfunction %s@%d -> %s" indent decl.Name decl.Slot (funcDef (indent + "  ") fn)
        | Return None -> sprintf "%sreturn" indent
        | Return(Some e) -> sprintf "%sreturn %s" indent (expr e)
        | Break label -> sprintf "%sbreak%s" indent (label |> Option.map (sprintf " %s") |> Option.defaultValue "")
        | Continue label -> sprintf "%scontinue%s" indent (label |> Option.map (sprintf " %s") |> Option.defaultValue "")
        | Label(name, body) -> sprintf "%slabel %s\n%s" indent name (stmtList (indent + "  ") body)
        | Throw e -> sprintf "%sthrow %s" indent (expr e)
        | Try(body, catchClause, finallyBody) ->
            let catchText =
                catchClause
                |> Option.map (fun c -> sprintf "\n%scatch %A %s\n%s" indent c.BindingName (scope c.Scope) (stmtList (indent + "  ") c.Body))
                |> Option.defaultValue ""
            let finallyText =
                finallyBody
                |> Option.map (fun s -> sprintf "\n%sfinally\n%s" indent (stmtList (indent + "  ") s))
                |> Option.defaultValue ""
            sprintf "%stry\n%s%s%s" indent (stmtList (indent + "  ") body) catchText finallyText
        | Switch(expr', cases) ->
            let caseText =
                cases
                |> List.map (fun c ->
                    let head = c.Test |> Option.map expr |> Option.defaultValue "default"
                    sprintf "%scase %s\n%s" indent head (stmtList (indent + "  ") c.Body))
                |> String.concat "\n"
            sprintf "%sswitch %s\n%s" indent (expr expr') caseText
        | Empty -> sprintf "%sempty" indent

    and private stmtList indent stmts =
        stmts |> List.map (stmt indent) |> String.concat "\n"

    and private funcDef indent (fn: FunctionDef) =
        sprintf "%s %s\n%s"
            (fn.Name |> Option.defaultValue "<anon>")
            (scope fn.Scope)
            (stmtList indent fn.Body)

    let program (prog: Program) =
        sprintf "program strict=%b %s\n%s"
            prog.IsStrict
            (scope prog.TopScope)
            (stmtList "  " prog.Body)

    let exprDebug (value: Expr) = expr value
    let stmtDebug indent (value: Stmt) = stmt indent value
