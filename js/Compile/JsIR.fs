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
    FrameOrigin: Js.IR.FrameState.FrameSlotOrigin option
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

/// Canonical FuncId of the top-level program body. Function stamping starts at 1.
let [<Literal>] ProgramFuncId = 0

/// The value of `fn.name`: the source name if the function has one, otherwise the
/// NamedEvaluation name inferred from its binding context. A *named* function
/// expression keeps its own name, so `Name` wins. THE one place both tiers ask
/// what a function is called at runtime — never re-derive this elsewhere.
/// JS_SUSPEND=activation|osr (docs/SUSPENSION-DESIGN.md, stage S4): which mechanism
/// `await` in an async function compiles to. `activation`: the async function is a
/// suspendable function of the baseline tier, like a generator, driven by
/// CoroutineRuntime `asyncStep`. `osr`: the await-OSR path (slice, recompile through
/// CPS, frame origins), which stays in the tree until stage S5. Read at every
/// compile, so a test can switch it.
let suspendOnActivationsDefault = true
let suspendOnActivations () =
    match System.Environment.GetEnvironmentVariable("JS_SUSPEND") with
    | "activation" -> true
    | "osr" -> false
    | _ -> suspendOnActivationsDefault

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
    let undefinedExpr = ELiteral LUndefined

    /// Every function declared directly in `stmts`, in JsIR declaration order.
    /// Nested function bodies are separate scopes: a function inside a collected
    /// function is NOT collected here (walk its body to reach those).
    ///
    /// THE canonical child-function walk. Both the frame-state analysis and the
    /// OSR resume-entry rewrite consume this, so neither can drift from the other.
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

    let rec exprContainsFunction (pred: FuncDef -> bool) (expr: Expr) =
        match expr with
        | EFunction fn ->
            pred fn || stmtListContainsFunction pred fn.Body
        | EObject props ->
            props
            |> List.exists (fun (key, value) ->
                let keyHas =
                    match key with
                    | Computed keyExpr -> exprContainsFunction pred keyExpr
                    | _ -> false
                keyHas || exprContainsFunction pred value)
        | EArray items
        | ESequence items ->
            items |> List.exists (exprContainsFunction pred)
        | ERead(baseExpr, Computed key, _)
        | EDelete(baseExpr, Computed key) ->
            exprContainsFunction pred baseExpr || exprContainsFunction pred key
        | ERead(baseExpr, _, _)
        | EDelete(baseExpr, _) ->
            exprContainsFunction pred baseExpr
        | EWrite(baseExpr, Computed key, value, _) ->
            exprContainsFunction pred baseExpr || exprContainsFunction pred key || exprContainsFunction pred value
        | EWrite(baseExpr, _, value, _) ->
            exprContainsFunction pred baseExpr || exprContainsFunction pred value
        | ECall(targetExpr, thisArg, args, _, _) ->
            exprContainsFunction pred targetExpr
            || (thisArg |> Option.exists (exprContainsFunction pred))
            || (args |> List.exists (exprContainsFunction pred))
        | EBuiltinCall(_, args) ->
            args |> List.exists (exprContainsFunction pred)
        | EAwait(_, inner)
        | EYieldStar(_, inner)
        | EUnary(_, inner)
        | ETypeOf inner ->
            exprContainsFunction pred inner
        | EYield(_, inner) ->
            inner |> Option.exists (exprContainsFunction pred)
        | EBinary(_, a, b)
        | EAssign(a, b)
        | EInstanceOf(a, b)
        | EIn(a, b) ->
            exprContainsFunction pred a || exprContainsFunction pred b
        | EConditional(c, t, e) ->
            exprContainsFunction pred c || exprContainsFunction pred t || exprContainsFunction pred e
        | ELiteral _
        | EVar _
        | EThis
        | EGlobalThis ->
            false

    and stmtContainsFunction (pred: FuncDef -> bool) (stmt: Stmt) =
        match stmt with
        | SFunctionDecl(_, fn) ->
            pred fn || stmtListContainsFunction pred fn.Body
        | SExpr expr
        | SThrow expr
        | SExportDefault expr ->
            exprContainsFunction pred expr
        | SReturn value ->
            value |> Option.exists (exprContainsFunction pred)
        | SVarDecl decls ->
            decls |> List.exists (fun decl -> decl.Value |> Option.exists (exprContainsFunction pred))
        | SBlock body
        | SLabel(_, body)
        | SWith(_, body) ->
            stmtListContainsFunction pred body
        | SIf(cond, thn, els) ->
            exprContainsFunction pred cond
            || stmtListContainsFunction pred thn
            || (els |> Option.exists (stmtListContainsFunction pred))
        | STry(body, catchClause, finallyBody) ->
            stmtListContainsFunction pred body
            || (catchClause |> Option.exists (fun c -> stmtListContainsFunction pred c.Body))
            || (finallyBody |> Option.exists (stmtListContainsFunction pred))
        | SSwitch(expr, cases) ->
            exprContainsFunction pred expr
            || (cases |> List.exists (fun c -> (c.Test |> Option.exists (exprContainsFunction pred)) || stmtListContainsFunction pred c.Body))
        | SLoop(_, init, cond, step, body) ->
            (init |> Option.exists (stmtContainsFunction pred))
            || (cond |> Option.exists (exprContainsFunction pred))
            || (step |> Option.exists (exprContainsFunction pred))
            || stmtListContainsFunction pred body
        | SBreak _
        | SContinue _
        | SExportNamed _ ->
            false

    and stmtListContainsFunction pred stmts =
        stmts |> List.exists (stmtContainsFunction pred)

    /// Does this subtree contain the suspension node stamped with `siteId`?
    /// Identity is read straight off the node: no walk-order counting, no
    /// ordinal threading. Nested function bodies are separate scopes, so a site
    /// inside an `EFunction` is not "contained" by the enclosing function.
    let rec exprContainsAwaitSite (siteId: int) (expr: Expr) =
        match expr with
        | EAwait(id, inner)
        | EYieldStar(id, inner) ->
            id = siteId || exprContainsAwaitSite siteId inner
        | EYield(id, inner) ->
            id = siteId || (inner |> Option.exists (exprContainsAwaitSite siteId))
        | EObject props ->
            props
            |> List.exists (fun (key, value) ->
                (match key with
                 | Computed keyExpr -> exprContainsAwaitSite siteId keyExpr
                 | _ -> false)
                || exprContainsAwaitSite siteId value)
        | EArray items
        | ESequence items ->
            items |> List.exists (exprContainsAwaitSite siteId)
        | ERead(baseExpr, Computed key, _)
        | EDelete(baseExpr, Computed key) ->
            exprContainsAwaitSite siteId baseExpr || exprContainsAwaitSite siteId key
        | ERead(baseExpr, _, _)
        | EDelete(baseExpr, _) ->
            exprContainsAwaitSite siteId baseExpr
        | EWrite(baseExpr, Computed key, value, _) ->
            exprContainsAwaitSite siteId baseExpr
            || exprContainsAwaitSite siteId key
            || exprContainsAwaitSite siteId value
        | EWrite(baseExpr, _, value, _) ->
            exprContainsAwaitSite siteId baseExpr || exprContainsAwaitSite siteId value
        | ECall(ERead(baseExpr, key, false), Some _, args, CallKind.Method, _) ->
            // The `this` argument aliases the receiver node; scan the receiver once.
            exprContainsAwaitSite siteId baseExpr
            || (match key with Computed keyExpr -> exprContainsAwaitSite siteId keyExpr | _ -> false)
            || (args |> List.exists (exprContainsAwaitSite siteId))
        | ECall(targetExpr, thisArg, args, _, _) ->
            exprContainsAwaitSite siteId targetExpr
            || (thisArg |> Option.exists (exprContainsAwaitSite siteId))
            || (args |> List.exists (exprContainsAwaitSite siteId))
        | EBuiltinCall(_, args) ->
            args |> List.exists (exprContainsAwaitSite siteId)
        | EUnary(_, inner)
        | ETypeOf inner ->
            exprContainsAwaitSite siteId inner
        | EBinary(_, a, b)
        | EAssign(a, b)
        | EInstanceOf(a, b)
        | EIn(a, b) ->
            exprContainsAwaitSite siteId a || exprContainsAwaitSite siteId b
        | EConditional(c, t, e) ->
            exprContainsAwaitSite siteId c
            || exprContainsAwaitSite siteId t
            || exprContainsAwaitSite siteId e
        | EFunction _
        | ELiteral _
        | EVar _
        | EThis
        | EGlobalThis -> false

    let rec stmtContainsAwaitSite (siteId: int) (stmt: Stmt) =
        match stmt with
        | SExpr expr
        | SThrow expr
        | SExportDefault expr ->
            exprContainsAwaitSite siteId expr
        | SReturn value ->
            value |> Option.exists (exprContainsAwaitSite siteId)
        | SVarDecl decls ->
            decls |> List.exists (fun decl -> decl.Value |> Option.exists (exprContainsAwaitSite siteId))
        | SBlock body
        | SLabel(_, body)
        | SWith(_, body) ->
            stmtListContainsAwaitSite siteId body
        | SIf(cond, thn, els) ->
            exprContainsAwaitSite siteId cond
            || stmtListContainsAwaitSite siteId thn
            || (els |> Option.exists (stmtListContainsAwaitSite siteId))
        | STry(body, catchClause, finallyBody) ->
            stmtListContainsAwaitSite siteId body
            || (catchClause |> Option.exists (fun c -> stmtListContainsAwaitSite siteId c.Body))
            || (finallyBody |> Option.exists (stmtListContainsAwaitSite siteId))
        | SSwitch(expr, cases) ->
            exprContainsAwaitSite siteId expr
            || (cases
                |> List.exists (fun c ->
                    (c.Test |> Option.exists (exprContainsAwaitSite siteId))
                    || stmtListContainsAwaitSite siteId c.Body))
        | SLoop(_, init, cond, step, body) ->
            (init |> Option.exists (stmtContainsAwaitSite siteId))
            || (cond |> Option.exists (exprContainsAwaitSite siteId))
            || stmtListContainsAwaitSite siteId body
            || (step |> Option.exists (exprContainsAwaitSite siteId))
        | SFunctionDecl _
        | SBreak _
        | SContinue _
        | SExportNamed _ ->
            false

    and stmtListContainsAwaitSite (siteId: int) (stmts: Stmt list) =
        stmts |> List.exists (stmtContainsAwaitSite siteId)

    let rec private mapFirstExprChildContainingAwaitSite siteId mapChild expr =
        let tryMap child =
            if exprContainsAwaitSite siteId child then Some(mapChild child) else None

        let mapList items =
            let rec loop prefix remaining =
                match remaining with
                | [] -> List.rev prefix
                | item :: tail ->
                    match tryMap item with
                    | Some mapped -> (List.rev prefix) @ (mapped :: tail)
                    | None -> loop (item :: prefix) tail
            loop [] items

        let mapPropList props =
            let rec loop prefix remaining =
                match remaining with
                | [] -> List.rev prefix
                | (key, value) :: tail ->
                    let mappedKey =
                        match key with
                        | Computed keyExpr -> tryMap keyExpr |> Option.map (fun mapped -> Computed mapped, value)
                        | _ -> None
                    match mappedKey with
                    | Some entry -> (List.rev prefix) @ (entry :: tail)
                    | None ->
                        match tryMap value with
                        | Some mapped -> (List.rev prefix) @ ((key, mapped) :: tail)
                        | None -> loop ((key, value) :: prefix) tail
            loop [] props

        match expr with
        | EObject props -> EObject(mapPropList props)
        | EArray items -> EArray(mapList items)
        | ESequence items -> ESequence(mapList items)
        | ERead(baseExpr, Computed key, opt) ->
            match tryMap baseExpr with
            | Some mapped -> ERead(mapped, Computed key, opt)
            | None ->
                match tryMap key with
                | Some mapped -> ERead(baseExpr, Computed mapped, opt)
                | None -> expr
        | ERead(baseExpr, key, opt) ->
            match tryMap baseExpr with
            | Some mapped -> ERead(mapped, key, opt)
            | None -> expr
        | EDelete(baseExpr, Computed key) ->
            match tryMap baseExpr with
            | Some mapped -> EDelete(mapped, Computed key)
            | None ->
                match tryMap key with
                | Some mapped -> EDelete(baseExpr, Computed mapped)
                | None -> expr
        | EDelete(baseExpr, key) ->
            match tryMap baseExpr with
            | Some mapped -> EDelete(mapped, key)
            | None -> expr
        | EWrite(baseExpr, Computed key, value, strict) ->
            match tryMap baseExpr with
            | Some mapped -> EWrite(mapped, Computed key, value, strict)
            | None ->
                match tryMap key with
                | Some mapped -> EWrite(baseExpr, Computed mapped, value, strict)
                | None ->
                    match tryMap value with
                    | Some mapped -> EWrite(baseExpr, Computed key, mapped, strict)
                    | None -> expr
        | EWrite(baseExpr, key, value, strict) ->
            match tryMap baseExpr with
            | Some mapped -> EWrite(mapped, key, value, strict)
            | None ->
                match tryMap value with
                | Some mapped -> EWrite(baseExpr, key, mapped, strict)
                | None -> expr
        | ECall(ERead(baseExpr, Computed key, false), Some thisArg, args, CallKind.Method, opt) ->
            match tryMap baseExpr with
            | Some mapped -> ECall(ERead(mapped, Computed key, false), Some thisArg, args, CallKind.Method, opt)
            | None ->
                match tryMap key with
                | Some mapped -> ECall(ERead(baseExpr, Computed mapped, false), Some thisArg, args, CallKind.Method, opt)
                | None ->
                    ECall(ERead(baseExpr, Computed key, false), Some thisArg, mapList args, CallKind.Method, opt)
        | ECall(ERead(baseExpr, key, false), Some thisArg, args, CallKind.Method, opt) ->
            match tryMap baseExpr with
            | Some mapped -> ECall(ERead(mapped, key, false), Some thisArg, args, CallKind.Method, opt)
            | None ->
                ECall(ERead(baseExpr, key, false), Some thisArg, mapList args, CallKind.Method, opt)
        | ECall(targetExpr, thisArg, args, kind, opt) ->
            match tryMap targetExpr with
            | Some mapped -> ECall(mapped, thisArg, args, kind, opt)
            | None ->
                match thisArg with
                | Some thisExpr ->
                    match tryMap thisExpr with
                    | Some mapped -> ECall(targetExpr, Some mapped, args, kind, opt)
                    | None -> ECall(targetExpr, thisArg, mapList args, kind, opt)
                | None ->
                    ECall(targetExpr, thisArg, mapList args, kind, opt)
        | EBuiltinCall(name, args) -> EBuiltinCall(name, mapList args)
        | EAwait(id, inner) ->
            match tryMap inner with
            | Some mapped -> EAwait(id, mapped)
            | None -> expr
        | EYield(id, inner) ->
            match inner with
            | Some value ->
                match tryMap value with
                | Some mapped -> EYield(id, Some mapped)
                | None -> expr
            | None -> expr
        | EYieldStar(id, inner) ->
            match tryMap inner with
            | Some mapped -> EYieldStar(id, mapped)
            | None -> expr
        | EUnary(op, inner) ->
            match tryMap inner with
            | Some mapped -> EUnary(op, mapped)
            | None -> expr
        | ETypeOf inner ->
            match tryMap inner with
            | Some mapped -> ETypeOf mapped
            | None -> expr
        | EBinary(op, a, b) ->
            match tryMap a with
            | Some mapped -> EBinary(op, mapped, b)
            | None ->
                match tryMap b with
                | Some mapped -> EBinary(op, a, mapped)
                | None -> expr
        | EAssign(a, b) ->
            match tryMap a with
            | Some mapped -> EAssign(mapped, b)
            | None ->
                match tryMap b with
                | Some mapped -> EAssign(a, mapped)
                | None -> expr
        | EInstanceOf(a, b) ->
            match tryMap a with
            | Some mapped -> EInstanceOf(mapped, b)
            | None ->
                match tryMap b with
                | Some mapped -> EInstanceOf(a, mapped)
                | None -> expr
        | EIn(a, b) ->
            match tryMap a with
            | Some mapped -> EIn(mapped, b)
            | None ->
                match tryMap b with
                | Some mapped -> EIn(a, mapped)
                | None -> expr
        | EConditional(c, t, e) ->
            match tryMap c with
            | Some mapped -> EConditional(mapped, t, e)
            | None ->
                match tryMap t with
                | Some mapped -> EConditional(c, mapped, e)
                | None ->
                    match tryMap e with
                    | Some mapped -> EConditional(c, t, mapped)
                    | None -> expr
        | EFunction _
        | ELiteral _
        | EVar _
        | EThis
        | EGlobalThis ->
            expr

    /// Drop the already-evaluated prefix of a comma sequence, keeping the
    /// suffix from the suspension node `siteId` onwards.
    let rec sliceSequencePrefixAtAwaitSite siteId expr =
        match expr with
        | ESequence items ->
            let rec loop prefix remaining =
                match remaining with
                | [] -> List.rev prefix
                | item :: tail ->
                    if exprContainsAwaitSite siteId item then
                        (List.rev prefix) @ ((sliceSequencePrefixAtAwaitSite siteId item) :: tail)
                    else
                        loop prefix tail
            match loop [] items with
            | [] -> undefinedExpr
            | [single] -> single
            | kept -> ESequence kept
        | EAwait(id, inner) ->
            if exprContainsAwaitSite siteId inner then EAwait(id, sliceSequencePrefixAtAwaitSite siteId inner) else expr
        | _ ->
            mapFirstExprChildContainingAwaitSite siteId (sliceSequencePrefixAtAwaitSite siteId) expr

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
