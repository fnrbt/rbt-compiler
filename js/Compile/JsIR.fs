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
    | EYieldStar of Expr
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
        | EYieldStar inner ->
            1 + exprNodeCount inner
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
        | EAwait inner
        | EUnary(_, inner)
        | ETypeOf inner ->
            exprContainsFunction pred inner
        | EYield inner ->
            inner |> Option.exists (exprContainsFunction pred)
        | EYieldStar inner ->
            exprContainsFunction pred inner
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

    let rec exprContainsAwaitOrdinal ordinal next expr =
        match expr with
        | EAwait inner ->
            let found, next = exprContainsAwaitOrdinal ordinal next inner
            if found then
                true, next
            elif next = ordinal then
                true, next + 1
            else
                false, next + 1
        | EObject props ->
            props
            |> List.fold (fun (found, next) (key, value) ->
                if found then
                    found, next
                else
                    let found, next =
                        match key with
                        | Computed keyExpr -> exprContainsAwaitOrdinal ordinal next keyExpr
                        | _ -> false, next
                    if found then found, next else exprContainsAwaitOrdinal ordinal next value)
                (false, next)
        | EArray items
        | ESequence items ->
            items
            |> List.fold (fun (found, next) item ->
                if found then found, next else exprContainsAwaitOrdinal ordinal next item)
                (false, next)
        | ERead(baseExpr, Computed key, _)
        | EDelete(baseExpr, Computed key) ->
            let found, next = exprContainsAwaitOrdinal ordinal next baseExpr
            if found then found, next else exprContainsAwaitOrdinal ordinal next key
        | ERead(baseExpr, _, _)
        | EDelete(baseExpr, _) ->
            exprContainsAwaitOrdinal ordinal next baseExpr
        | EWrite(baseExpr, Computed key, value, _) ->
            let found, next = exprContainsAwaitOrdinal ordinal next baseExpr
            let found, next = if found then found, next else exprContainsAwaitOrdinal ordinal next key
            if found then found, next else exprContainsAwaitOrdinal ordinal next value
        | EWrite(baseExpr, _, value, _) ->
            let found, next = exprContainsAwaitOrdinal ordinal next baseExpr
            if found then found, next else exprContainsAwaitOrdinal ordinal next value
        | ECall(ERead(baseExpr, Computed key, false), Some _, args, CallKind.Method, _) ->
            let found, next = exprContainsAwaitOrdinal ordinal next baseExpr
            let found, next = if found then found, next else exprContainsAwaitOrdinal ordinal next key
            if found then
                found, next
            else
                args
                |> List.fold (fun (found, next) arg ->
                    if found then found, next else exprContainsAwaitOrdinal ordinal next arg)
                    (false, next)
        | ECall(ERead(baseExpr, _, false), Some _, args, CallKind.Method, _) ->
            let found, next = exprContainsAwaitOrdinal ordinal next baseExpr
            if found then
                found, next
            else
                args
                |> List.fold (fun (found, next) arg ->
                    if found then found, next else exprContainsAwaitOrdinal ordinal next arg)
                    (false, next)
        | ECall(targetExpr, thisArg, args, _, _) ->
            let found, next = exprContainsAwaitOrdinal ordinal next targetExpr
            let found, next =
                if found then
                    found, next
                else
                    thisArg
                    |> Option.map (exprContainsAwaitOrdinal ordinal next)
                    |> Option.defaultValue (false, next)
            if found then
                found, next
            else
                args
                |> List.fold (fun (found, next) arg ->
                    if found then found, next else exprContainsAwaitOrdinal ordinal next arg)
                    (false, next)
        | EBuiltinCall(_, args) ->
            args
            |> List.fold (fun (found, next) arg ->
                if found then found, next else exprContainsAwaitOrdinal ordinal next arg)
                (false, next)
        | EYield inner ->
            inner
            |> Option.map (exprContainsAwaitOrdinal ordinal next)
            |> Option.defaultValue (false, next)
        | EYieldStar inner ->
            exprContainsAwaitOrdinal ordinal next inner
        | EUnary(_, inner)
        | ETypeOf inner ->
            exprContainsAwaitOrdinal ordinal next inner
        | EBinary(_, a, b)
        | EAssign(a, b)
        | EInstanceOf(a, b)
        | EIn(a, b) ->
            let found, next = exprContainsAwaitOrdinal ordinal next a
            if found then found, next else exprContainsAwaitOrdinal ordinal next b
        | EConditional(c, t, e) ->
            let found, next = exprContainsAwaitOrdinal ordinal next c
            let found, next = if found then found, next else exprContainsAwaitOrdinal ordinal next t
            if found then found, next else exprContainsAwaitOrdinal ordinal next e
        | EFunction _
        | ELiteral _
        | EVar _
        | EThis
        | EGlobalThis ->
            false, next

    let rec stmtContainsAwaitOrdinal ordinal next stmt =
        match stmt with
        | SExpr expr
        | SThrow expr
        | SExportDefault expr ->
            exprContainsAwaitOrdinal ordinal next expr
        | SReturn value ->
            value
            |> Option.map (exprContainsAwaitOrdinal ordinal next)
            |> Option.defaultValue (false, next)
        | SVarDecl decls ->
            decls
            |> List.fold (fun (found, next) decl ->
                if found then
                    found, next
                else
                    decl.Value
                    |> Option.map (exprContainsAwaitOrdinal ordinal next)
                    |> Option.defaultValue (false, next))
                (false, next)
        | SBlock body
        | SLabel(_, body)
        | SWith(_, body) ->
            stmtListContainsAwaitOrdinal ordinal next body
        | SIf(cond, thn, els) ->
            let found, next = exprContainsAwaitOrdinal ordinal next cond
            let found, next = if found then found, next else stmtListContainsAwaitOrdinal ordinal next thn
            if found then
                found, next
            else
                els
                |> Option.map (stmtListContainsAwaitOrdinal ordinal next)
                |> Option.defaultValue (false, next)
        | STry(body, catchClause, finallyBody) ->
            let found, next = stmtListContainsAwaitOrdinal ordinal next body
            let found, next =
                if found then
                    found, next
                else
                    catchClause
                    |> Option.map (fun c -> stmtListContainsAwaitOrdinal ordinal next c.Body)
                    |> Option.defaultValue (false, next)
            if found then
                found, next
            else
                finallyBody
                |> Option.map (stmtListContainsAwaitOrdinal ordinal next)
                |> Option.defaultValue (false, next)
        | SSwitch(expr, cases) ->
            let found, next = exprContainsAwaitOrdinal ordinal next expr
            if found then
                found, next
            else
                cases
                |> List.fold (fun (found, next) c ->
                    if found then
                        found, next
                    else
                        let found, next =
                            c.Test
                            |> Option.map (exprContainsAwaitOrdinal ordinal next)
                            |> Option.defaultValue (false, next)
                        if found then found, next else stmtListContainsAwaitOrdinal ordinal next c.Body)
                    (false, next)
        | SLoop(_, init, cond, step, body) ->
            let found, next =
                init
                |> Option.map (stmtContainsAwaitOrdinal ordinal next)
                |> Option.defaultValue (false, next)
            let found, next =
                if found then
                    found, next
                else
                    cond
                    |> Option.map (exprContainsAwaitOrdinal ordinal next)
                    |> Option.defaultValue (false, next)
            let found, next = if found then found, next else stmtListContainsAwaitOrdinal ordinal next body
            if found then
                found, next
            else
                step
                |> Option.map (exprContainsAwaitOrdinal ordinal next)
                |> Option.defaultValue (false, next)
        | SFunctionDecl _
        | SBreak _
        | SContinue _
        | SExportNamed _ ->
            false, next

    and stmtListContainsAwaitOrdinal ordinal next stmts =
        stmts
        |> List.fold (fun (found, next) stmt ->
            if found then found, next else stmtContainsAwaitOrdinal ordinal next stmt)
            (false, next)

    let rec private mapFirstExprChildContainingAwaitOrdinal ordinal next mapChild expr =
        let tryMap childStart child =
            let found, nextAfter = exprContainsAwaitOrdinal ordinal childStart child
            if found then
                Some(mapChild childStart child, nextAfter)
            else
                None

        let mapList items =
            let rec loop prefix next remaining =
                match remaining with
                | [] -> List.rev prefix
                | item :: tail ->
                    match tryMap next item with
                    | Some(mapped, _) -> (List.rev prefix) @ (mapped :: tail)
                    | None ->
                        let _, next = exprContainsAwaitOrdinal ordinal next item
                        loop (item :: prefix) next tail
            loop [] next items

        let mapPropList props =
            let rec loop prefix next remaining =
                match remaining with
                | [] -> List.rev prefix
                | (key, value) :: tail ->
                    match key with
                    | Computed keyExpr ->
                        match tryMap next keyExpr with
                        | Some(mapped, _) -> (List.rev prefix) @ ((Computed mapped, value) :: tail)
                        | None ->
                            let _, next = exprContainsAwaitOrdinal ordinal next keyExpr
                            match tryMap next value with
                            | Some(mapped, _) -> (List.rev prefix) @ ((key, mapped) :: tail)
                            | None ->
                                let _, next = exprContainsAwaitOrdinal ordinal next value
                                loop ((key, value) :: prefix) next tail
                    | _ ->
                        match tryMap next value with
                        | Some(mapped, _) -> (List.rev prefix) @ ((key, mapped) :: tail)
                        | None ->
                            let _, next = exprContainsAwaitOrdinal ordinal next value
                            loop ((key, value) :: prefix) next tail
            loop [] next props

        match expr with
        | EObject props -> EObject(mapPropList props)
        | EArray items -> EArray(mapList items)
        | ESequence items -> ESequence(mapList items)
        | ERead(baseExpr, Computed key, opt) ->
            match tryMap next baseExpr with
            | Some(mapped, _) -> ERead(mapped, Computed key, opt)
            | None ->
                let _, next = exprContainsAwaitOrdinal ordinal next baseExpr
                match tryMap next key with
                | Some(mapped, _) -> ERead(baseExpr, Computed mapped, opt)
                | None -> expr
        | ERead(baseExpr, key, opt) ->
            match tryMap next baseExpr with
            | Some(mapped, _) -> ERead(mapped, key, opt)
            | None -> expr
        | EDelete(baseExpr, Computed key) ->
            match tryMap next baseExpr with
            | Some(mapped, _) -> EDelete(mapped, Computed key)
            | None ->
                let _, next = exprContainsAwaitOrdinal ordinal next baseExpr
                match tryMap next key with
                | Some(mapped, _) -> EDelete(baseExpr, Computed mapped)
                | None -> expr
        | EDelete(baseExpr, key) ->
            match tryMap next baseExpr with
            | Some(mapped, _) -> EDelete(mapped, key)
            | None -> expr
        | EWrite(baseExpr, Computed key, value, strict) ->
            match tryMap next baseExpr with
            | Some(mapped, _) -> EWrite(mapped, Computed key, value, strict)
            | None ->
                let _, next = exprContainsAwaitOrdinal ordinal next baseExpr
                match tryMap next key with
                | Some(mapped, _) -> EWrite(baseExpr, Computed mapped, value, strict)
                | None ->
                    let _, next = exprContainsAwaitOrdinal ordinal next key
                    match tryMap next value with
                    | Some(mapped, _) -> EWrite(baseExpr, Computed key, mapped, strict)
                    | None -> expr
        | EWrite(baseExpr, key, value, strict) ->
            match tryMap next baseExpr with
            | Some(mapped, _) -> EWrite(mapped, key, value, strict)
            | None ->
                let _, next = exprContainsAwaitOrdinal ordinal next baseExpr
                match tryMap next value with
                | Some(mapped, _) -> EWrite(baseExpr, key, mapped, strict)
                | None -> expr
        | ECall(ERead(baseExpr, Computed key, false), Some thisArg, args, CallKind.Method, opt) ->
            match tryMap next baseExpr with
            | Some(mapped, _) -> ECall(ERead(mapped, Computed key, false), Some thisArg, args, CallKind.Method, opt)
            | None ->
                let _, next = exprContainsAwaitOrdinal ordinal next baseExpr
                match tryMap next key with
                | Some(mapped, _) -> ECall(ERead(baseExpr, Computed mapped, false), Some thisArg, args, CallKind.Method, opt)
                | None ->
                    let _, next = exprContainsAwaitOrdinal ordinal next key
                    ECall(ERead(baseExpr, Computed key, false), Some thisArg, mapListWithStart ordinal next mapChild args, CallKind.Method, opt)
        | ECall(ERead(baseExpr, key, false), Some thisArg, args, CallKind.Method, opt) ->
            match tryMap next baseExpr with
            | Some(mapped, _) -> ECall(ERead(mapped, key, false), Some thisArg, args, CallKind.Method, opt)
            | None ->
                let _, next = exprContainsAwaitOrdinal ordinal next baseExpr
                ECall(ERead(baseExpr, key, false), Some thisArg, mapListWithStart ordinal next mapChild args, CallKind.Method, opt)
        | ECall(targetExpr, thisArg, args, kind, opt) ->
            match tryMap next targetExpr with
            | Some(mapped, _) -> ECall(mapped, thisArg, args, kind, opt)
            | None ->
                let _, next = exprContainsAwaitOrdinal ordinal next targetExpr
                match thisArg with
                | Some thisExpr ->
                    match tryMap next thisExpr with
                    | Some(mapped, _) -> ECall(targetExpr, Some mapped, args, kind, opt)
                    | None ->
                        let _, next = exprContainsAwaitOrdinal ordinal next thisExpr
                        ECall(targetExpr, thisArg, mapListWithStart ordinal next mapChild args, kind, opt)
                | None ->
                    ECall(targetExpr, thisArg, mapListWithStart ordinal next mapChild args, kind, opt)
        | EBuiltinCall(name, args) -> EBuiltinCall(name, mapList args)
        | EAwait inner ->
            match tryMap next inner with
            | Some(mapped, _) -> EAwait mapped
            | None -> expr
        | EYield inner ->
            match inner with
            | Some value ->
                match tryMap next value with
                | Some(mapped, _) -> EYield(Some mapped)
                | None -> expr
            | None -> expr
        | EYieldStar inner ->
            match tryMap next inner with
            | Some(mapped, _) -> EYieldStar mapped
            | None -> expr
        | EUnary(op, inner) ->
            match tryMap next inner with
            | Some(mapped, _) -> EUnary(op, mapped)
            | None -> expr
        | ETypeOf inner ->
            match tryMap next inner with
            | Some(mapped, _) -> ETypeOf mapped
            | None -> expr
        | EBinary(op, a, b) ->
            match tryMap next a with
            | Some(mapped, _) -> EBinary(op, mapped, b)
            | None ->
                let _, next = exprContainsAwaitOrdinal ordinal next a
                match tryMap next b with
                | Some(mapped, _) -> EBinary(op, a, mapped)
                | None -> expr
        | EAssign(a, b) ->
            match tryMap next a with
            | Some(mapped, _) -> EAssign(mapped, b)
            | None ->
                let _, next = exprContainsAwaitOrdinal ordinal next a
                match tryMap next b with
                | Some(mapped, _) -> EAssign(a, mapped)
                | None -> expr
        | EInstanceOf(a, b) ->
            match tryMap next a with
            | Some(mapped, _) -> EInstanceOf(mapped, b)
            | None ->
                let _, next = exprContainsAwaitOrdinal ordinal next a
                match tryMap next b with
                | Some(mapped, _) -> EInstanceOf(a, mapped)
                | None -> expr
        | EIn(a, b) ->
            match tryMap next a with
            | Some(mapped, _) -> EIn(mapped, b)
            | None ->
                let _, next = exprContainsAwaitOrdinal ordinal next a
                match tryMap next b with
                | Some(mapped, _) -> EIn(a, mapped)
                | None -> expr
        | EConditional(c, t, e) ->
            match tryMap next c with
            | Some(mapped, _) -> EConditional(mapped, t, e)
            | None ->
                let _, next = exprContainsAwaitOrdinal ordinal next c
                match tryMap next t with
                | Some(mapped, _) -> EConditional(c, mapped, e)
                | None ->
                    let _, next = exprContainsAwaitOrdinal ordinal next t
                    match tryMap next e with
                    | Some(mapped, _) -> EConditional(c, t, mapped)
                    | None -> expr
        | EFunction _
        | ELiteral _
        | EVar _
        | EThis
        | EGlobalThis ->
            expr

    and private mapListWithStart ordinal next mapChild items =
        let rec loop prefix next remaining =
            match remaining with
            | [] -> List.rev prefix
            | item :: tail ->
                let found, nextAfter = exprContainsAwaitOrdinal ordinal next item
                if found then
                    (List.rev prefix) @ (mapChild next item :: tail)
                else
                    loop (item :: prefix) nextAfter tail
        loop [] next items

    let rec sliceSequencePrefixAtAwaitOrdinal ordinal next expr =
        match expr with
        | ESequence items ->
            let rec loop next prefix remaining =
                match remaining with
                | [] -> List.rev prefix
                | item :: tail ->
                    let found, next' = exprContainsAwaitOrdinal ordinal next item
                    if found then
                        (List.rev prefix) @ ((sliceSequencePrefixAtAwaitOrdinal ordinal next item) :: tail)
                    else
                        loop next' prefix tail
            match loop next [] items with
            | [] -> undefinedExpr
            | [single] -> single
            | kept -> ESequence kept
        | EAwait inner ->
            let found, _ = exprContainsAwaitOrdinal ordinal next inner
            if found then EAwait(sliceSequencePrefixAtAwaitOrdinal ordinal next inner) else expr
        | _ ->
            mapFirstExprChildContainingAwaitOrdinal ordinal next (fun childStart child -> sliceSequencePrefixAtAwaitOrdinal ordinal childStart child) expr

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
            | EYieldStar inner -> sprintf "YieldStar(%s)" (exprShape (depth - 1) inner)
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
