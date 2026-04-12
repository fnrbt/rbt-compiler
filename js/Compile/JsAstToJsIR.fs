module Js.Compile.JsAstToJsIR

module AST = Js.Lang.Ast
module JIR = Js.Compile.JsIR

exception UnsupportedJsIrLowering of string

let private unsupported fmt =
    Printf.ksprintf (UnsupportedJsIrLowering >> raise) fmt

let mutable private nextSyntheticId = 0

let private freshSynthetic prefix =
    let id = nextSyntheticId
    nextSyntheticId <- nextSyntheticId + 1
    sprintf "$bc$%s%d" prefix id

let private hasUseStrict (body: AST.Stmt list) =
    match body with
    | AST.SExpr(AST.EString "use strict") :: _ -> true
    | _ -> false

let private splitParameters (parameters: string list) =
    let rest =
        parameters
        |> List.tryPick (fun p -> if p.StartsWith("...") then Some(p.Substring(3)) else None)
    let positional =
        parameters
        |> List.choose (fun p -> if p.StartsWith("...") then None else Some p)
    positional, rest

let private stripRestPrefix (p: string) =
    if p.StartsWith("...") then p.Substring(3) else p

let private collectDeclaredNamesInBody (stmts: AST.Stmt list) : Set<string> =
    let names = ResizeArray<string>()
    let add name = names.Add(name)
    let rec walkStmt s =
        match s with
        | AST.SVar(name, _) | AST.SLet(name, _) | AST.SConst(name, _) -> add name
        | AST.SFunction(name, _, _) | AST.SAsyncFunction(name, _, _) | AST.SGeneratorFunction(name, _, _) -> add name
        | AST.SBlock stmts | AST.SSeq stmts -> stmts |> List.iter walkStmt
        | AST.SIf(_, t, e) -> walkStmt t; e |> Option.iter walkStmt
        | AST.SWhile(_, body) | AST.SDoWhile(body, _) -> walkStmt body
        | AST.SFor(init, _, _, body) -> init |> Option.iter walkStmt; walkStmt body
        | AST.SForIn(v, _, body) | AST.SForOf(v, _, body) ->
            (match v with AST.ForVar n | AST.ForLet n | AST.ForConst n -> add n | AST.ForExisting _ -> ())
            walkStmt body
        | AST.STry(tb, ev, cb, fb) ->
            tb |> List.iter walkStmt
            add ev
            cb |> List.iter walkStmt
            fb |> Option.iter (List.iter walkStmt)
        | AST.SSwitch(_, cases) -> cases |> List.iter (fun c -> c.Body |> List.iter walkStmt)
        | AST.SLabel(_, inner) -> walkStmt inner
        | _ -> ()
    stmts |> List.iter walkStmt
    Set.ofSeq names

let private globalRead name = JIR.ERead(JIR.EGlobalThis, JIR.Named name, false)
let private isBound (scope: Set<string>) (name: string) = Set.contains name scope

let private hasSpreadArgs (args: AST.Expr list) =
    args |> List.exists (function | AST.ESpread _ -> true | _ -> false)

let private hasObjectSpread (props: (AST.PropKey * AST.Expr) list) =
    props |> List.exists (fun (k, _) -> match k with | AST.PropSpread -> true | _ -> false)

let private buildSpreadArrayAst (items: AST.Expr list) : AST.Expr =
    let arrName = freshSynthetic "spreadArr"
    let stmts =
        [
            yield AST.SVar(arrName, Some(AST.EArray []))
            for item in items do
                match item with
                | AST.ESpread inner ->
                    yield
                        AST.SExpr(
                            AST.ECall(
                                AST.EVar "__fnApplyNative",
                                [
                                    AST.EProperty(AST.EVar arrName, "push")
                                    AST.EVar arrName
                                    AST.ECall(AST.EVar "__forOf", [inner])
                                ]))
                | _ ->
                    yield AST.SExpr(AST.ECall(AST.EProperty(AST.EVar arrName, "push"), [item]))
            yield AST.SReturn(Some(AST.EVar arrName))
        ]
    AST.ECall(AST.EFunction(None, [], stmts), [])

let private desugarSpreadCallAst (callee: AST.Expr) (args: AST.Expr list) : AST.Expr =
    let argsExpr = buildSpreadArrayAst args
    match callee with
    | AST.EProperty(obj, name) ->
        let objName = freshSynthetic "spreadObj"
        let fnName = freshSynthetic "spreadFn"
        AST.ECall(
            AST.EFunction(
                None,
                [],
                [
                    AST.SVar(objName, Some obj)
                    AST.SVar(fnName, Some(AST.EProperty(AST.EVar objName, name)))
                    AST.SReturn(
                        Some(
                            AST.ECall(
                                AST.EVar "__fnApplyNative",
                                [AST.EVar fnName; AST.EVar objName; argsExpr])))
                ]),
            [])
    | AST.EIndex(obj, key) ->
        let objName = freshSynthetic "spreadObj"
        let keyName = freshSynthetic "spreadKey"
        let fnName = freshSynthetic "spreadFn"
        AST.ECall(
            AST.EFunction(
                None,
                [],
                [
                    AST.SVar(objName, Some obj)
                    AST.SVar(keyName, Some key)
                    AST.SVar(fnName, Some(AST.EIndex(AST.EVar objName, AST.EVar keyName)))
                    AST.SReturn(
                        Some(
                            AST.ECall(
                                AST.EVar "__fnApplyNative",
                                [AST.EVar fnName; AST.EVar objName; argsExpr])))
                ]),
            [])
    | _ ->
        AST.ECall(AST.EVar "__fnApplyNative", [callee; AST.EUndefined; argsExpr])

let private desugarSpreadConstructAst (ctor: AST.Expr) (args: AST.Expr list) : AST.Expr =
    let argsExpr = buildSpreadArrayAst args
    AST.ECall(AST.EProperty(AST.EVar "Reflect", "construct"), [ctor; argsExpr])

let private desugarSpreadArrayAst (items: AST.Expr list) : AST.Expr =
    buildSpreadArrayAst items

let private desugarObjectSpreadAst (props: (AST.PropKey * AST.Expr) list) : AST.Expr =
    let objName = freshSynthetic "spreadObj"
    let defineAccessor kind name value =
        let descProps =
            [
                AST.PropName kind, value
                AST.PropName "enumerable", AST.EBool true
                AST.PropName "configurable", AST.EBool true
            ]
        AST.ECall(
            AST.EProperty(AST.EVar "Object", "defineProperty"),
            [AST.EVar objName; AST.EString name; AST.EObject descProps])
    let stmts =
        [
            yield AST.SVar(objName, Some(AST.EObject []))
            for (key, value) in props do
                match key with
                | AST.PropName name ->
                    yield AST.SExpr(AST.EAssign(AST.EProperty(AST.EVar objName, name), value))
                | AST.PropExpr expr ->
                    yield AST.SExpr(AST.EAssign(AST.EIndex(AST.EVar objName, expr), value))
                | AST.PropSpread ->
                    yield AST.SExpr(AST.ECall(AST.EProperty(AST.EVar "Object", "assign"), [AST.EVar objName; value]))
                | AST.PropGetter name ->
                    yield AST.SExpr(defineAccessor "get" name value)
                | AST.PropSetter name ->
                    yield AST.SExpr(defineAccessor "set" name value)
            yield AST.SReturn(Some(AST.EVar objName))
        ]
    AST.ECall(AST.EFunction(None, [], stmts), [])

let rec private lowerExpr (scope: Set<string>) (expr: AST.Expr) : JIR.Expr =
    match expr with
    | AST.ENumber n -> JIR.ELiteral(JIR.LNumber n)
    | AST.EString s -> JIR.ELiteral(JIR.LString s)
    | AST.EBool b -> JIR.ELiteral(JIR.LBool b)
    | AST.ENull -> JIR.ELiteral JIR.LNull
    | AST.EUndefined -> JIR.ELiteral JIR.LUndefined
    | AST.EThis -> JIR.EThis
    | AST.EVar "globalThis" -> JIR.EGlobalThis
    | AST.EVar name ->
        if isBound scope name then JIR.EVar name else globalRead name
    | AST.EBinary(op, a, b) -> JIR.EBinary(op, lowerExpr scope a, lowerExpr scope b)
    | AST.EUnary(op, inner) -> JIR.EUnary(op, lowerExpr scope inner)
    | AST.EProperty(obj, name) ->
        JIR.ERead(lowerExpr scope obj, JIR.Named name, false)
    | AST.EIndex(obj, AST.EPrivateSymbol id) ->
        JIR.ERead(lowerExpr scope obj, JIR.Private id, false)
    | AST.EIndex(obj, key) ->
        JIR.ERead(lowerExpr scope obj, JIR.Computed(lowerExpr scope key), false)
    | AST.ECall(_, args) when hasSpreadArgs args ->
        lowerExpr scope (desugarSpreadCallAst (match expr with | AST.ECall(callee, _) -> callee | _ -> failwith "unreachable") args)
    | AST.ECall(AST.EProperty(obj, name), args) ->
        JIR.ECall(
            JIR.ERead(lowerExpr scope obj, JIR.Named name, false),
            Some(lowerExpr scope obj),
            args |> List.map (lowerExpr scope),
            JIR.CallKind.Method,
            false)
    | AST.ECall(AST.EIndex(obj, AST.EPrivateSymbol id), args) ->
        JIR.ECall(
            JIR.ERead(lowerExpr scope obj, JIR.Private id, false),
            Some(lowerExpr scope obj),
            args |> List.map (lowerExpr scope),
            JIR.CallKind.Method,
            false)
    | AST.ECall(AST.EIndex(obj, key), args) ->
        JIR.ECall(
            JIR.ERead(lowerExpr scope obj, JIR.Computed(lowerExpr scope key), false),
            Some(lowerExpr scope obj),
            args |> List.map (lowerExpr scope),
            JIR.CallKind.Method,
            false)
    | AST.ECall(fn, args) ->
        JIR.ECall(lowerExpr scope fn, None, args |> List.map (lowerExpr scope), JIR.CallKind.Plain, false)
    | AST.ENew(_, args) when hasSpreadArgs args ->
        lowerExpr scope (desugarSpreadConstructAst (match expr with | AST.ENew(ctor, _) -> ctor | _ -> failwith "unreachable") args)
    | AST.ENew(ctor, args) ->
        JIR.ECall(lowerExpr scope ctor, None, args |> List.map (lowerExpr scope), JIR.CallKind.Construct, false)
    | AST.EObject props when hasObjectSpread props ->
        lowerExpr scope (desugarObjectSpreadAst props)
    | AST.EObject props ->
        JIR.EObject(props |> List.map (fun (k, v) -> lowerPropKey scope k, lowerExpr scope v))
    | AST.EArray items when hasSpreadArgs items ->
        lowerExpr scope (desugarSpreadArrayAst items)
    | AST.EArray items ->
        JIR.EArray(items |> List.map (lowerExpr scope))
    | AST.EAssign(lhs, rhs) ->
        lowerAssign scope lhs rhs
    | AST.ECompoundAssign(op, lhs, rhs) ->
        lowerAssign scope lhs (AST.EBinary(compoundToBinary op, lhsReadForCompound lhs, rhs))
    | AST.ETernary(cond, thn, els) ->
        JIR.EConditional(lowerExpr scope cond, lowerExpr scope thn, lowerExpr scope els)
    | AST.EFunction(name, parameters, body) ->
        JIR.EFunction(lowerFuncDef scope JIR.FuncKind.Ordinary name parameters body)
    | AST.EArrowFunction(parameters, body) ->
        JIR.EFunction(lowerFuncDef scope JIR.FuncKind.Ordinary None parameters body)
    | AST.EAwait inner ->
        JIR.EAwait(lowerExpr scope inner)
    | AST.EAsyncFunction(name, parameters, body) ->
        JIR.EFunction(lowerFuncDef scope JIR.FuncKind.Async name parameters body)
    | AST.EYield inner ->
        JIR.EYield(Some(lowerExpr scope inner))
    | AST.EYieldStar inner ->
        JIR.EYield(Some(lowerExpr scope inner))
    | AST.EGeneratorFunction(name, parameters, body) ->
        JIR.EFunction(lowerFuncDef scope JIR.FuncKind.Generator name parameters body)
    | AST.ETemplateLiteral(strings, exprs) ->
        lowerTemplateLiteral scope strings exprs
    | AST.ESpread inner ->
        // Defensive fallback: spread should have been desugared by the enclosing
        // call/array/object lowering path. If one leaks through, preserve operand
        // evaluation rather than failing the direct baseline pipeline.
        lowerExpr scope inner
    | AST.EComma exprs ->
        JIR.ESequence(exprs |> List.map (lowerExpr scope))
    | AST.ERegex(pattern, flags) ->
        JIR.ECall(JIR.EVar "RegExp", None, [JIR.ELiteral(JIR.LString pattern); JIR.ELiteral(JIR.LString flags)], JIR.CallKind.Construct, false)
    | AST.EBuiltinCall(name, args) ->
        JIR.ECall(JIR.EVar ("$" + name), None, args |> List.map (lowerExpr scope), JIR.CallKind.Plain, false)
    | AST.EPrivateSymbol id ->
        JIR.ELiteral(JIR.LNumber(float id))

and private lowerAssign (scope: Set<string>) (lhs: AST.Expr) (rhs: AST.Expr) : JIR.Expr =
    match lhs with
    | AST.EVar name when isBound scope name -> JIR.EAssign(JIR.EVar name, lowerExpr scope rhs)
    | AST.EVar name -> JIR.EWrite(JIR.EGlobalThis, JIR.Named name, lowerExpr scope rhs, true)
    | AST.EProperty(obj, name) -> JIR.EWrite(lowerExpr scope obj, JIR.Named name, lowerExpr scope rhs, true)
    | AST.EIndex(obj, AST.EPrivateSymbol id) -> JIR.EWrite(lowerExpr scope obj, JIR.Private id, lowerExpr scope rhs, true)
    | AST.EIndex(obj, key) -> JIR.EWrite(lowerExpr scope obj, JIR.Computed(lowerExpr scope key), lowerExpr scope rhs, true)
    | _ -> unsupported "unsupported assignment lhs: %A" lhs

and private lowerPropKey (scope: Set<string>) (key: AST.PropKey) : JIR.PropertyKey =
    match key with
    | AST.PropName name
    | AST.PropGetter name
    | AST.PropSetter name -> JIR.Named name
    | AST.PropExpr expr -> JIR.Computed(lowerExpr scope expr)
    | AST.PropSpread -> unsupported "object spread property is not yet supported in JsIR lowering"

and private lowerTemplateLiteral (scope: Set<string>) (strings: string list) (exprs: AST.Expr list) : JIR.Expr =
    let parts =
        [
            for i in 0 .. strings.Length - 1 do
                let s = strings.[i]
                if s <> "" then
                    yield JIR.ELiteral(JIR.LString s)
                if i < exprs.Length then
                    yield lowerExpr scope exprs.[i]
        ]
    match parts with
    | [] -> JIR.ELiteral(JIR.LString "")
    | [single] -> single
    | first :: rest ->
        rest |> List.fold (fun acc item -> JIR.EBinary(AST.BinOp.Add, acc, item)) first

and private lowerFuncDef (enclosingScope: Set<string>) kind name parameters body : JIR.FuncDef =
    let positional, rest = splitParameters parameters
    let paramNames = parameters |> List.map stripRestPrefix |> Set.ofList
    let localNames = collectDeclaredNamesInBody body
    let selfName = name |> Option.map Set.singleton |> Option.defaultValue Set.empty
    let bodyScope = Set.unionMany [enclosingScope; paramNames; localNames; selfName]
    {
        Name = name
        Kind = kind
        Parameters = positional
        RestParameter = rest
        Body = lowerStmtList bodyScope body
        IsStrict = hasUseStrict body
    }

and private lowerForDecl (decl: AST.ForVarDecl) : JIR.Stmt =
    match decl with
    | AST.ForVar name ->
        JIR.SVarDecl [{ Name = name; Kind = JIR.BindingKind.Var; Value = None }]
    | AST.ForLet name ->
        JIR.SVarDecl [{ Name = name; Kind = JIR.BindingKind.Let; Value = None }]
    | AST.ForConst name ->
        JIR.SVarDecl [{ Name = name; Kind = JIR.BindingKind.Const; Value = None }]
    | AST.ForExisting name ->
        JIR.SExpr(JIR.EVar name)

and private lowerStmt (scope: Set<string>) (stmt: AST.Stmt) : JIR.Stmt =
    match stmt with
    | AST.SVar(name, init) ->
        JIR.SVarDecl [{ Name = name; Kind = JIR.BindingKind.Var; Value = init |> Option.map (lowerExpr scope) }]
    | AST.SLet(name, init) ->
        JIR.SVarDecl [{ Name = name; Kind = JIR.BindingKind.Let; Value = init |> Option.map (lowerExpr scope) }]
    | AST.SConst(name, init) ->
        JIR.SVarDecl [{ Name = name; Kind = JIR.BindingKind.Const; Value = Some(lowerExpr scope init) }]
    | AST.SExpr expr ->
        JIR.SExpr(lowerExpr scope expr)
    | AST.SBlock body ->
        let blockScope = Set.union scope (collectDeclaredNamesInBody body)
        JIR.SBlock(lowerStmtList blockScope body)
    | AST.SSeq body ->
        let blockScope = Set.union scope (collectDeclaredNamesInBody body)
        JIR.SBlock(lowerStmtList blockScope body)
    | AST.SIf(cond, thn, els) ->
        JIR.SIf(lowerExpr scope cond, [lowerStmt scope thn], els |> Option.map (fun s -> [lowerStmt scope s]))
    | AST.SWhile(cond, body) ->
        JIR.SLoop(JIR.IterationKind.While, None, Some(lowerExpr scope cond), None, [lowerStmt scope body])
    | AST.SDoWhile(body, cond) ->
        JIR.SLoop(JIR.IterationKind.DoWhile, None, Some(lowerExpr scope cond), None, [lowerStmt scope body])
    | AST.SFor(init, cond, step, body) ->
        JIR.SLoop(JIR.IterationKind.For, init |> Option.map (lowerStmt scope), cond |> Option.map (lowerExpr scope), step |> Option.map (lowerExpr scope), [lowerStmt scope body])
    | AST.SForIn(decl, obj, body) ->
        JIR.SLoop(JIR.IterationKind.ForIn, Some(lowerForDecl decl), Some(lowerExpr scope obj), None, [lowerStmt scope body])
    | AST.SForOf(decl, obj, body) ->
        JIR.SLoop(JIR.IterationKind.ForOf, Some(lowerForDecl decl), Some(lowerExpr scope obj), None, [lowerStmt scope body])
    | AST.SFunction(name, parameters, body) ->
        JIR.SFunctionDecl(name, lowerFuncDef scope JIR.FuncKind.Ordinary (Some name) parameters body)
    | AST.SAsyncFunction(name, parameters, body) ->
        JIR.SFunctionDecl(name, lowerFuncDef scope JIR.FuncKind.Async (Some name) parameters body)
    | AST.SGeneratorFunction(name, parameters, body) ->
        JIR.SFunctionDecl(name, lowerFuncDef scope JIR.FuncKind.Generator (Some name) parameters body)
    | AST.SReturn value ->
        JIR.SReturn(value |> Option.map (lowerExpr scope))
    | AST.SBreak label ->
        JIR.SBreak label
    | AST.SContinue label ->
        JIR.SContinue label
    | AST.SLabel(name, body) ->
        JIR.SLabel(name, [lowerStmt scope body])
    | AST.SEmpty ->
        JIR.SBlock []
    | AST.SThrow expr ->
        JIR.SThrow(lowerExpr scope expr)
    | AST.STry(body, exnVar, catchBody, finallyBody) ->
        let catchScope = Set.add exnVar (Set.union scope (collectDeclaredNamesInBody catchBody))
        JIR.STry(
            lowerStmtList (Set.union scope (collectDeclaredNamesInBody body)) body,
            Some { Binding = Some exnVar; Body = lowerStmtList catchScope catchBody },
            finallyBody |> Option.map (fun fb -> lowerStmtList (Set.union scope (collectDeclaredNamesInBody fb)) fb))
    | AST.SSwitch(expr, cases) ->
        JIR.SSwitch(lowerExpr scope expr, cases |> List.map (fun c -> { Test = c.Test |> Option.map (lowerExpr scope); Body = lowerStmtList (Set.union scope (collectDeclaredNamesInBody c.Body)) c.Body }))
    | AST.SWith(expr, body) ->
        let withVarName = freshSynthetic "with"
        let rewrittenBody = AST.desugarWithBody withVarName scope body
        JIR.SBlock [
            JIR.SVarDecl [{ Name = withVarName; Kind = JIR.BindingKind.Let; Value = Some(lowerExpr scope expr) }]
            JIR.SBlock(lowerStmtList (Set.add withVarName (Set.union scope (collectDeclaredNamesInBody rewrittenBody))) rewrittenBody)
        ]
    | AST.SImport _ ->
        JIR.SBlock []
    | AST.SExport(AST.ExportNames names) ->
        JIR.SExportNamed(names |> List.map snd)
    | AST.SExport(AST.ExportDecl stmt) ->
        lowerStmt scope stmt
    | AST.SExport(AST.ExportFrom _)
    | AST.SExport(AST.ExportAllFrom _) ->
        JIR.SBlock []
    | AST.SExportDefault expr ->
        JIR.SExportDefault(lowerExpr scope expr)
    | AST.SPrivateSymbolDecl id ->
        JIR.SVarDecl [{ Name = sprintf "__private_%d" id; Kind = JIR.BindingKind.Const; Value = Some(JIR.ELiteral(JIR.LNumber(float id))) }]

and private lowerStmtList (scope: Set<string>) (stmts: AST.Stmt list) : JIR.Stmt list =
    stmts |> List.map (lowerStmt scope)

and private lhsReadForCompound (lhs: AST.Expr) : AST.Expr =
    match lhs with
    | AST.EVar _
    | AST.EProperty _
    | AST.EIndex _ -> lhs
    | _ -> unsupported "unsupported compound assignment lhs: %A" lhs

and private compoundToBinary = function
    | AST.CompoundOp.AddAssign -> AST.BinOp.Add
    | AST.CompoundOp.SubAssign -> AST.BinOp.Sub
    | AST.CompoundOp.MulAssign -> AST.BinOp.Mul
    | AST.CompoundOp.DivAssign -> AST.BinOp.Div
    | AST.CompoundOp.ModAssign -> AST.BinOp.Mod
    | AST.CompoundOp.ExpAssign -> AST.BinOp.Exp
    | AST.CompoundOp.BitAndAssign -> AST.BinOp.BitAnd
    | AST.CompoundOp.BitOrAssign -> AST.BinOp.BitOr
    | AST.CompoundOp.BitXorAssign -> AST.BinOp.BitXor
    | AST.CompoundOp.ShlAssign -> AST.BinOp.Shl
    | AST.CompoundOp.ShrAssign -> AST.BinOp.Shr
    | AST.CompoundOp.UShrAssign -> AST.BinOp.UShr
    | AST.CompoundOp.AndAssign -> AST.BinOp.And
    | AST.CompoundOp.OrAssign -> AST.BinOp.Or
    | AST.CompoundOp.NullCoalesceAssign -> AST.BinOp.NullCoalesce

let compileProgram (program: AST.Program) : JIR.Program =
    let topScope = collectDeclaredNamesInBody program
    let loweredBody = lowerStmtList topScope program
    {
        Kind =
            match AST.classifySource program with
            | AST.SourceType.Script -> JIR.ProgramKind.Script
            | AST.SourceType.Module -> JIR.ProgramKind.Module
        IsStrict = hasUseStrict program
        Body = loweredBody
    }
