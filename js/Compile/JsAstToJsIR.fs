module Js.Compile.JsAstToJsIR

module AST = Js.Lang.Ast
module JIR = Js.Compile.JsIR
open System.Collections.Generic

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

type private LowerScope = {
    Bound: Set<string>
    Lexical: Map<string, string>
}

let private sanitizeSyntheticPart (name: string) =
    name
    |> Seq.map (fun ch -> if System.Char.IsLetterOrDigit ch || ch = '_' then ch else '_')
    |> System.String.Concat

let private freshLexicalName name =
    freshSynthetic ("lex_" + sanitizeSyntheticPart name + "_")

let private resolveLocalName (scope: LowerScope) (name: string) =
    match Map.tryFind name scope.Lexical with
    | Some renamed -> Some renamed
    | None ->
        if Set.contains name scope.Bound then Some name else None

let private bindName (scope: LowerScope) (name: string) =
    resolveLocalName scope name |> Option.defaultValue name

let private withLexicalBindings (names: seq<string>) (scope: LowerScope) =
    let mutable lexical = scope.Lexical
    let mutable bound = scope.Bound
    for name in names do
        let renamed = freshLexicalName name
        lexical <- Map.add name renamed lexical
        bound <- Set.add renamed bound
    { scope with Bound = bound; Lexical = lexical }

let rec private lexicalNamesInStmtList (stmts: AST.Stmt list) =
    let seen = HashSet<string>(System.StringComparer.Ordinal)
    let names = ResizeArray<string>()
    let add name =
        if seen.Add name then names.Add name
    let rec walkStmt = function
        | AST.SLet(name, _)
        | AST.SConst(name, _) -> add name
        | AST.SSeq stmts -> stmts |> List.iter walkStmt
        | _ -> ()
    stmts |> List.iter walkStmt
    List.ofSeq names

let private collectFunctionScopedNamesInBody (stmts: AST.Stmt list) : Set<string> =
    let names = ResizeArray<string>()
    let add name = names.Add(name)
    let rec walkStmt s =
        match s with
        | AST.SVar(name, _) -> add name
        | AST.SFunction(name, _, _)
        | AST.SAsyncFunction(name, _, _)
        | AST.SGeneratorFunction(name, _, _) -> add name
        | AST.SBlock stmts
        | AST.SSeq stmts -> stmts |> List.iter walkStmt
        | AST.SIf(_, t, e) -> walkStmt t; e |> Option.iter walkStmt
        | AST.SWhile(_, body)
        | AST.SDoWhile(body, _) -> walkStmt body
        | AST.SFor(init, _, _, body) -> init |> Option.iter walkStmt; walkStmt body
        | AST.SForIn(v, _, body)
        | AST.SForOf(v, _, body) ->
            match v with
            | AST.ForVar n -> add n
            | AST.ForLet _
            | AST.ForConst _
            | AST.ForExisting _ -> ()
            walkStmt body
        | AST.STry(tb, _, cb, fb) ->
            tb |> List.iter walkStmt
            cb |> List.iter walkStmt
            fb |> Option.iter (List.iter walkStmt)
        | AST.SSwitch(_, cases) -> cases |> List.iter (fun c -> c.Body |> List.iter walkStmt)
        | AST.SLabel(_, inner) -> walkStmt inner
        | _ -> ()
    stmts |> List.iter walkStmt
    Set.ofSeq names

let private hasSpreadArgs (args: AST.Expr list) =
    args |> List.exists (function | AST.ESpread _ -> true | _ -> false)

let private hasObjectSpread (props: (AST.PropKey * AST.Expr) list) =
    props |> List.exists (fun (k, _) -> match k with | AST.PropSpread -> true | _ -> false)

let private hasObjectAccessor (props: (AST.PropKey * AST.Expr) list) =
    props
    |> List.exists (fun (k, _) ->
        match k with
        | AST.PropGetter _
        | AST.PropSetter _ -> true
        | _ -> false)

let private buildSpreadArrayAst (items: AST.Expr list) : AST.Expr =
    let arrName = freshSynthetic "spreadArr"
    let stmts =
        [
            yield AST.SVar(arrName, Some(AST.EArray []))
            for item in items do
                match item with
                | AST.ESpread inner ->
                    yield AST.SExpr(AST.EBuiltinCall("array_spread_append", [AST.EVar arrName; inner]))
                | _ ->
                    yield AST.SExpr(AST.EBuiltinCall("method_arr_push", [AST.EVar arrName; item]))
            yield AST.SReturn(Some(AST.EVar arrName))
        ]
    AST.ECall(AST.EFunction(None, [], stmts), [])

let private reflectApplyAst (fn: AST.Expr) (thisArg: AST.Expr) (argsExpr: AST.Expr) : AST.Expr =
    AST.ECall(AST.EProperty(AST.EVar "Reflect", "apply"), [fn; thisArg; argsExpr])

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
                            reflectApplyAst (AST.EVar fnName) (AST.EVar objName) argsExpr))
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
                            reflectApplyAst (AST.EVar fnName) (AST.EVar objName) argsExpr))
                ]),
            [])
    | _ ->
        reflectApplyAst callee AST.EUndefined argsExpr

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

let rec private lowerExpr (scope: LowerScope) (expr: AST.Expr) : JIR.Expr =
    match expr with
    | AST.ENumber n -> JIR.ELiteral(JIR.LNumber n)
    | AST.EString s -> JIR.ELiteral(JIR.LString s)
    | AST.EBool b -> JIR.ELiteral(JIR.LBool b)
    | AST.ENull -> JIR.ELiteral JIR.LNull
    | AST.EUndefined -> JIR.ELiteral JIR.LUndefined
    | AST.EThis -> JIR.EThis
    | AST.EVar "globalThis" -> JIR.EGlobalThis
    | AST.EVar name ->
        match resolveLocalName scope name with
        | Some localName -> JIR.EVar localName
        | None -> globalRead name
    | AST.EUnary(AST.Neg, AST.ENumber n) -> JIR.ELiteral(JIR.LNumber -n)
    | AST.EUnary(AST.Pos, AST.ENumber n) -> JIR.ELiteral(JIR.LNumber n)
    | AST.EUnary((AST.PreInc | AST.PostInc), inner) ->
        lowerAssign scope inner (AST.EBinary(AST.BinOp.Add, lhsReadForCompound inner, AST.ENumber 1.0))
    | AST.EUnary((AST.PreDec | AST.PostDec), inner) ->
        lowerAssign scope inner (AST.EBinary(AST.BinOp.Sub, lhsReadForCompound inner, AST.ENumber 1.0))
    | AST.EUnary(AST.Delete, AST.EProperty(obj, name)) ->
        JIR.EDelete(lowerExpr scope obj, JIR.Named name)
    | AST.EUnary(AST.Delete, AST.EIndex(obj, AST.EPrivateSymbol id)) ->
        JIR.EDelete(lowerExpr scope obj, JIR.Private id)
    | AST.EUnary(AST.Delete, AST.EIndex(obj, key)) ->
        JIR.EDelete(lowerExpr scope obj, JIR.Computed(lowerExpr scope key))
    | AST.EUnary(AST.Delete, AST.EVar name) ->
        JIR.EDelete(JIR.EGlobalThis, JIR.Named name)
    | AST.EUnary(AST.Delete, inner) ->
        JIR.ESequence([lowerExpr scope inner; JIR.ELiteral(JIR.LBool true)])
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
        let loweredObj = lowerExpr scope obj
        JIR.ECall(
            JIR.ERead(loweredObj, JIR.Named name, false),
            Some loweredObj,
            args |> List.map (lowerExpr scope),
            JIR.CallKind.Method,
            false)
    | AST.ECall(AST.EIndex(obj, AST.EPrivateSymbol id), args) ->
        let loweredObj = lowerExpr scope obj
        JIR.ECall(
            JIR.ERead(loweredObj, JIR.Private id, false),
            Some loweredObj,
            args |> List.map (lowerExpr scope),
            JIR.CallKind.Method,
            false)
    | AST.ECall(AST.EIndex(obj, key), args) ->
        let loweredObj = lowerExpr scope obj
        JIR.ECall(
            JIR.ERead(loweredObj, JIR.Computed(lowerExpr scope key), false),
            Some loweredObj,
            args |> List.map (lowerExpr scope),
            JIR.CallKind.Method,
            false)
    | AST.ECall(AST.EVar "RegExp", [AST.EString pattern]) ->
        JIR.ECall(JIR.EVar "RegExp", None, [JIR.ELiteral(JIR.LString pattern); JIR.ELiteral(JIR.LString "")], JIR.CallKind.Construct, false)
    | AST.ECall(AST.EVar "RegExp", [AST.EString pattern; AST.EString flags]) ->
        JIR.ECall(JIR.EVar "RegExp", None, [JIR.ELiteral(JIR.LString pattern); JIR.ELiteral(JIR.LString flags)], JIR.CallKind.Construct, false)
    | AST.ECall(fn, args) ->
        JIR.ECall(lowerExpr scope fn, None, args |> List.map (lowerExpr scope), JIR.CallKind.Plain, false)
    | AST.ENew(AST.EVar "RegExp", [AST.EString pattern]) ->
        JIR.ECall(JIR.EVar "RegExp", None, [JIR.ELiteral(JIR.LString pattern); JIR.ELiteral(JIR.LString "")], JIR.CallKind.Construct, false)
    | AST.ENew(AST.EVar "RegExp", [AST.EString pattern; AST.EString flags]) ->
        JIR.ECall(JIR.EVar "RegExp", None, [JIR.ELiteral(JIR.LString pattern); JIR.ELiteral(JIR.LString flags)], JIR.CallKind.Construct, false)
    | AST.ENew(_, args) when hasSpreadArgs args ->
        lowerExpr scope (desugarSpreadConstructAst (match expr with | AST.ENew(ctor, _) -> ctor | _ -> failwith "unreachable") args)
    | AST.ENew(ctor, args) ->
        JIR.ECall(lowerExpr scope ctor, None, args |> List.map (lowerExpr scope), JIR.CallKind.Construct, false)
    | AST.EObject props when hasObjectSpread props || hasObjectAccessor props ->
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
        JIR.EFunction(lowerFuncDef scope JIR.FuncKind.Ordinary name name parameters body)
    | AST.EArrowFunction(parameters, body) ->
        JIR.EFunction(lowerFuncDef scope JIR.FuncKind.Ordinary None None parameters body)
    | AST.EAwait inner ->
        JIR.EAwait(lowerExpr scope inner)
    | AST.EAsyncFunction(name, parameters, body) ->
        JIR.EFunction(lowerFuncDef scope JIR.FuncKind.Async name name parameters body)
    | AST.EYield inner ->
        JIR.EYield(Some(lowerExpr scope inner))
    | AST.EYieldStar inner ->
        JIR.EYield(Some(lowerExpr scope inner))
    | AST.EGeneratorFunction(name, parameters, body) ->
        JIR.EFunction(lowerFuncDef scope JIR.FuncKind.Generator name name parameters body)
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
        JIR.EBuiltinCall(name, args |> List.map (lowerExpr scope))
    | AST.EPrivateSymbol id ->
        JIR.ELiteral(JIR.LNumber(float id))

and private lowerAssign (scope: LowerScope) (lhs: AST.Expr) (rhs: AST.Expr) : JIR.Expr =
    match lhs with
    | AST.EVar name ->
        match resolveLocalName scope name with
        | Some localName -> JIR.EAssign(JIR.EVar localName, lowerExpr scope rhs)
        | None -> JIR.EWrite(JIR.EGlobalThis, JIR.Named name, lowerExpr scope rhs, true)
    | AST.EProperty(obj, name) -> JIR.EWrite(lowerExpr scope obj, JIR.Named name, lowerExpr scope rhs, true)
    | AST.EIndex(obj, AST.EPrivateSymbol id) -> JIR.EWrite(lowerExpr scope obj, JIR.Private id, lowerExpr scope rhs, true)
    | AST.EIndex(obj, key) -> JIR.EWrite(lowerExpr scope obj, JIR.Computed(lowerExpr scope key), lowerExpr scope rhs, true)
    | _ -> unsupported "unsupported assignment lhs: %A" lhs

and private lowerPropKey (scope: LowerScope) (key: AST.PropKey) : JIR.PropertyKey =
    match key with
    | AST.PropName name
    | AST.PropGetter name
    | AST.PropSetter name -> JIR.Named name
    | AST.PropExpr expr -> JIR.Computed(lowerExpr scope expr)
    | AST.PropSpread -> unsupported "object spread property is not yet supported in JsIR lowering"

and private lowerTemplateLiteral (scope: LowerScope) (strings: string list) (exprs: AST.Expr list) : JIR.Expr =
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

and private lowerFuncDef (enclosingScope: LowerScope) kind name selfBinding parameters body : JIR.FuncDef =
    let positional, rest = splitParameters parameters
    let paramNames = parameters |> List.map stripRestPrefix |> Set.ofList
    let functionScopedNames = collectFunctionScopedNamesInBody body
    let directLexicalNames = lexicalNamesInStmtList body |> Set.ofList
    let selfBinding =
        selfBinding
        |> Option.filter (fun selfName ->
            not (Set.contains selfName paramNames)
            && not (Set.contains selfName functionScopedNames)
            && not (Set.contains selfName directLexicalNames))
    let selfName = selfBinding |> Option.map Set.singleton |> Option.defaultValue Set.empty
    let localNames = Set.unionMany [paramNames; functionScopedNames; selfName]
    let bodyScope =
        {
            Bound = Set.union enclosingScope.Bound localNames
            Lexical =
                localNames
                |> Seq.fold (fun lexical localName -> Map.remove localName lexical) enclosingScope.Lexical
        }
        |> withLexicalBindings (lexicalNamesInStmtList body)
    {
        Name = name
        SelfBinding = selfBinding
        Kind = kind
        Parameters = positional
        RestParameter = rest
        Body = lowerStmtList bodyScope body
        IsStrict = hasUseStrict body
    }

and private lowerForDecl (scope: LowerScope) (decl: AST.ForVarDecl) : JIR.Stmt =
    match decl with
    | AST.ForVar name ->
        JIR.SVarDecl [{ Name = name; Kind = JIR.BindingKind.Var; Value = None }]
    | AST.ForLet name ->
        JIR.SVarDecl [{ Name = bindName scope name; Kind = JIR.BindingKind.Let; Value = None }]
    | AST.ForConst name ->
        JIR.SVarDecl [{ Name = bindName scope name; Kind = JIR.BindingKind.Const; Value = None }]
    | AST.ForExisting name ->
        match resolveLocalName scope name with
        | Some localName -> JIR.SExpr(JIR.EVar localName)
        | None -> JIR.SExpr(globalRead name)

and private lowerStmt (scope: LowerScope) (stmt: AST.Stmt) : JIR.Stmt =
    match stmt with
    | AST.SVar(name, init) ->
        JIR.SVarDecl [{ Name = name; Kind = JIR.BindingKind.Var; Value = init |> Option.map (lowerExpr scope) }]
    | AST.SLet(name, init) ->
        JIR.SVarDecl [{ Name = bindName scope name; Kind = JIR.BindingKind.Let; Value = init |> Option.map (lowerExpr scope) }]
    | AST.SConst(name, init) ->
        JIR.SVarDecl [{ Name = bindName scope name; Kind = JIR.BindingKind.Const; Value = Some(lowerExpr scope init) }]
    | AST.SExpr expr ->
        JIR.SExpr(lowerExpr scope expr)
    | AST.SBlock body ->
        let blockScope = withLexicalBindings (lexicalNamesInStmtList body) scope
        JIR.SBlock(lowerStmtList blockScope body)
    | AST.SSeq body ->
        JIR.SBlock(lowerStmtList scope body)
    | AST.SIf(cond, thn, els) ->
        JIR.SIf(lowerExpr scope cond, [lowerStmt scope thn], els |> Option.map (fun s -> [lowerStmt scope s]))
    | AST.SWhile(cond, body) ->
        JIR.SLoop(JIR.IterationKind.While, None, Some(lowerExpr scope cond), None, [lowerStmt scope body])
    | AST.SDoWhile(body, cond) ->
        JIR.SLoop(JIR.IterationKind.DoWhile, None, Some(lowerExpr scope cond), None, [lowerStmt scope body])
    | AST.SFor(init, cond, step, body) ->
        let loopLexical =
            match init with
            | Some(AST.SLet(name, _))
            | Some(AST.SConst(name, _)) -> [name]
            | Some(AST.SSeq stmts) -> lexicalNamesInStmtList stmts
            | _ -> []
        let loopScope = withLexicalBindings loopLexical scope
        JIR.SLoop(JIR.IterationKind.For, init |> Option.map (lowerStmt loopScope), cond |> Option.map (lowerExpr loopScope), step |> Option.map (lowerExpr loopScope), [lowerStmt loopScope body])
    | AST.SForIn(decl, obj, body) ->
        let loopScope =
            match decl with
            | AST.ForLet name
            | AST.ForConst name -> withLexicalBindings [name] scope
            | _ -> scope
        JIR.SLoop(JIR.IterationKind.ForIn, Some(lowerForDecl loopScope decl), Some(lowerExpr scope obj), None, [lowerStmt loopScope body])
    | AST.SForOf(decl, obj, body) ->
        let loopScope =
            match decl with
            | AST.ForLet name
            | AST.ForConst name -> withLexicalBindings [name] scope
            | _ -> scope
        JIR.SLoop(JIR.IterationKind.ForOf, Some(lowerForDecl loopScope decl), Some(lowerExpr scope (AST.ECall(AST.EVar "forOfIter", [obj]))), None, [lowerStmt loopScope body])
    | AST.SFunction(name, parameters, body) ->
        JIR.SFunctionDecl(name, lowerFuncDef scope JIR.FuncKind.Ordinary (Some name) None parameters body)
    | AST.SAsyncFunction(name, parameters, body) ->
        JIR.SFunctionDecl(name, lowerFuncDef scope JIR.FuncKind.Async (Some name) None parameters body)
    | AST.SGeneratorFunction(name, parameters, body) ->
        JIR.SFunctionDecl(name, lowerFuncDef scope JIR.FuncKind.Generator (Some name) None parameters body)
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
        let tryScope = withLexicalBindings (lexicalNamesInStmtList body) scope
        let catchClause : JIR.CatchClause option =
            if exnVar = "" && List.isEmpty catchBody then
                None
            else
                let catchName = freshLexicalName exnVar
                let catchScope =
                    {
                        scope with
                            Bound = Set.add catchName scope.Bound
                            Lexical = Map.add exnVar catchName scope.Lexical
                    }
                    |> withLexicalBindings (lexicalNamesInStmtList catchBody)
                Some { Binding = Some catchName; Body = lowerStmtList catchScope catchBody }
        JIR.STry(
            lowerStmtList tryScope body,
            catchClause,
            finallyBody |> Option.map (fun fb -> lowerStmtList (withLexicalBindings (lexicalNamesInStmtList fb) scope) fb))
    | AST.SSwitch(expr, cases) ->
        JIR.SSwitch(lowerExpr scope expr, cases |> List.map (fun c -> { Test = c.Test |> Option.map (lowerExpr scope); Body = lowerStmtList (withLexicalBindings (lexicalNamesInStmtList c.Body) scope) c.Body }))
    | AST.SWith(expr, body) ->
        let withVarName = freshSynthetic "with"
        let rewrittenBody = AST.desugarWithBody withVarName (Set.union scope.Bound (scope.Lexical |> Map.toSeq |> Seq.map fst |> Set.ofSeq)) body
        JIR.SBlock [
            JIR.SVarDecl [{ Name = withVarName; Kind = JIR.BindingKind.Let; Value = Some(lowerExpr scope expr) }]
            JIR.SBlock(lowerStmtList ({ scope with Bound = Set.add withVarName scope.Bound } |> withLexicalBindings (lexicalNamesInStmtList rewrittenBody)) rewrittenBody)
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

and private lowerStmtList (scope: LowerScope) (stmts: AST.Stmt list) : JIR.Stmt list =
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
    let topScope =
        {
            Bound = collectFunctionScopedNamesInBody program
            Lexical = Map.empty
        }
        |> withLexicalBindings (lexicalNamesInStmtList program)
    let loweredBody = lowerStmtList topScope program
    {
        Kind =
            match AST.classifySource program with
            | AST.SourceType.Script -> JIR.ProgramKind.Script
            | AST.SourceType.Module -> JIR.ProgramKind.Module
        IsStrict = hasUseStrict program
        Body = loweredBody
    }
