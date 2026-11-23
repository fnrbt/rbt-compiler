module Js.Compile.JsAstToJsIR

module AST = Js.Lang.Ast
module JIR = Js.Compile.JsIR
open System.Collections.Generic

exception UnsupportedJsIrLowering of string

let private unsupported fmt =
    Printf.ksprintf (UnsupportedJsIrLowering >> raise) fmt

let mutable private nextSyntheticId = 0

/// Per-program identity counters. Reset at the start of every `compileProgram`,
/// so the same AST always yields the same dense FuncIds and site ids. These are
/// the only identities OSR/tier-up is allowed to use: nothing downstream
/// re-derives them from walk order, names, or reference tables.
let mutable private nextFuncId = JIR.ProgramFuncId
let mutable private nextSiteId = 0

let resetProcessLocalStateForTesting () =
    nextSyntheticId <- 0
    nextFuncId <- JIR.ProgramFuncId
    nextSiteId <- 0

let private freshFuncId () =
    nextFuncId <- nextFuncId + 1
    nextFuncId

let private freshSiteId () =
    nextSiteId <- nextSiteId + 1
    nextSiteId

let private freshSynthetic prefix =
    let id = nextSyntheticId
    nextSyntheticId <- nextSyntheticId + 1
    sprintf "$bc$%s%d" prefix id

let private hasUseStrict (body: AST.Stmt list) =
    body
    |> List.takeWhile (function AST.SExpr(AST.EString _) -> true | _ -> false)
    |> List.exists (function AST.SExpr(AST.EString "use strict") -> true | _ -> false)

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

type private LowerScope = {
    Bound: Set<string>
    Lexical: Map<string, string>
    ThisAlias: string option
    InArrow: bool
    IsStrict: bool
    SyntheticVars: ResizeArray<string>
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

let private freshSyntheticVar (scope: LowerScope) prefix =
    let name = freshSynthetic prefix
    scope.SyntheticVars.Add name
    name

let private prependSyntheticVarDecls (synthetics: ResizeArray<string>) body =
    if synthetics.Count = 0 then
        body
    else
        let decls =
            synthetics
            |> Seq.distinct
            |> Seq.map (fun name ->
                ({ Name = name
                   Kind = JIR.BindingKind.Var
                   Value = None }: JIR.VarInit))
            |> Seq.toList
        JIR.SVarDecl decls :: body

let rec private arrowBodyUsesThisInExpr (expr: AST.Expr) =
    match expr with
    | AST.EThis -> true
    | AST.ENumber _
    | AST.EString _
    | AST.EBool _
    | AST.ENull
    | AST.EUndefined
    | AST.EVar _
    | AST.ERegex _
    | AST.EPrivateSymbol _
    | AST.EIntrinsic _ -> false
    | AST.EFunction _
    | AST.EAsyncFunction _
    | AST.EGeneratorFunction _ -> false
    | AST.EArrowFunction(_, body) ->
        body |> List.exists arrowBodyUsesThisInStmt
    | AST.EAsyncArrowFunction(_, body) ->
        body |> List.exists arrowBodyUsesThisInStmt
    | AST.EBinary(_, a, b)
    | AST.EAssign(a, b)
    | AST.ECompoundAssign(_, a, b)
    | AST.EIndex(a, b) ->
        arrowBodyUsesThisInExpr a || arrowBodyUsesThisInExpr b
    | AST.EUnary(_, inner)
    | AST.EProperty(inner, _)
    | AST.ESpread inner
    | AST.EAwait inner
    | AST.EYield inner
    | AST.EYieldStar inner ->
        arrowBodyUsesThisInExpr inner
    | AST.ECall(fn, args)
    | AST.ENew(fn, args) ->
        arrowBodyUsesThisInExpr fn || (args |> List.exists arrowBodyUsesThisInExpr)
    | AST.EObject props ->
        props
        |> List.exists (fun (key, value) ->
            let keyUses =
                match key with
                | AST.PropExpr expr -> arrowBodyUsesThisInExpr expr
                | _ -> false
            keyUses || arrowBodyUsesThisInExpr value)
    | AST.EArray items
    | AST.EComma items
    | AST.EBuiltinCall(_, items) ->
        items |> List.exists arrowBodyUsesThisInExpr
    | AST.ETernary(cond, thn, els) ->
        arrowBodyUsesThisInExpr cond || arrowBodyUsesThisInExpr thn || arrowBodyUsesThisInExpr els
    | AST.ETemplateLiteral(_, exprs) ->
        exprs |> List.exists arrowBodyUsesThisInExpr

and private arrowBodyUsesThisInStmt (stmt: AST.Stmt) =
    match stmt with
    | AST.SVar(_, init)
    | AST.SLet(_, init) ->
        init |> Option.exists arrowBodyUsesThisInExpr
    | AST.SConst(_, init)
    | AST.SSyntheticDecl(_, init)
    | AST.SExpr init
    | AST.SThrow init
    | AST.SExportDefault init ->
        arrowBodyUsesThisInExpr init
    | AST.SBlock body
    | AST.SSeq body ->
        body |> List.exists arrowBodyUsesThisInStmt
    | AST.SWith(expr, body) ->
        arrowBodyUsesThisInExpr expr || (body |> List.exists arrowBodyUsesThisInStmt)
    | AST.SIf(cond, thn, els) ->
        arrowBodyUsesThisInExpr cond
        || arrowBodyUsesThisInStmt thn
        || (els |> Option.exists arrowBodyUsesThisInStmt)
    | AST.SWhile(cond, body) ->
        arrowBodyUsesThisInExpr cond || arrowBodyUsesThisInStmt body
    | AST.SDoWhile(body, cond) ->
        arrowBodyUsesThisInStmt body || arrowBodyUsesThisInExpr cond
    | AST.SFor(init, cond, step, body) ->
        (init |> Option.exists arrowBodyUsesThisInStmt)
        || (cond |> Option.exists arrowBodyUsesThisInExpr)
        || (step |> Option.exists arrowBodyUsesThisInExpr)
        || arrowBodyUsesThisInStmt body
    | AST.SForIn(_, source, body)
    | AST.SForOf(_, source, body) ->
        arrowBodyUsesThisInExpr source || arrowBodyUsesThisInStmt body
    | AST.SFunction _
    | AST.SAsyncFunction _
    | AST.SGeneratorFunction _ -> false
    | AST.SReturn value ->
        value |> Option.exists arrowBodyUsesThisInExpr
    | AST.STry(body, _, catchBody, finallyBody) ->
        (body |> List.exists arrowBodyUsesThisInStmt)
        || (catchBody |> List.exists arrowBodyUsesThisInStmt)
        || (finallyBody |> Option.exists (List.exists arrowBodyUsesThisInStmt))
    | AST.SSwitch(expr, cases) ->
        arrowBodyUsesThisInExpr expr
        || (cases |> List.exists (fun c ->
            (c.Test |> Option.exists arrowBodyUsesThisInExpr)
            || (c.Body |> List.exists arrowBodyUsesThisInStmt)))
    | AST.SExport(AST.ExportDecl stmt) ->
        arrowBodyUsesThisInStmt stmt
    | AST.SLabel(_, stmt) ->
        arrowBodyUsesThisInStmt stmt
    | AST.SExport _
    | AST.SImport _
    | AST.SBreak _
    | AST.SContinue _
    | AST.SEmpty -> false

let rec private exprNeedsArrowThisCapture (expr: AST.Expr) =
    let hasSpread items =
        items |> List.exists (function | AST.ESpread _ -> true | _ -> false)
    let propUsesThis (key: AST.PropKey, value: AST.Expr) =
        let keyUses =
            match key with
            | AST.PropExpr expr -> arrowBodyUsesThisInExpr expr
            | AST.PropSpread -> arrowBodyUsesThisInExpr value
            | _ -> false
        keyUses || arrowBodyUsesThisInExpr value
    match expr with
    | AST.EArrowFunction(_, body) ->
        body |> List.exists arrowBodyUsesThisInStmt
    | AST.EAsyncArrowFunction(_, body) ->
        body |> List.exists arrowBodyUsesThisInStmt
    | AST.EFunction _
    | AST.EAsyncFunction _
    | AST.EGeneratorFunction _ -> false
    | AST.ENumber _
    | AST.EString _
    | AST.EBool _
    | AST.ENull
    | AST.EUndefined
    | AST.EThis
    | AST.EVar _
    | AST.ERegex _
    | AST.EPrivateSymbol _
    | AST.EIntrinsic _ -> false
    | AST.EBinary(_, a, b)
    | AST.EAssign(a, b)
    | AST.ECompoundAssign(_, a, b)
    | AST.EIndex(a, b) ->
        exprNeedsArrowThisCapture a || exprNeedsArrowThisCapture b
    | AST.EUnary(_, inner)
    | AST.EProperty(inner, _)
    | AST.ESpread inner
    | AST.EAwait inner
    | AST.EYield inner
    | AST.EYieldStar inner ->
        exprNeedsArrowThisCapture inner
    | AST.ECall(fn, args) ->
        let childNeeds =
            exprNeedsArrowThisCapture fn || (args |> List.exists exprNeedsArrowThisCapture)
        if hasSpread args then
            childNeeds
            || arrowBodyUsesThisInExpr fn
            || (args |> List.exists arrowBodyUsesThisInExpr)
        else
            childNeeds
    | AST.ENew(fn, args) ->
        let childNeeds =
            exprNeedsArrowThisCapture fn || (args |> List.exists exprNeedsArrowThisCapture)
        if hasSpread args then
            childNeeds || (args |> List.exists arrowBodyUsesThisInExpr)
        else
            childNeeds
    | AST.EObject props ->
        let childNeeds =
            props
            |> List.exists (fun (key, value) ->
                let keyNeeds =
                    match key with
                    | AST.PropExpr expr -> exprNeedsArrowThisCapture expr
                    | AST.PropSpread -> arrowBodyUsesThisInExpr value
                    | _ -> false
                keyNeeds || exprNeedsArrowThisCapture value)
        let syntheticWrapper =
            props
            |> List.exists (fun (key, _) ->
                match key with
                | AST.PropSpread
                | AST.PropGetter _
                | AST.PropSetter _ -> true
                | _ -> false)
        if syntheticWrapper then
            childNeeds || (props |> List.exists propUsesThis)
        else
            childNeeds
    | AST.EArray items ->
        let childNeeds = items |> List.exists exprNeedsArrowThisCapture
        if hasSpread items then
            childNeeds || (items |> List.exists arrowBodyUsesThisInExpr)
        else
            childNeeds
    | AST.EComma items
    | AST.EBuiltinCall(_, items) ->
        items |> List.exists exprNeedsArrowThisCapture
    | AST.ETernary(cond, thn, els) ->
        exprNeedsArrowThisCapture cond || exprNeedsArrowThisCapture thn || exprNeedsArrowThisCapture els
    | AST.ETemplateLiteral(_, exprs) ->
        exprs |> List.exists exprNeedsArrowThisCapture

and private stmtNeedsArrowThisCapture (stmt: AST.Stmt) =
    match stmt with
    | AST.SVar(_, init)
    | AST.SLet(_, init) ->
        init |> Option.exists exprNeedsArrowThisCapture
    | AST.SConst(_, init)
    | AST.SSyntheticDecl(_, init)
    | AST.SExpr init
    | AST.SThrow init
    | AST.SExportDefault init ->
        exprNeedsArrowThisCapture init
    | AST.SBlock body
    | AST.SSeq body ->
        body |> List.exists stmtNeedsArrowThisCapture
    | AST.SIf(cond, thn, els) ->
        exprNeedsArrowThisCapture cond
        || stmtNeedsArrowThisCapture thn
        || (els |> Option.exists stmtNeedsArrowThisCapture)
    | AST.SWhile(cond, body) ->
        exprNeedsArrowThisCapture cond || stmtNeedsArrowThisCapture body
    | AST.SDoWhile(body, cond) ->
        stmtNeedsArrowThisCapture body || exprNeedsArrowThisCapture cond
    | AST.SFor(init, cond, step, body) ->
        (init |> Option.exists stmtNeedsArrowThisCapture)
        || (cond |> Option.exists exprNeedsArrowThisCapture)
        || (step |> Option.exists exprNeedsArrowThisCapture)
        || stmtNeedsArrowThisCapture body
    | AST.SForIn(_, source, body)
    | AST.SForOf(_, source, body) ->
        exprNeedsArrowThisCapture source || stmtNeedsArrowThisCapture body
    | AST.SFunction _
    | AST.SAsyncFunction _
    | AST.SGeneratorFunction _ -> false
    | AST.SReturn value ->
        value |> Option.exists exprNeedsArrowThisCapture
    | AST.SLabel(_, body) ->
        stmtNeedsArrowThisCapture body
    | AST.STry(body, _, catchBody, finallyBody) ->
        (body |> List.exists stmtNeedsArrowThisCapture)
        || (catchBody |> List.exists stmtNeedsArrowThisCapture)
        || (finallyBody |> Option.exists (List.exists stmtNeedsArrowThisCapture))
    | AST.SSwitch(expr, cases) ->
        exprNeedsArrowThisCapture expr
        || (cases |> List.exists (fun c ->
            (c.Test |> Option.exists exprNeedsArrowThisCapture)
            || (c.Body |> List.exists stmtNeedsArrowThisCapture)))
    | AST.SWith(expr, body) ->
        exprNeedsArrowThisCapture expr || (body |> List.exists stmtNeedsArrowThisCapture)
    | AST.SExport(AST.ExportDecl stmt) ->
        stmtNeedsArrowThisCapture stmt
    | AST.SExport _
    | AST.SImport _
    | AST.SBreak _
    | AST.SContinue _
    | AST.SEmpty -> false

let private bodyNeedsArrowThisCapture body =
    body |> List.exists stmtNeedsArrowThisCapture

let rec private lexicalNamesInStmtList (stmts: AST.Stmt list) =
    let seen = HashSet<string>(System.StringComparer.Ordinal)
    let names = ResizeArray<string>()
    let add name =
        if seen.Add name then names.Add name
    let rec walkStmt = function
        | AST.SLet(name, _)
        | AST.SConst(name, _)
        | AST.SSyntheticDecl(name, _) -> add name
        | AST.SSeq stmts -> stmts |> List.iter walkStmt
        | _ -> ()
    stmts |> List.iter walkStmt
    List.ofSeq names

let private scriptLexicalDecls (stmts: AST.Stmt list) =
    let rec collect stmt =
        seq {
            match stmt with
            | AST.SLet(name, _) -> yield name, JIR.BindingKind.Let
            | AST.SConst(name, _) -> yield name, JIR.BindingKind.Const
            | AST.SSeq body -> for child in body do yield! collect child
            | _ -> ()
        }
    stmts |> Seq.collect collect |> Seq.toList

let private syntheticNamesInStmtList (stmts: AST.Stmt list) =
    let rec collect stmt =
        seq {
            match stmt with
            | AST.SSyntheticDecl(name, _) -> yield name
            | AST.SSeq body -> for child in body do yield! collect child
            | _ -> ()
        }
    stmts |> Seq.collect collect |> Seq.distinct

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

/// A call of an engine intrinsic: the function in its runtime-context slot, called
/// with `this` = undefined. Not a name lookup.
let private intrinsicCall (intrinsic: AST.Intrinsic) (args: JIR.Expr list) : JIR.Expr =
    JIR.ECall(JIR.EIntrinsic intrinsic, Some(JIR.ELiteral JIR.LUndefined), args, JIR.CallKind.Plain, false)

/// [[Call]] with an argument array, by builtin address: the code `Reflect.apply`
/// and `Function.prototype.apply` run.
let private applyCall (fn: JIR.Expr) (thisArg: JIR.Expr) (argsArray: JIR.Expr) : JIR.Expr =
    JIR.EBuiltinCall("fn_apply", [fn; thisArg; argsArray])

/// [[Construct]] with an argument array, by builtin address: the code
/// `Reflect.construct` runs.
let private constructCall (ctor: JIR.Expr) (argsArray: JIR.Expr) : JIR.Expr =
    JIR.EBuiltinCall("js_construct_apply", [ctor; argsArray; JIR.ELiteral JIR.LUndefined])

/// Split a list into its leading run of elements satisfying `pred` and the rest.
let private splitLeading (pred: 'a -> bool) (items: 'a list) : 'a list * 'a list =
    List.takeWhile pred items, List.skipWhile pred items

let rec private lowerExpr (scope: LowerScope) (expr: AST.Expr) : JIR.Expr =
    match expr with
    | AST.ENumber n -> JIR.ELiteral(JIR.LNumber n)
    | AST.EString s -> JIR.ELiteral(JIR.LString s)
    | AST.EBool b -> JIR.ELiteral(JIR.LBool b)
    | AST.ENull -> JIR.ELiteral JIR.LNull
    | AST.EUndefined -> JIR.ELiteral JIR.LUndefined
    // `[a, , b]`: an elided element of an array literal is a hole.
    | elided when AST.Elision.isElision elided -> JIR.ELiteral JIR.LHole
    | AST.EThis ->
        match scope.InArrow, scope.ThisAlias with
        | true, Some alias -> JIR.EVar alias
        | _ -> JIR.EThis
    | AST.EVar name ->
        match resolveLocalName scope name with
        | Some localName -> JIR.EVar localName
        | None -> JIR.EVar name
    | AST.EUnary(AST.Neg, AST.ENumber n) -> JIR.ELiteral(JIR.LNumber -n)
    | AST.EUnary(AST.Pos, AST.ENumber n) -> JIR.ELiteral(JIR.LNumber n)
    | AST.EUnary(AST.PreInc, inner) ->
        lowerCompoundAssign scope inner AST.BinOp.Add (AST.ENumber 1.0)
    | AST.EUnary(AST.PreDec, inner) ->
        lowerCompoundAssign scope inner AST.BinOp.Sub (AST.ENumber 1.0)
    | AST.EUnary((AST.PostInc | AST.PostDec) as op, inner) ->
        lowerPostUpdate scope op inner
    | AST.EUnary(AST.Delete, AST.EProperty(obj, name)) ->
        JIR.EDelete(lowerExpr scope obj, JIR.Named name)
    | AST.EUnary(AST.Delete, AST.EIndex(obj, AST.EPrivateSymbol id)) ->
        JIR.EDelete(lowerExpr scope obj, JIR.Private id)
    | AST.EUnary(AST.Delete, AST.EIndex(obj, key)) ->
        JIR.EDelete(lowerExpr scope obj, JIR.Computed(lowerExpr scope key))
    | AST.EUnary(AST.Delete, AST.EVar name) ->
        if scope.IsStrict then
            failwith "SyntaxError: deleting an unqualified identifier in strict mode"
        JIR.EUnary(AST.Delete, JIR.EVar(bindName scope name))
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
    | AST.EIntrinsic intrinsic ->
        JIR.EIntrinsic intrinsic
    | AST.ECall(AST.EIntrinsic AST.CallWithThis, fn :: thisArg :: args) ->
        // `fn` called with an explicit `this`: callee, receiver, arguments, in that order.
        let loweredFn = lowerExpr scope fn
        let loweredThis = lowerExpr scope thisArg
        if hasSpreadArgs args then
            applyCall loweredFn loweredThis (lowerSpreadArray scope args)
        else
            JIR.ECall(loweredFn, Some loweredThis, args |> List.map (lowerExpr scope), JIR.CallKind.Plain, false)
    | AST.ECall(AST.EIntrinsic AST.CallWithThis, _) ->
        unsupported "Intrinsic.CallWithThis needs a callee and a receiver"
    | AST.ECall(AST.EIntrinsic AST.ClassDefineMembers, [ctor; AST.EArray groups]) ->
        intrinsicCall AST.ClassDefineMembers [lowerExpr scope ctor; JIR.EArray(lowerClassMemberGroups scope groups)]
    | AST.ECall(AST.EIntrinsic intrinsic, args) ->
        intrinsicCall intrinsic (args |> List.map (lowerExpr scope))
    | AST.ECall(callee, args) when hasSpreadArgs args ->
        // `f(...xs)`: the arguments are collected into an array and the callee is
        // applied to it. A member callee is read from a receiver evaluated once
        // (before the arguments), which is also the call's `this`.
        let withReceiver (obj: AST.Expr) (key: JIR.Expr -> JIR.PropertyKey) =
            let receiver = JIR.EVar(freshSyntheticVar scope "spreadThis")
            let loweredObj = lowerExpr scope obj
            let fnTemp = JIR.EVar(freshSyntheticVar scope "spreadFn")
            let propertyKey = key receiver
            JIR.ESequence [
                JIR.EAssign(receiver, loweredObj)
                JIR.EAssign(fnTemp, JIR.ERead(receiver, propertyKey, false))
                applyCall fnTemp receiver (lowerSpreadArray scope args)
            ]
        match callee with
        | AST.EProperty(obj, name) -> withReceiver obj (fun _ -> JIR.Named name)
        | AST.EIndex(obj, AST.EPrivateSymbol id) -> withReceiver obj (fun _ -> JIR.Private id)
        | AST.EIndex(obj, key) ->
            // receiver, then key, then the read - then the arguments
            let receiver = JIR.EVar(freshSyntheticVar scope "spreadThis")
            let keyTemp = JIR.EVar(freshSyntheticVar scope "spreadKey")
            let fnTemp = JIR.EVar(freshSyntheticVar scope "spreadFn")
            let loweredObj = lowerExpr scope obj
            let loweredKey = lowerExpr scope key
            JIR.ESequence [
                JIR.EAssign(receiver, loweredObj)
                JIR.EAssign(keyTemp, loweredKey)
                JIR.EAssign(fnTemp, JIR.ERead(receiver, JIR.Computed keyTemp, false))
                applyCall fnTemp receiver (lowerSpreadArray scope args)
            ]
        | _ ->
            let loweredCallee = lowerExpr scope callee
            applyCall loweredCallee (JIR.ELiteral JIR.LUndefined) (lowerSpreadArray scope args)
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
    | AST.ECall(fn, args) ->
        JIR.ECall(lowerExpr scope fn, None, args |> List.map (lowerExpr scope), JIR.CallKind.Plain, false)
    | AST.ENew(ctor, args) when hasSpreadArgs args ->
        let loweredCtor = lowerExpr scope ctor
        constructCall loweredCtor (lowerSpreadArray scope args)
    | AST.ENew(ctor, args) ->
        JIR.ECall(lowerExpr scope ctor, None, args |> List.map (lowerExpr scope), JIR.CallKind.Construct, false)
    | AST.EObject props when hasObjectSpread props || hasObjectAccessor props ->
        lowerObjectWithSpreadOrAccessors scope props
    | AST.EObject props ->
        // PropertyDefinitionEvaluation: a shorthand method `{ m() {} }` and a plain
        // `{ m: function () {} }` both take the property key as the function name.
        // A computed key would too, but its name is only known at runtime, so it is
        // left anonymous here.
        JIR.EObject(
            props
            |> List.map (fun (k, v) ->
                let value =
                    match k with
                    | AST.PropName key -> lowerExprNamed scope key v
                    | _ -> lowerExpr scope v
                lowerPropKey scope k, value))
    | AST.EArray items when hasSpreadArgs items ->
        lowerSpreadArray scope items
    | AST.EArray items ->
        JIR.EArray(items |> List.map (lowerExpr scope))
    | AST.EAssign(lhs, rhs) ->
        lowerAssign scope lhs rhs
    | AST.ECompoundAssign(op, lhs, rhs) ->
        lowerCompoundAssign scope lhs (compoundToBinary op) rhs
    | AST.ETernary(cond, thn, els) ->
        JIR.EConditional(lowerExpr scope cond, lowerExpr scope thn, lowerExpr scope els)
    | AST.EFunction(name, parameters, body) ->
        JIR.EFunction(lowerFuncDef scope JIR.FuncKind.Ordinary false name name parameters body)
    | AST.EArrowFunction(parameters, body) ->
        JIR.EFunction(lowerFuncDef scope JIR.FuncKind.Ordinary true None None parameters body)
    | AST.EAwait inner ->
        // Stamp after lowering the operand so ids follow l2r evaluation order:
        // a nested suspension is numbered before the one that contains it, which
        // is the order the canonical frame-state walk discovers safepoints in.
        let lowered = lowerExpr scope inner
        JIR.EAwait(freshSiteId(), lowered)
    | AST.EAsyncFunction(name, parameters, body) ->
        JIR.EFunction(lowerFuncDef scope JIR.FuncKind.Async false name name parameters body)
    | AST.EAsyncArrowFunction(parameters, body) ->
        JIR.EFunction(lowerFuncDef scope JIR.FuncKind.Async true None None parameters body)
    | AST.EYield inner ->
        let lowered = lowerExpr scope inner
        JIR.EYield(freshSiteId(), Some lowered)
    | AST.EYieldStar inner ->
        let lowered = lowerExpr scope inner
        JIR.EYieldStar(freshSiteId(), lowered)
    | AST.EGeneratorFunction(name, parameters, body) ->
        JIR.EFunction(lowerFuncDef scope JIR.FuncKind.Generator false name name parameters body)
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
        // A regex literal creates a RegExp with the intrinsic prototype: the regex
        // compiler by address (the code the RegExp constructor itself runs), whatever
        // the page has bound `RegExp` to.
        JIR.EBuiltinCall("regex_compile", [JIR.ELiteral(JIR.LString pattern); JIR.ELiteral(JIR.LString flags)])
    | AST.EBuiltinCall(name, args) ->
        JIR.EBuiltinCall(name, args |> List.map (lowerExpr scope))
    | AST.EPrivateSymbol id ->
        JIR.ELiteral(JIR.LNumber(float id))

/// An array built from items some of which are spreads (`[a, ...xs, b]`, and the
/// argument list of `f(a, ...xs)`). The leading plain items are an array literal;
/// every spread is appended through the iteration protocol (`spreadAppend`), every
/// later run of plain items by index (`arrayAppend`). Evaluation stays left to right,
/// and there is no closure and no temporary, so `yield` / `await` may appear in an item.
and private lowerSpreadArray (scope: LowerScope) (items: AST.Expr list) : JIR.Expr =
    let isPlain = function AST.ESpread _ -> false | _ -> true
    let leading, rest = splitLeading isPlain items
    let rec go (acc: JIR.Expr) (remaining: AST.Expr list) =
        match remaining with
        | [] -> acc
        | AST.ESpread inner :: tail ->
            go (intrinsicCall AST.SpreadAppend [acc; lowerExpr scope inner]) tail
        | _ ->
            let run, tail = splitLeading isPlain remaining
            go (intrinsicCall AST.ArrayAppend [acc; JIR.EArray(run |> List.map (lowerExpr scope))]) tail
    go (JIR.EArray(leading |> List.map (lowerExpr scope))) rest

/// An object literal with spreads or accessors. The leading plain members are an
/// object literal; after that each member is applied to the object in source order:
/// a spread copies own enumerable properties (`js_object_assign`, the code behind
/// `Object.assign`, by address), a run of named members likewise from a literal of
/// its own, a computed member and an accessor are defined by intrinsics.
and private lowerObjectWithSpreadOrAccessors (scope: LowerScope) (props: (AST.PropKey * AST.Expr) list) : JIR.Expr =
    let lowerMember (k, v) =
        let value =
            match k with
            | AST.PropName key -> lowerExprNamed scope key v
            | _ -> lowerExpr scope v
        lowerPropKey scope k, value
    let isPlain (k, _) = match k with AST.PropName _ | AST.PropExpr _ -> true | _ -> false
    let isNamed (k, _) = match k with AST.PropName _ -> true | _ -> false
    let copyInto (target: JIR.Expr) (source: JIR.Expr) = JIR.EBuiltinCall("js_object_assign", [target; source])
    let undefinedLit = JIR.ELiteral JIR.LUndefined
    let leading, rest = splitLeading isPlain props
    let rec go (acc: JIR.Expr) (remaining: (AST.PropKey * AST.Expr) list) =
        match remaining with
        | [] -> acc
        | (AST.PropSpread, value) :: tail ->
            go (copyInto acc (lowerExpr scope value)) tail
        | (AST.PropGetter name, getter) :: tail ->
            let fn = lowerExprNamed scope ("get " + name) getter
            go (intrinsicCall AST.DefineAccessor [acc; JIR.ELiteral(JIR.LString name); fn; undefinedLit]) tail
        | (AST.PropSetter name, setter) :: tail ->
            let fn = lowerExprNamed scope ("set " + name) setter
            go (intrinsicCall AST.DefineAccessor [acc; JIR.ELiteral(JIR.LString name); undefinedLit; fn]) tail
        | (AST.PropExpr key, value) :: tail ->
            let loweredKey = lowerExpr scope key
            go (intrinsicCall AST.DefineData [acc; loweredKey; lowerExpr scope value]) tail
        | (AST.PropName _, _) :: _ ->
            let run, tail = splitLeading isNamed remaining
            go (copyInto acc (JIR.EObject(run |> List.map lowerMember))) tail
    go (JIR.EObject(leading |> List.map lowerMember)) rest

/// The member array of `classDefineMembers`: groups of (kind, key, a, b), see
/// LangIntrinsicsRuntime.MemberKind. A member with a literal key gives its
/// function(s) that key as `name` (`get k` / `set k` for an accessor).
and private lowerClassMemberGroups (scope: LowerScope) (groups: AST.Expr list) : JIR.Expr list =
    let groupSize = Js.QuoteLang.LangIntrinsicsRuntime.MemberKind.groupSize
    if groups.Length % groupSize <> 0 then
        unsupported "classDefineMembers: member array length %d is not a multiple of %d" groups.Length groupSize
    groups
    |> List.chunkBySize groupSize
    |> List.collect (fun group ->
        match group with
        | [kind; key; first; second] ->
            let isAccessor =
                match kind with
                | AST.ENumber n -> (int n &&& 2) <> 0
                | _ -> false
            let named (prefix: string) (fn: AST.Expr) =
                match key with
                | AST.EString name -> lowerExprNamed scope (prefix + name) fn
                | _ -> lowerExpr scope fn
            let loweredKind = lowerExpr scope kind
            let loweredKey = lowerExpr scope key
            if isAccessor then [ loweredKind; loweredKey; named "get " first; named "set " second ]
            else [ loweredKind; loweredKey; named "" first; lowerExpr scope second ]
        | _ -> unsupported "classDefineMembers: malformed member group")

and private lowerAssign (scope: LowerScope) (lhs: AST.Expr) (rhs: AST.Expr) : JIR.Expr =
    match lhs with
    // `x = function () {}` names the function "x" (the LHS is an identifier
    // reference). `obj.x = function () {}` deliberately does NOT — the spec only
    // runs NamedEvaluation for an identifier target, so the member-expression case
    // below keeps lowering its RHS anonymously.
    | AST.EVar name ->
        match resolveLocalName scope name with
        | Some localName -> JIR.EAssign(JIR.EVar localName, lowerExprNamed scope name rhs)
        | None -> JIR.EAssign(JIR.EVar name, lowerExprNamed scope name rhs)
    | AST.EProperty(obj, name) -> JIR.EWrite(lowerExpr scope obj, JIR.Named name, lowerExpr scope rhs, true)
    | AST.EIndex(obj, AST.EPrivateSymbol id) -> JIR.EWrite(lowerExpr scope obj, JIR.Private id, lowerExpr scope rhs, true)
    | AST.EIndex(obj, key) -> JIR.EWrite(lowerExpr scope obj, JIR.Computed(lowerExpr scope key), lowerExpr scope rhs, true)
    | _ -> unsupported "unsupported assignment lhs: %A" lhs

/// `lhs op= rhs` (and `++lhs` / `--lhs`): the base object and the key of a member
/// target are evaluated ONCE, then the old value is read, then `rhs` is evaluated,
/// then the result is written.
and private lowerCompoundAssign (scope: LowerScope) (lhs: AST.Expr) (op: AST.BinOp) (rhs: AST.Expr) : JIR.Expr =
    match lhs with
    | AST.EProperty(obj, name) ->
        let objVar = JIR.EVar(freshSyntheticVar scope "compoundObj")
        JIR.ESequence [
            JIR.EAssign(objVar, lowerExpr scope obj)
            JIR.EWrite(objVar, JIR.Named name, JIR.EBinary(op, JIR.ERead(objVar, JIR.Named name, false), lowerExpr scope rhs), true)
        ]
    | AST.EIndex(obj, AST.EPrivateSymbol id) ->
        let objVar = JIR.EVar(freshSyntheticVar scope "compoundObj")
        JIR.ESequence [
            JIR.EAssign(objVar, lowerExpr scope obj)
            JIR.EWrite(objVar, JIR.Private id, JIR.EBinary(op, JIR.ERead(objVar, JIR.Private id, false), lowerExpr scope rhs), true)
        ]
    | AST.EIndex(obj, key) ->
        let objVar = JIR.EVar(freshSyntheticVar scope "compoundObj")
        let keyVar = JIR.EVar(freshSyntheticVar scope "compoundKey")
        JIR.ESequence [
            JIR.EAssign(objVar, lowerExpr scope obj)
            JIR.EAssign(keyVar, lowerExpr scope key)
            JIR.EWrite(objVar, JIR.Computed keyVar, JIR.EBinary(op, JIR.ERead(objVar, JIR.Computed keyVar, false), lowerExpr scope rhs), true)
        ]
    | _ ->
        lowerAssign scope lhs (AST.EBinary(op, lhsReadForCompound lhs, rhs))

and private lowerPostUpdate (scope: LowerScope) (op: AST.UnaryOp) (inner: AST.Expr) : JIR.Expr =
    let oldName = freshSyntheticVar scope "postUpdateOld"
    let oldVar = JIR.EVar oldName
    let one = JIR.ELiteral(JIR.LNumber 1.0)
    let binOp =
        match op with
        | AST.PostInc -> AST.BinOp.Add
        | AST.PostDec -> AST.BinOp.Sub
        | _ -> failwith "unreachable"
    let numericOld value = JIR.EUnary(AST.Pos, value)
    let updatedValue = JIR.EBinary(binOp, oldVar, one)
    match inner with
    | AST.EVar name ->
        let write =
            match resolveLocalName scope name with
            | Some localName -> JIR.EAssign(JIR.EVar localName, updatedValue)
            | None -> JIR.EAssign(JIR.EVar name, updatedValue)
        JIR.ESequence [
            JIR.EAssign(oldVar, numericOld (lowerExpr scope inner))
            write
            oldVar
        ]
    | AST.EProperty(obj, name) ->
        let objName = freshSyntheticVar scope "postUpdateObj"
        let objVar = JIR.EVar objName
        JIR.ESequence [
            JIR.EAssign(objVar, lowerExpr scope obj)
            JIR.EAssign(oldVar, numericOld (JIR.ERead(objVar, JIR.Named name, false)))
            JIR.EWrite(objVar, JIR.Named name, updatedValue, true)
            oldVar
        ]
    | AST.EIndex(obj, AST.EPrivateSymbol id) ->
        let objName = freshSyntheticVar scope "postUpdateObj"
        let objVar = JIR.EVar objName
        JIR.ESequence [
            JIR.EAssign(objVar, lowerExpr scope obj)
            JIR.EAssign(oldVar, numericOld (JIR.ERead(objVar, JIR.Private id, false)))
            JIR.EWrite(objVar, JIR.Private id, updatedValue, true)
            oldVar
        ]
    | AST.EIndex(obj, key) ->
        let objName = freshSyntheticVar scope "postUpdateObj"
        let keyName = freshSyntheticVar scope "postUpdateKey"
        let objVar = JIR.EVar objName
        let keyVar = JIR.EVar keyName
        JIR.ESequence [
            JIR.EAssign(objVar, lowerExpr scope obj)
            JIR.EAssign(keyVar, lowerExpr scope key)
            JIR.EAssign(oldVar, numericOld (JIR.ERead(objVar, JIR.Computed keyVar, false)))
            JIR.EWrite(objVar, JIR.Computed keyVar, updatedValue, true)
            oldVar
        ]
    | _ -> unsupported "unsupported post-update lhs: %A" inner

and private lowerPropKey (scope: LowerScope) (key: AST.PropKey) : JIR.PropertyKey =
    match key with
    | AST.PropName name
    | AST.PropGetter name
    | AST.PropSetter name -> JIR.Named name
    | AST.PropExpr expr -> JIR.Computed(lowerExpr scope expr)
    | AST.PropSpread -> unsupported "object spread property is not yet supported in JsIR lowering"

and private lowerTemplateLiteral (scope: LowerScope) (strings: string list) (exprs: AST.Expr list) : JIR.Expr =
    // A substitution is converted with ToString (hint "string": toString before valueOf),
    // which `"" + x` is not (that is ToPrimitive with hint "default").
    let lowerSubstitution expr =
        JIR.EBuiltinCall("to_string", [lowerExpr scope expr])
    let parts =
        [
            for i in 0 .. strings.Length - 1 do
                let s = strings.[i]
                if s <> "" then
                    yield JIR.ELiteral(JIR.LString s)
                if i < exprs.Length then
                    yield lowerSubstitution exprs.[i]
        ]
    match parts with
    | [] -> JIR.ELiteral(JIR.LString "")
    | [single] -> single
    | first :: rest ->
        rest |> List.fold (fun acc item -> JIR.EBinary(AST.BinOp.Add, acc, item)) first

and private lowerFuncDef (enclosingScope: LowerScope) kind isArrow name selfBinding parameters body : JIR.FuncDef =
    // Pre-order: a function is numbered before the functions nested inside it.
    let funcId = freshFuncId()
    let prologueLength = AST.FunctionInfo.parameterPrologueLength body
    let (formalLength, sourceId, sourceStart, sourceEnd, body) = AST.FunctionInfo.extract body
    let positional, rest = splitParameters parameters
    let paramNames = parameters |> List.map stripRestPrefix |> Set.ofList
    let functionScopedNames = collectFunctionScopedNamesInBody body
    let directLexicalList = lexicalNamesInStmtList body
    let directLexicalNames = Set.ofList directLexicalList
    let thisAlias =
        if isArrow then None
        elif bodyNeedsArrowThisCapture body then Some(freshSynthetic "arrowThis")
        else None
    let selfBinding =
        selfBinding
        |> Option.filter (fun selfName ->
            not (Set.contains selfName paramNames)
            && not (Set.contains selfName functionScopedNames)
            && not (Set.contains selfName directLexicalNames))
    let selfName = selfBinding |> Option.map Set.singleton |> Option.defaultValue Set.empty
    let thisName = thisAlias |> Option.map Set.singleton |> Option.defaultValue Set.empty
    let localNames = Set.unionMany [paramNames; functionScopedNames; selfName; thisName]
    let syntheticVars = ResizeArray<string>()
    let bodyScope =
        {
            Bound = Set.union enclosingScope.Bound localNames
            Lexical =
                localNames
                |> Seq.fold (fun lexical localName -> Map.remove localName lexical) enclosingScope.Lexical
            ThisAlias = if isArrow then enclosingScope.ThisAlias else thisAlias
            InArrow = isArrow
            IsStrict = enclosingScope.IsStrict || hasUseStrict body
            SyntheticVars = syntheticVars
        }
        |> withLexicalBindings directLexicalList
    // A generator's parameter-binding statements are lowered on their own so that the
    // number of statements they become is known (FuncDef.PrologueLength).
    let splitPrologue = kind = JIR.FuncKind.Generator && prologueLength > 0 && prologueLength <= List.length body
    let loweredPrologue =
        if splitPrologue then lowerStmtList bodyScope (List.take prologueLength body) else []
    let loweredRest =
        if splitPrologue then lowerStmtList bodyScope (List.skip prologueLength body)
        else lowerStmtList bodyScope body
    let loweredBody =
        match thisAlias with
        | Some alias ->
            JIR.SVarDecl [{ Name = alias; Kind = JIR.BindingKind.Var; Value = Some JIR.EThis }] :: (loweredPrologue @ loweredRest)
        | None -> loweredPrologue @ loweredRest
        |> prependSyntheticVarDecls syntheticVars
    // The declarations put in front (this alias, synthetic temporaries) run with the prologue.
    let loweredPrologueLength =
        if splitPrologue then loweredBody.Length - loweredRest.Length else 0
    {
        FuncId = funcId
        Name = name
        InferredName = None
        SelfBinding = selfBinding
        Kind = kind
        Parameters = positional
        RestParameter = rest
        Body = loweredBody
        PrologueLength = loweredPrologueLength
        IsStrict = bodyScope.IsStrict
        FormalLength = (if formalLength >= 0 then formalLength else positional.Length)
        SourceId = sourceId
        SourceStart = sourceStart
        SourceEnd = sourceEnd
    }

/// ES2015 NamedEvaluation: lower an expression that sits in a *binding* position.
/// If it is an anonymous function definition — and only then — SetFunctionName gives
/// it the name of the binding. This is the single place the inference happens; the
/// name rides on the FuncDef node from here on, so no downstream pass has to guess
/// it back from a label. A named function expression already has a name and keeps it.
///
/// Matching the lowered node (rather than the AST) is exactly the spec's
/// IsAnonymousFunctionDefinition test: only a bare `function`/`async function`/
/// `function*`/arrow expression lowers straight to `EFunction`. `(0, function(){})`
/// lowers to `ESequence` and `c ? f : g` to `EConditional`, so neither is named —
/// which is what the spec says.
and private lowerExprNamed (scope: LowerScope) (inferredName: string) (expr: AST.Expr) : JIR.Expr =
    match lowerExpr scope expr with
    | JIR.EFunction fn when fn.Name.IsNone && fn.InferredName.IsNone ->
        JIR.EFunction { fn with InferredName = Some inferredName }
    | lowered -> lowered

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
        | None -> JIR.SExpr(JIR.EVar name)

and private lowerStmt (scope: LowerScope) (stmt: AST.Stmt) : JIR.Stmt =
    match stmt with
    | AST.SVar(name, init) ->
        JIR.SVarDecl [{ Name = name; Kind = JIR.BindingKind.Var; Value = init |> Option.map (lowerExprNamed scope name) }]
    | AST.SLet(name, init) ->
        JIR.SVarDecl [{ Name = bindName scope name; Kind = JIR.BindingKind.Let; Value = init |> Option.map (lowerExprNamed scope name) }]
    | AST.SConst(name, init) ->
        JIR.SVarDecl [{ Name = bindName scope name; Kind = JIR.BindingKind.Const; Value = Some(lowerExprNamed scope name init) }]
    | AST.SSyntheticDecl(name, init) ->
        JIR.SVarDecl [{ Name = bindName scope name; Kind = JIR.BindingKind.Let; Value = Some(lowerExpr scope init) }]
    | AST.SExpr expr ->
        JIR.SExpr(lowerExpr scope expr)
    | AST.SBlock body ->
        let blockScope = withLexicalBindings (lexicalNamesInStmtList body) scope
        JIR.SBlock(lowerStmtList blockScope body)
    | AST.SSeq body ->
        JIR.SBlock(lowerStmtList scope body)
    | AST.SIf(cond, thn, els) ->
        JIR.SIf(lowerExpr scope cond, lowerStmtMany scope thn, els |> Option.map (lowerStmtMany scope))
    | AST.SWhile(cond, body) ->
        JIR.SLoop(freshSiteId(), JIR.IterationKind.While, None, Some(lowerExpr scope cond), None, lowerStmtMany scope body)
    | AST.SDoWhile(body, cond) ->
        JIR.SLoop(freshSiteId(), JIR.IterationKind.DoWhile, None, Some(lowerExpr scope cond), None, lowerStmtMany scope body)
    | AST.SFor(init, cond, step, body) ->
        let loopLexical =
            match init with
            | Some(AST.SLet(name, _))
            | Some(AST.SConst(name, _)) -> [name]
            | Some(AST.SSeq stmts) -> lexicalNamesInStmtList stmts
            | _ -> []
        let loopScope = withLexicalBindings loopLexical scope
        JIR.SLoop(freshSiteId(), JIR.IterationKind.For, init |> Option.map (lowerStmt loopScope), cond |> Option.map (lowerExpr loopScope), step |> Option.map (lowerExpr loopScope), lowerStmtMany loopScope body)
    | AST.SForIn(decl, obj, body) ->
        let loopScope =
            match decl with
            | AST.ForLet name
            | AST.ForConst name -> withLexicalBindings [name] scope
            | _ -> scope
        JIR.SLoop(freshSiteId(), JIR.IterationKind.ForIn, Some(lowerForDecl loopScope decl), Some(lowerExpr scope obj), None, lowerStmtMany loopScope body)
    | AST.SForOf(decl, obj, body) ->
        let loopScope =
            match decl with
            | AST.ForLet name
            | AST.ForConst name -> withLexicalBindings [name] scope
            | _ -> scope
        JIR.SLoop(freshSiteId(), JIR.IterationKind.ForOf, Some(lowerForDecl loopScope decl), Some(lowerExpr scope obj), None, lowerStmtMany loopScope body)
    | AST.SFunction(name, parameters, body) ->
        JIR.SFunctionDecl(name, lowerFuncDef scope JIR.FuncKind.Ordinary false (Some name) None parameters body)
    | AST.SAsyncFunction(name, parameters, body) ->
        JIR.SFunctionDecl(name, lowerFuncDef scope JIR.FuncKind.Async false (Some name) None parameters body)
    | AST.SGeneratorFunction(name, parameters, body) ->
        JIR.SFunctionDecl(name, lowerFuncDef scope JIR.FuncKind.Generator false (Some name) None parameters body)
    | AST.SReturn value ->
        JIR.SReturn(value |> Option.map (lowerExpr scope))
    | AST.SBreak label ->
        JIR.SBreak label
    | AST.SContinue label ->
        JIR.SContinue label
    | AST.SLabel(name, body) ->
        JIR.SLabel(name, lowerStmtMany scope body)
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
        // `export default function () {}` binds the function to "default", and
        // NamedEvaluation names it accordingly.
        JIR.SExportDefault(lowerExprNamed scope "default" expr)

and private lowerStmtMany (scope: LowerScope) (stmt: AST.Stmt) : JIR.Stmt list =
    match stmt with
    | AST.SSeq body -> lowerStmtList scope body
    | _ -> [lowerStmt scope stmt]

and private lowerStmtList (scope: LowerScope) (stmts: AST.Stmt list) : JIR.Stmt list =
    let lowered = ResizeArray<JIR.Stmt>()
    let rec appendStmt = function
        | AST.SSeq body -> for item in body do appendStmt item
        | stmt -> lowered.Add(lowerStmt scope stmt)
    for stmt in stmts do appendStmt stmt
    List.ofSeq lowered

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
    // Identity is per program and deterministic: recompiling the same AST yields
    // the same FuncIds and site ids, so independently lowered copies of one
    // program (baseline vs descriptor/CPS) name the same functions and the same
    // suspension points.
    nextFuncId <- JIR.ProgramFuncId
    nextSiteId <- 0
    let thisAlias =
        if bodyNeedsArrowThisCapture program then Some(freshSynthetic "arrowThis")
        else None
    let syntheticVars = ResizeArray<string>()
    let topScope =
        {
            Bound =
                match thisAlias with
                | Some alias -> Set.add alias (collectFunctionScopedNamesInBody program)
                | None -> collectFunctionScopedNamesInBody program
            Lexical = Map.empty
            ThisAlias = thisAlias
            InArrow = false
            IsStrict = AST.classifySource program = AST.SourceType.Module || hasUseStrict program
            SyntheticVars = syntheticVars
        }
        // Script lexical declarations live in the global declarative
        // environment, so their source names must survive lowering. Module and
        // nested lexical scopes retain their independent renamed bindings.
        |> fun scope ->
            match AST.classifySource program with
            | AST.SourceType.Script -> withLexicalBindings (syntheticNamesInStmtList program) scope
            | AST.SourceType.Module -> withLexicalBindings (lexicalNamesInStmtList program) scope
    let loweredBody = lowerStmtList topScope program
    let loweredBody =
        match thisAlias with
        | Some alias ->
            JIR.SVarDecl [{ Name = alias; Kind = JIR.BindingKind.Var; Value = Some JIR.EThis }] :: loweredBody
        | None -> loweredBody
        |> prependSyntheticVarDecls syntheticVars
    {
        Kind =
            match AST.classifySource program with
            | AST.SourceType.Script -> JIR.ProgramKind.Script
            | AST.SourceType.Module -> JIR.ProgramKind.Module
        IsStrict = hasUseStrict program
        ScriptLexicalDecls =
            match AST.classifySource program with
            | AST.SourceType.Script -> scriptLexicalDecls program
            | AST.SourceType.Module -> []
        SyntheticLocals =
            [ yield! syntheticNamesInStmtList program |> Seq.map (bindName topScope)
              yield! syntheticVars
              match thisAlias with
              | Some name -> yield name
              | None -> () ]
        Body = loweredBody
    }
