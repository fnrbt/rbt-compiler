module Js.Compile.BaselineResolve

open System.Collections.Generic
module AST = Js.Lang.Ast
module BIR = Js.Compile.BaselineIR

exception UnsupportedBaselineResolve of string

let private unsupported fmt =
    Printf.ksprintf (UnsupportedBaselineResolve >> raise) fmt

let private hasUseStrict (body: AST.Stmt list) =
    match body with
    | AST.SExpr(AST.EString "use strict") :: _ -> true
    | _ -> false

type private ScopeFrame = {
    ScopeId: BIR.ScopeId
    Parent: ScopeFrame option
    Slots: Dictionary<string, BIR.SlotId * BIR.BindingKind>
    Ordered: ResizeArray<string * BIR.SlotId * BIR.BindingKind>
    mutable NextSlot: int
    mutable NeedsEnvironment: bool
    IsVarScope: bool
}

type private ResolverState = {
    mutable NextScopeId: int
}

let private freshScopeId (state: ResolverState) =
    let id = state.NextScopeId
    state.NextScopeId <- state.NextScopeId + 1
    id

let private mkScope scopeId parent needsEnvironment isVarScope =
    {
        ScopeId = scopeId
        Parent = parent
        Slots = Dictionary()
        Ordered = ResizeArray()
        NextSlot = 0
        NeedsEnvironment = needsEnvironment
        IsVarScope = isVarScope
    }

let private defineSlot (scope: ScopeFrame) (name: string) (kind: BIR.BindingKind) =
    match scope.Slots.TryGetValue(name) with
    | true, (slot, _) -> slot
    | false, _ ->
        let slot = scope.NextSlot
        scope.NextSlot <- scope.NextSlot + 1
        scope.Slots.[name] <- (slot, kind)
        scope.Ordered.Add((name, slot, kind))
        slot

let private toScopeLayout (scope: ScopeFrame) : BIR.ScopeLayout =
    {
        ScopeId = scope.ScopeId
        ParentScopeId = scope.Parent |> Option.map (fun p -> p.ScopeId)
        Slots = scope.Ordered |> Seq.toList
        NeedsEnvironment = scope.NeedsEnvironment
    }

let rec private resolveName (scope: ScopeFrame) (name: string) : BIR.NameRef =
    let rec loop depth (visited: ScopeFrame list) cur =
        match cur.Slots.TryGetValue(name) with
        | true, (slot, _) ->
            if depth = 0 then
                BIR.Local slot
            else
                for frame in cur :: visited do
                    frame.NeedsEnvironment <- true
                BIR.Capture(depth, slot)
        | false, _ ->
            match cur.Parent with
            | Some parent ->
                let visited' = if depth = 0 then visited else cur :: visited
                loop (depth + 1) visited' parent
            | None -> BIR.Global name
    loop 0 [] scope

let private findVarScope (scope: ScopeFrame) =
    let rec loop cur =
        if cur.IsVarScope then
            cur
        else
            match cur.Parent with
            | Some parent -> loop parent
            | None -> cur
    loop scope

let private splitParameters (parameters: string list) =
    let rest =
        parameters
        |> List.tryPick (fun p -> if p.StartsWith("...") then Some(p.Substring(3)) else None)
    let positional =
        parameters
        |> List.choose (fun p -> if p.StartsWith("...") then None else Some p)
    positional, rest

let rec private collectHoistedVarNames (stmts: AST.Stmt list) (acc: HashSet<string>) =
    let add name = acc.Add(name) |> ignore
    let rec walkStmt = function
        | AST.SVar(name, _) -> add name
        | AST.SBlock body
        | AST.SSeq body -> body |> List.iter walkStmt
        | AST.SIf(_, thn, els) ->
            walkStmt thn
            els |> Option.iter walkStmt
        | AST.SWhile(_, body)
        | AST.SDoWhile(body, _) -> walkStmt body
        | AST.SFor(init, _, _, body) ->
            init |> Option.iter walkStmt
            walkStmt body
        | AST.SForIn(_, _, body)
        | AST.SForOf(_, _, body) -> walkStmt body
        | AST.STry(tryBody, _, catchBody, finallyBody) ->
            tryBody |> List.iter walkStmt
            catchBody |> List.iter walkStmt
            finallyBody |> Option.iter (List.iter walkStmt)
        | AST.SSwitch(_, cases) ->
            cases |> List.iter (fun c -> c.Body |> List.iter walkStmt)
        | AST.SLabel(_, body) -> walkStmt body
        | _ -> ()
    stmts |> List.iter walkStmt

let private collectDirectFunctionHoistNames (stmts: AST.Stmt list) =
    let names = ResizeArray<string>()
    let add name = names.Add(name)
    let walkStmt = function
        | AST.SFunction(name, _, _)
        | AST.SAsyncFunction(name, _, _)
        | AST.SGeneratorFunction(name, _, _) -> add name
        | _ -> ()
    stmts |> List.iter walkStmt
    names |> Seq.toList

let private collectDirectLexicalNames (includeBlockFunctions: bool) (stmts: AST.Stmt list) =
    let names = ResizeArray<string * BIR.BindingKind>()
    let add name kind = names.Add((name, kind))
    let walkStmt = function
        | AST.SLet(name, _) -> add name BIR.Let
        | AST.SConst(name, _) -> add name BIR.Const
        // Treat direct block-level function declarations as lexical for nested block scopes.
        // Top-level/function-body declarations are still hoisted by collectVarLikeNames.
        | AST.SFunction(name, _, _)
        | AST.SAsyncFunction(name, _, _)
        | AST.SGeneratorFunction(name, _, _) when includeBlockFunctions -> add name BIR.Let
        | _ -> ()
    stmts |> List.iter walkStmt
    names |> Seq.toList

let private lowerLiteral = function
    | AST.ENumber n -> BIR.Literal(BIR.Number n)
    | AST.EString s -> BIR.Literal(BIR.String s)
    | AST.EBool b -> BIR.Literal(BIR.Bool b)
    | AST.ENull -> BIR.Literal BIR.Null
    | AST.EUndefined -> BIR.Literal BIR.Undefined
    | expr -> unsupported "expected literal, got %A" expr

let rec private lowerExpr (state: ResolverState) (scope: ScopeFrame) (expr: AST.Expr) : BIR.Expr =
    match expr with
    | AST.ENumber _
    | AST.EString _
    | AST.EBool _
    | AST.ENull
    | AST.EUndefined -> lowerLiteral expr
    | AST.EThis -> BIR.This
    | AST.EVar name -> BIR.Read(resolveName scope name)
    | AST.EBinary(op, a, b) -> BIR.Binary(op, lowerExpr state scope a, lowerExpr state scope b)
    | AST.EUnary(AST.UnaryOp.PreInc, inner) -> lowerCompoundAssign state scope AST.CompoundOp.AddAssign inner (AST.ENumber 1.0)
    | AST.EUnary(AST.UnaryOp.PreDec, inner) -> lowerCompoundAssign state scope AST.CompoundOp.SubAssign inner (AST.ENumber 1.0)
    | AST.EUnary(AST.UnaryOp.PostInc, inner) -> BIR.Update(AST.UnaryOp.PostInc, lowerExpr state scope inner)
    | AST.EUnary(AST.UnaryOp.PostDec, inner) -> BIR.Update(AST.UnaryOp.PostDec, lowerExpr state scope inner)
    | AST.EUnary(op, inner) -> BIR.Unary(op, lowerExpr state scope inner)
    | AST.EProperty(obj, name) -> BIR.LoadProp(lowerExpr state scope obj, BIR.Named name)
    | AST.EIndex(obj, key) -> BIR.LoadProp(lowerExpr state scope obj, BIR.Computed(lowerExpr state scope key))
    | AST.ECall(AST.EProperty(obj, name), args) ->
        let thisArg = lowerExpr state scope obj
        BIR.Call(BIR.LoadProp(thisArg, BIR.Named name), Some thisArg, args |> List.map (lowerExpr state scope))
    | AST.ECall(AST.EIndex(obj, key), args) ->
        let thisArg = lowerExpr state scope obj
        BIR.Call(BIR.LoadProp(thisArg, BIR.Computed(lowerExpr state scope key)), Some thisArg, args |> List.map (lowerExpr state scope))
    | AST.ECall(fn, args) -> BIR.Call(lowerExpr state scope fn, None, args |> List.map (lowerExpr state scope))
    | AST.ENew(ctor, args) -> BIR.Construct(lowerExpr state scope ctor, args |> List.map (lowerExpr state scope))
    | AST.EObject props ->
        BIR.ObjectLit(props |> List.map (fun (k, v) -> lowerPropKey state scope k, lowerExpr state scope v))
    | AST.EArray items -> BIR.ArrayLit(items |> List.map (lowerExpr state scope))
    | AST.EAssign(lhs, rhs) -> lowerAssign state scope lhs rhs
    | AST.ECompoundAssign(op, lhs, rhs) -> lowerCompoundAssign state scope op lhs rhs
    | AST.ETernary(cond, thn, els) -> BIR.Conditional(lowerExpr state scope cond, lowerExpr state scope thn, lowerExpr state scope els)
    | AST.EFunction(name, parameters, body) -> BIR.Function(lowerFunction state scope false false name parameters body)
    | AST.EArrowFunction(parameters, body) -> BIR.Function(lowerFunction state scope false false None parameters body)
    | AST.EAwait inner -> BIR.Await(lowerExpr state scope inner)
    | AST.EAsyncFunction(name, parameters, body) -> BIR.Function(lowerFunction state scope true false name parameters body)
    | AST.EYield inner -> BIR.Yield(Some(lowerExpr state scope inner))
    | AST.EYieldStar inner -> BIR.Yield(Some(lowerExpr state scope inner))
    | AST.EGeneratorFunction(name, parameters, body) -> BIR.Function(lowerFunction state scope false true name parameters body)
    | AST.ETemplateLiteral(strings, exprs) ->
        let parts =
            [
                for i in 0 .. strings.Length - 1 do
                    let s = strings.[i]
                    if s <> "" then yield BIR.Literal(BIR.String s)
                    if i < exprs.Length then yield lowerExpr state scope exprs.[i]
            ]
        BIR.Sequence parts
    | AST.ESpread _ -> unsupported "spread is not yet implemented in BaselineResolve"
    | AST.EComma exprs -> BIR.Sequence(exprs |> List.map (lowerExpr state scope))
    | AST.ERegex(pattern, flags) ->
        BIR.Construct(BIR.Read(BIR.Global "RegExp"), [BIR.Literal(BIR.String pattern); BIR.Literal(BIR.String flags)])
    | AST.EBuiltinCall(name, args) ->
        BIR.Call(BIR.Read(BIR.Global ("$" + name)), None, args |> List.map (lowerExpr state scope))
    | AST.EPrivateSymbol id -> BIR.Literal(BIR.Number(float id))

and private lowerPropKey (state: ResolverState) (scope: ScopeFrame) = function
    | AST.PropName name
    | AST.PropGetter name
    | AST.PropSetter name -> BIR.Named name
    | AST.PropExpr expr -> BIR.Computed(lowerExpr state scope expr)
    | AST.PropSpread -> unsupported "object spread is not yet implemented in BaselineResolve"

and private lowerAssign (state: ResolverState) (scope: ScopeFrame) (lhs: AST.Expr) (rhs: AST.Expr) : BIR.Expr =
    match lhs with
    | AST.EVar name -> BIR.AssignName(resolveName scope name, lowerExpr state scope rhs)
    | AST.EProperty(obj, name) -> BIR.StoreProp(lowerExpr state scope obj, BIR.Named name, lowerExpr state scope rhs)
    | AST.EIndex(obj, key) -> BIR.StoreProp(lowerExpr state scope obj, BIR.Computed(lowerExpr state scope key), lowerExpr state scope rhs)
    | _ -> unsupported "unsupported assignment lhs in BaselineResolve: %A" lhs

and private lowerCompoundAssign (state: ResolverState) (scope: ScopeFrame) (op: AST.CompoundOp) (lhs: AST.Expr) (rhs: AST.Expr) : BIR.Expr =
    let lowerReadOnlyLhs () =
        match lhs with
        | AST.EVar name -> BIR.Read(resolveName scope name)
        | AST.EProperty(obj, name) -> BIR.LoadProp(lowerExpr state scope obj, BIR.Named name)
        | AST.EIndex(obj, key) -> BIR.LoadProp(lowerExpr state scope obj, BIR.Computed(lowerExpr state scope key))
        | _ -> unsupported "unsupported compound assignment lhs in BaselineResolve: %A" lhs

    let lowerSimpleAssign (binOp: AST.BinOp) =
        lowerAssign state scope lhs (AST.EBinary(binOp, lhs, rhs))

    match op with
    | AST.AddAssign -> lowerSimpleAssign AST.BinOp.Add
    | AST.SubAssign -> lowerSimpleAssign AST.BinOp.Sub
    | AST.MulAssign -> lowerSimpleAssign AST.BinOp.Mul
    | AST.DivAssign -> lowerSimpleAssign AST.BinOp.Div
    | AST.ModAssign -> lowerSimpleAssign AST.BinOp.Mod
    | AST.BitAndAssign -> lowerSimpleAssign AST.BinOp.BitAnd
    | AST.BitOrAssign -> lowerSimpleAssign AST.BinOp.BitOr
    | AST.BitXorAssign -> lowerSimpleAssign AST.BinOp.BitXor
    | AST.ShlAssign -> lowerSimpleAssign AST.BinOp.Shl
    | AST.ShrAssign -> lowerSimpleAssign AST.BinOp.Shr
    | AST.UShrAssign -> lowerSimpleAssign AST.BinOp.UShr
    | AST.ExpAssign -> lowerSimpleAssign AST.BinOp.Exp
    | AST.AndAssign ->
        let lhsRead = lowerReadOnlyLhs()
        BIR.Conditional(lhsRead, lowerAssign state scope lhs rhs, lhsRead)
    | AST.OrAssign ->
        let lhsRead = lowerReadOnlyLhs()
        BIR.Conditional(lhsRead, lhsRead, lowerAssign state scope lhs rhs)
    | AST.NullCoalesceAssign ->
        let lhsRead = lowerReadOnlyLhs()
        let isNull = BIR.Binary(AST.BinOp.StrictEq, lhsRead, BIR.Literal BIR.Null)
        let isUndefined = BIR.Binary(AST.BinOp.StrictEq, lhsRead, BIR.Literal BIR.Undefined)
        let needsAssign = BIR.Binary(AST.BinOp.Or, isNull, isUndefined)
        BIR.Conditional(needsAssign, lowerAssign state scope lhs rhs, lhsRead)

and private lowerFunction (state: ResolverState) (enclosingScope: ScopeFrame) (isAsync: bool) (isGenerator: bool) (name: string option) (parameters: string list) (body: AST.Stmt list) : BIR.FunctionDef =
    let positional, rest = splitParameters parameters
    let scope = mkScope (freshScopeId state) (Some enclosingScope) false true
    name |> Option.iter (fun fn -> defineSlot scope fn BIR.FunctionName |> ignore)
    let paramSlots = positional |> List.map (fun p -> p, defineSlot scope p BIR.Parameter)
    let restSlot = rest |> Option.map (fun p -> p, defineSlot scope p BIR.Parameter)
    let hoistedVars = HashSet<string>()
    collectHoistedVarNames body hoistedVars
    for name in hoistedVars do defineSlot scope name BIR.Var |> ignore
    for name in collectDirectFunctionHoistNames body do defineSlot scope name BIR.Var |> ignore
    for (name, kind) in collectDirectLexicalNames false body do defineSlot scope name kind |> ignore
    let loweredBody = lowerStmtList state scope body
    {
        Name = name
        Parameters = paramSlots
        RestParameter = restSlot
        Scope = toScopeLayout scope
        Body = loweredBody
        UsesDynamicScope = body |> List.exists (function | AST.SWith _ -> true | _ -> false)
        IsAsync = isAsync
        IsGenerator = isGenerator
    }

and private lowerVarDecl (state: ResolverState) (scope: ScopeFrame) (kind: BIR.BindingKind) (name: string) (init: AST.Expr option) : BIR.VarDecl =
    let ownerScope =
        match kind with
        | BIR.Var -> findVarScope scope
        | _ -> scope
    {
        Name = name
        Slot = defineSlot ownerScope name kind
        Kind = kind
        Init = init |> Option.map (lowerExpr state scope)
    }

and private lowerForInit (state: ResolverState) (scope: ScopeFrame) = function
    | Some(AST.SLet _)
    | Some(AST.SConst _) ->
        unsupported "for-loop lexical init is not yet implemented in BaselineResolve"
    | Some init ->
        Some(lowerStmt state scope init)
    | None ->
        None

and private lowerStmt (state: ResolverState) (scope: ScopeFrame) (stmt: AST.Stmt) : BIR.Stmt =
    match stmt with
    | AST.SVar(name, init) -> BIR.VarDecls [lowerVarDecl state scope BIR.Var name init]
    | AST.SLet(name, init) -> BIR.VarDecls [lowerVarDecl state scope BIR.Let name init]
    | AST.SConst(name, init) ->
        BIR.VarDecls
            [{ Name = name; Slot = defineSlot scope name BIR.Const; Kind = BIR.Const; Init = Some(lowerExpr state scope init) }]
    | AST.SExpr expr -> BIR.ExprStmt(lowerExpr state scope expr)
    | AST.SBlock body
    | AST.SSeq body ->
        let blockScope = mkScope (freshScopeId state) (Some scope) false false
        for (name, kind) in collectDirectLexicalNames true body do defineSlot blockScope name kind |> ignore
        let loweredBody = lowerStmtList state blockScope body
        BIR.Block(toScopeLayout blockScope, loweredBody)
    | AST.SIf(cond, thn, els) ->
        BIR.If(lowerExpr state scope cond, [lowerStmt state scope thn], els |> Option.map (fun s -> [lowerStmt state scope s]))
    | AST.SWhile(cond, body) -> BIR.While(lowerExpr state scope cond, [lowerStmt state scope body])
    | AST.SDoWhile(body, cond) -> BIR.DoWhile([lowerStmt state scope body], lowerExpr state scope cond)
    | AST.SFor(init, cond, step, body) ->
        BIR.For(lowerForInit state scope init, cond |> Option.map (lowerExpr state scope), step |> Option.map (lowerExpr state scope), [lowerStmt state scope body])
    | AST.SForIn(AST.ForExisting name, source, body) -> BIR.ForIn(resolveName scope name, lowerExpr state scope source, [lowerStmt state scope body])
    | AST.SForOf(AST.ForExisting name, source, body) -> BIR.ForOf(resolveName scope name, lowerExpr state scope source, [lowerStmt state scope body])
    | AST.SForIn(AST.ForVar name, source, body) -> BIR.ForIn(BIR.Local(defineSlot (findVarScope scope) name BIR.Var), lowerExpr state scope source, [lowerStmt state scope body])
    | AST.SForOf(AST.ForVar name, source, body) -> BIR.ForOf(BIR.Local(defineSlot (findVarScope scope) name BIR.Var), lowerExpr state scope source, [lowerStmt state scope body])
    | AST.SForIn(AST.ForLet _, _, _)
    | AST.SForOf(AST.ForLet _, _, _)
    | AST.SForIn(AST.ForConst _, _, _)
    | AST.SForOf(AST.ForConst _, _, _) ->
        unsupported "for-in/of lexical bindings are not yet implemented in BaselineResolve"
    | AST.SFunction(name, parameters, body) ->
        let decl = lowerVarDecl state scope BIR.Var name None
        BIR.FunctionDecl(decl, lowerFunction state scope false false (Some name) parameters body)
    | AST.SAsyncFunction(name, parameters, body) ->
        let decl = lowerVarDecl state scope BIR.Var name None
        BIR.FunctionDecl(decl, lowerFunction state scope true false (Some name) parameters body)
    | AST.SGeneratorFunction(name, parameters, body) ->
        let decl = lowerVarDecl state scope BIR.Var name None
        BIR.FunctionDecl(decl, lowerFunction state scope false true (Some name) parameters body)
    | AST.SReturn value -> BIR.Return(value |> Option.map (lowerExpr state scope))
    | AST.SBreak label -> BIR.Break label
    | AST.SContinue label -> BIR.Continue label
    | AST.SLabel(name, body) -> BIR.Label(name, [lowerStmt state scope body])
    | AST.SEmpty -> BIR.Empty
    | AST.SThrow expr -> BIR.Throw(lowerExpr state scope expr)
    | AST.STry(body, exnVar, catchBody, finallyBody) ->
        let catchScope = mkScope (freshScopeId state) (Some scope) false false
        let catchSlot = defineSlot catchScope exnVar BIR.Catch
        let loweredCatchBody = lowerStmtList state catchScope catchBody
        let catchClause : BIR.CatchClause =
            {
                BindingName = Some exnVar
                BindingSlot = Some catchSlot
                Scope = toScopeLayout catchScope
                Body = loweredCatchBody
            }
        BIR.Try(lowerStmtList state scope body, Some catchClause, finallyBody |> Option.map (lowerStmtList state scope))
    | AST.SSwitch(expr, cases) ->
        BIR.Switch(lowerExpr state scope expr, cases |> List.map (fun c -> { Test = c.Test |> Option.map (lowerExpr state scope); Body = lowerStmtList state scope c.Body }))
    | AST.SWith _ -> unsupported "with is not yet supported in BaselineResolve"
    | AST.SImport _
    | AST.SExport _
    | AST.SExportDefault _ -> unsupported "modules are not yet supported in BaselineResolve"
    | AST.SPrivateSymbolDecl id ->
        let name = sprintf "__private_%d" id
        BIR.VarDecls
            [{ Name = name; Slot = defineSlot scope name BIR.Const; Kind = BIR.Const; Init = Some(BIR.Literal(BIR.Number(float id))) }]

and private lowerStmtList (state: ResolverState) (scope: ScopeFrame) (stmts: AST.Stmt list) : BIR.Stmt list =
    stmts |> List.map (lowerStmt state scope)

let compileProgram (program: AST.Program) : BIR.Program =
    let state = { NextScopeId = 1 }
    let topScope = mkScope 0 None true true
    let hoistedVars = HashSet<string>()
    collectHoistedVarNames program hoistedVars
    for name in hoistedVars do defineSlot topScope name BIR.Var |> ignore
    for name in collectDirectFunctionHoistNames program do defineSlot topScope name BIR.Var |> ignore
    for (name, kind) in collectDirectLexicalNames false program do defineSlot topScope name kind |> ignore
    let loweredBody = lowerStmtList state topScope program
    {
        TopScope = toScopeLayout topScope
        Body = loweredBody
        IsStrict = hasUseStrict program
    }
