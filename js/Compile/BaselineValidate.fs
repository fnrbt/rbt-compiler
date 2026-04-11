module Js.Compile.BaselineValidate

open System.Collections.Generic
module BIR = Js.Compile.BaselineIR

exception InvalidBaselineIR of string

let private invalid fmt =
    Printf.ksprintf (InvalidBaselineIR >> raise) fmt

type private ScopeInfo = {
    Layout: BIR.ScopeLayout
    Slots: Map<int, string * BIR.BindingKind>
}

let private mkScopeInfo (layout: BIR.ScopeLayout) =
    let slots =
        layout.Slots
        |> List.map (fun (name, slot, kind) -> slot, (name, kind))
        |> Map.ofList
    { Layout = layout; Slots = slots }

let private collectScopes (prog: BIR.Program) =
    let scopes = Dictionary<int, ScopeInfo>()
    let addScope (layout: BIR.ScopeLayout) =
        if scopes.ContainsKey(layout.ScopeId) then
            invalid "duplicate scope id %d" layout.ScopeId
        scopes.[layout.ScopeId] <- mkScopeInfo layout

    let rec walkExpr = function
        | BIR.Unary(_, e)
        | BIR.Update(_, e) -> walkExpr e
        | BIR.Binary(_, a, b) -> walkExpr a; walkExpr b
        | BIR.LoadProp(obj, BIR.Named _) -> walkExpr obj
        | BIR.LoadProp(obj, BIR.Computed key) -> walkExpr obj; walkExpr key
        | BIR.Call(callee, thisArg, args) ->
            walkExpr callee
            thisArg |> Option.iter walkExpr
            args |> List.iter walkExpr
        | BIR.Construct(callee, args) ->
            walkExpr callee
            args |> List.iter walkExpr
        | BIR.ObjectLit props -> props |> List.iter (fun (k, v) -> walkPropKey k; walkExpr v)
        | BIR.ArrayLit items -> items |> List.iter walkExpr
        | BIR.AssignName(_, value) -> walkExpr value
        | BIR.StoreProp(obj, k, value) -> walkExpr obj; walkPropKey k; walkExpr value
        | BIR.Conditional(cond, thn, els) -> walkExpr cond; walkExpr thn; walkExpr els
        | BIR.Function fn -> walkFunction fn
        | BIR.Sequence exprs -> exprs |> List.iter walkExpr
        | BIR.Await e -> walkExpr e
        | BIR.Yield(Some e) -> walkExpr e
        | BIR.Yield None
        | BIR.Literal _
        | BIR.This
        | BIR.Read _ -> ()
    and walkPropKey = function
        | BIR.Named _ -> ()
        | BIR.Computed e -> walkExpr e
    and walkStmt = function
        | BIR.VarDecls decls -> decls |> List.iter (fun d -> d.Init |> Option.iter walkExpr)
        | BIR.ExprStmt e -> walkExpr e
        | BIR.Block(layout, body) -> addScope layout; body |> List.iter walkStmt
        | BIR.If(cond, thn, els) ->
            walkExpr cond
            thn |> List.iter walkStmt
            els |> Option.iter (List.iter walkStmt)
        | BIR.While(cond, body) -> walkExpr cond; body |> List.iter walkStmt
        | BIR.DoWhile(body, cond) -> body |> List.iter walkStmt; walkExpr cond
        | BIR.For(init, cond, step, body) ->
            init |> Option.iter walkStmt
            cond |> Option.iter walkExpr
            step |> Option.iter walkExpr
            body |> List.iter walkStmt
        | BIR.ForIn(_, source, body)
        | BIR.ForOf(_, source, body) ->
            walkExpr source
            body |> List.iter walkStmt
        | BIR.FunctionDecl(_, fn) -> walkFunction fn
        | BIR.Return expr -> expr |> Option.iter walkExpr
        | BIR.Label(_, body) -> body |> List.iter walkStmt
        | BIR.Throw e -> walkExpr e
        | BIR.Try(body, catchClause, finallyBody) ->
            body |> List.iter walkStmt
            catchClause |> Option.iter (fun c -> addScope c.Scope; c.Body |> List.iter walkStmt)
            finallyBody |> Option.iter (List.iter walkStmt)
        | BIR.Switch(expr, cases) ->
            walkExpr expr
            cases |> List.iter (fun c -> c.Test |> Option.iter walkExpr; c.Body |> List.iter walkStmt)
        | BIR.Break _
        | BIR.Continue _
        | BIR.Empty -> ()
    and walkFunction (fn: BIR.FunctionDef) =
        addScope fn.Scope
        fn.Body |> List.iter walkStmt

    addScope prog.TopScope
    prog.Body |> List.iter walkStmt
    scopes

let private tryResolveCaptureTarget (scopes: Dictionary<int, ScopeInfo>) (scopeId: int) (depth: int) =
    let mutable remaining = depth
    let mutable current = scopeId
    let mutable found : ScopeInfo option = None
    while remaining > 0 && found.IsNone do
        let info = scopes.[current]
        match info.Layout.ParentScopeId with
        | Some parentId ->
            current <- parentId
            remaining <- remaining - 1
            if remaining = 0 then
                found <- Some scopes.[current]
        | None ->
            remaining <- -1
    found

let validateProgram (prog: BIR.Program) : unit =
    let scopes = collectScopes prog

    let requireLocal scopeId slot context =
        let info = scopes.[scopeId]
        if not (info.Slots.ContainsKey slot) then
            invalid "%s references missing local slot %d in scope %d" context slot scopeId

    let rec validateExpr (scopeId: int) = function
        | BIR.Read(BIR.Local slot) -> requireLocal scopeId slot "read"
        | BIR.AssignName(BIR.Local slot, value) -> requireLocal scopeId slot "assign"; validateExpr scopeId value
        | BIR.Read(BIR.Capture(depth, slot)) -> validateCapture scopeId depth slot "read"
        | BIR.AssignName(BIR.Capture(depth, slot), value) -> validateCapture scopeId depth slot "assign"; validateExpr scopeId value
        | BIR.Read(BIR.Global _) -> ()
        | BIR.AssignName(BIR.Global _, value) -> validateExpr scopeId value
        | BIR.Unary(_, e)
        | BIR.Update(_, e) -> validateExpr scopeId e
        | BIR.Binary(_, a, b) -> validateExpr scopeId a; validateExpr scopeId b
        | BIR.LoadProp(obj, BIR.Named _) -> validateExpr scopeId obj
        | BIR.LoadProp(obj, BIR.Computed key) -> validateExpr scopeId obj; validateExpr scopeId key
        | BIR.Call(callee, thisArg, args) ->
            validateExpr scopeId callee
            thisArg |> Option.iter (validateExpr scopeId)
            args |> List.iter (validateExpr scopeId)
        | BIR.Construct(callee, args) ->
            validateExpr scopeId callee
            args |> List.iter (validateExpr scopeId)
        | BIR.ObjectLit props -> props |> List.iter (fun (k, v) -> validatePropKey scopeId k; validateExpr scopeId v)
        | BIR.ArrayLit items -> items |> List.iter (validateExpr scopeId)
        | BIR.StoreProp(obj, k, value) -> validateExpr scopeId obj; validatePropKey scopeId k; validateExpr scopeId value
        | BIR.Conditional(cond, thn, els) -> validateExpr scopeId cond; validateExpr scopeId thn; validateExpr scopeId els
        | BIR.Function fn -> validateFunction fn
        | BIR.Sequence exprs -> exprs |> List.iter (validateExpr scopeId)
        | BIR.Await e -> validateExpr scopeId e
        | BIR.Yield(Some e) -> validateExpr scopeId e
        | BIR.Yield None
        | BIR.Literal _
        | BIR.This -> ()
    and validatePropKey scopeId = function
        | BIR.Named _ -> ()
        | BIR.Computed e -> validateExpr scopeId e
    and validateCapture scopeId depth slot context =
        if depth <= 0 then invalid "%s has non-positive capture depth %d in scope %d" context depth scopeId
        match tryResolveCaptureTarget scopes scopeId depth with
        | None -> invalid "%s capture depth %d escapes root from scope %d" context depth scopeId
        | Some target ->
            if not target.Layout.NeedsEnvironment then
                invalid "%s capture targets scope %d without environment" context target.Layout.ScopeId
            if not (target.Slots.ContainsKey slot) then
                invalid "%s capture targets missing slot %d in scope %d" context slot target.Layout.ScopeId
    and validateStmt scopeId = function
        | BIR.VarDecls decls ->
            decls |> List.iter (fun d ->
                requireLocal scopeId d.Slot "decl"
                d.Init |> Option.iter (validateExpr scopeId))
        | BIR.ExprStmt e -> validateExpr scopeId e
        | BIR.Block(layout, body) -> validateBlock layout body
        | BIR.If(cond, thn, els) ->
            validateExpr scopeId cond
            thn |> List.iter (validateStmt scopeId)
            els |> Option.iter (List.iter (validateStmt scopeId))
        | BIR.While(cond, body) -> validateExpr scopeId cond; body |> List.iter (validateStmt scopeId)
        | BIR.DoWhile(body, cond) -> body |> List.iter (validateStmt scopeId); validateExpr scopeId cond
        | BIR.For(init, cond, step, body) ->
            init |> Option.iter (validateStmt scopeId)
            cond |> Option.iter (validateExpr scopeId)
            step |> Option.iter (validateExpr scopeId)
            body |> List.iter (validateStmt scopeId)
        | BIR.ForIn(binding, source, body)
        | BIR.ForOf(binding, source, body) ->
            validateBinding scopeId binding
            validateExpr scopeId source
            body |> List.iter (validateStmt scopeId)
        | BIR.FunctionDecl(decl, fn) ->
            requireLocal scopeId decl.Slot "function-decl"
            validateFunction fn
        | BIR.Return expr -> expr |> Option.iter (validateExpr scopeId)
        | BIR.Label(_, body) -> body |> List.iter (validateStmt scopeId)
        | BIR.Throw e -> validateExpr scopeId e
        | BIR.Try(body, catchClause, finallyBody) ->
            body |> List.iter (validateStmt scopeId)
            catchClause |> Option.iter (fun c -> validateCatch c)
            finallyBody |> Option.iter (List.iter (validateStmt scopeId))
        | BIR.Switch(expr, cases) ->
            validateExpr scopeId expr
            cases |> List.iter (fun c -> c.Test |> Option.iter (validateExpr scopeId); c.Body |> List.iter (validateStmt scopeId))
        | BIR.Break _
        | BIR.Continue _
        | BIR.Empty -> ()
    and validateBinding scopeId = function
        | BIR.Local slot -> requireLocal scopeId slot "loop-binding"
        | BIR.Capture(depth, slot) -> validateCapture scopeId depth slot "loop-binding"
        | BIR.Global _ -> ()
    and validateBlock (layout: BIR.ScopeLayout) (body: BIR.Stmt list) =
        match scopes.TryGetValue(layout.ScopeId) with
        | false, _ -> invalid "missing block scope %d" layout.ScopeId
        | true, _ -> body |> List.iter (validateStmt layout.ScopeId)
    and validateCatch (catchClause: BIR.CatchClause) =
        match scopes.TryGetValue(catchClause.Scope.ScopeId) with
        | false, _ -> invalid "missing catch scope %d" catchClause.Scope.ScopeId
        | true, info ->
            catchClause.BindingSlot |> Option.iter (fun slot -> requireLocal info.Layout.ScopeId slot "catch-binding")
            catchClause.Body |> List.iter (validateStmt info.Layout.ScopeId)
    and validateFunction (fn: BIR.FunctionDef) =
        match scopes.TryGetValue(fn.Scope.ScopeId) with
        | false, _ -> invalid "missing function scope %d" fn.Scope.ScopeId
        | true, info ->
            fn.Parameters |> List.iter (fun (_, slot) -> requireLocal info.Layout.ScopeId slot "param")
            fn.RestParameter |> Option.iter (fun (_, slot) -> requireLocal info.Layout.ScopeId slot "rest-param")
            fn.Body |> List.iter (validateStmt info.Layout.ScopeId)

    prog.Body |> List.iter (validateStmt prog.TopScope.ScopeId)
