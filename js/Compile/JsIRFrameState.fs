/// Canonical JSIR frame-state walk for OSR/deopt metadata.
///
/// This pass does not lower JS. It defines the abstract l2r evaluation stack
/// that baseline and CPS/optimized code should agree on at safepoints. Unnamed
/// safepoint stack slots are identified by stack position (`FrameEval i`) rather
/// than by backend-generated temporary names.
module Js.Compile.JsIRFrameState

open Js.IR.FrameState
open System.Collections.Generic
module J = Js.Compile.JsIR

/// A canonical safepoint discovered while walking JSIR.
type Safepoint = {
    Id: int
    /// Abstract eval stack, bottom-to-top. Index in this list is FrameEval index.
    /// At await/yield this includes the resume value in the top canonical stack slot.
    EvalStack: FrameSlotOrigin list
    /// The expression being suspended/yielded on, after l2r evaluation.
    Pending: FrameSlotOrigin
    /// Canonical stack slot that will contain the resolved resume value.
    ResumeValue: FrameSlotOrigin
    /// Abstract control/completion stack. This is intentionally separate from
    /// EvalStack so try/finally/throw/return OSR state can become descriptor-
    /// driven instead of being inferred from lowered temporary names.
    ControlStack: FrameSlotOrigin list
    /// Human-readable shape for diagnostics only.
    Shape: string
}

type AwaitSite = {
    SiteId: int
    FunctionName: string
    FunctionOrdinal: int option
    Ordinal: int
    Safepoint: Safepoint
}

type FunctionInfo = {
    Ordinal: int
    Name: string
}

type ResultOriginEvent = {
    Kind: FrameResultKind
    Origin: FrameSlotOrigin
}

type private WalkState = {
    NextTemp: int
    NextSafepoint: int
    Stack: FrameSlotOrigin list
    Safepoints: Safepoint list
    ResultEvents: ResultOriginEvent list
    ControlStack: FrameSlotOrigin list
}

let private empty = { NextTemp = 0; NextSafepoint = 1; Stack = []; Safepoints = []; ResultEvents = []; ControlStack = [] }

let private pushFinallyControl st =
    let baseIdx = st.ControlStack.Length
    { st with ControlStack = st.ControlStack @ [FrameControl baseIdx; FrameControl(baseIdx + 1)] }

let private pushCatchControl st =
    let idx = st.ControlStack.Length
    { st with ControlStack = st.ControlStack @ [FrameCatch idx] }

let private freshEvalKind kind st =
    let origin = FrameResult st.NextTemp
    origin, { st with NextTemp = st.NextTemp + 1; ResultEvents = st.ResultEvents @ [{ Kind = kind; Origin = origin }] }

let private freshEval st = freshEvalKind ResultEval st

let private push origin st = { st with Stack = st.Stack @ [origin] }
let private pop st =
    match List.rev st.Stack with
    | top :: restRev -> top, { st with Stack = List.rev restRev }
    | [] -> FrameUnknown "<empty-eval-stack>", st

let rec private popN n st =
    if n <= 0 then st
    else
        let _, st = pop st
        popN (n - 1) st

let private evalAndPushAll evalExpr st exprs =
    exprs
    |> List.fold (fun st expr ->
        let origin, st = evalExpr st expr
        push origin st) st

let private literalOrigin = function
    | J.LUndefined -> FrameConst Js.Value.Tagged.Tag.Undefined
    | J.LNull -> FrameConst Js.Value.Tagged.Tag.Null
    | J.LBool b -> FrameConst(if b then Js.Value.Tagged.Tag.True else Js.Value.Tagged.Tag.False)
    | J.LNumber n when System.Double.IsFinite n && n = floor n && n >= float System.Int32.MinValue && n <= float System.Int32.MaxValue -> FrameConst(int64 (Js.Value.Tagged.mkSmi (int n)))
    | J.LNumber _ | J.LString _ | J.LBigInt _ -> FrameUnknown "literal"

let private propKeyShape = function
    | J.Named n -> "." + n
    | J.Computed _ -> "[...]"
    | J.Private i -> sprintf "#%d" i

let private recExprShape =
    let rec go depth expr =
        if depth <= 0 then "..." else
        match expr with
        | J.ELiteral _ -> "Literal"
        | J.EVar n -> sprintf "Var(%s)" n
        | J.EThis -> "This"
        | J.EGlobalThis -> "GlobalThis"
        | J.EAwait e -> sprintf "Await(%s)" (go (depth - 1) e)
        | J.EYield e -> sprintf "Yield(%s)" (e |> Option.map (go (depth - 1)) |> Option.defaultValue "")
        | J.EYieldStar e -> sprintf "YieldStar(%s)" (go (depth - 1) e)
        | J.EBinary(_, a, b) -> sprintf "Binary(%s,%s)" (go (depth - 1) a) (go (depth - 1) b)
        | J.EAssign(a, b) -> sprintf "Assign(%s,%s)" (go (depth - 1) a) (go (depth - 1) b)
        | J.ERead(b, k, _) -> sprintf "Read(%s%s)" (go (depth - 1) b) (propKeyShape k)
        | J.EWrite(b, k, v, _) -> sprintf "Write(%s%s,%s)" (go (depth - 1) b) (propKeyShape k) (go (depth - 1) v)
        | J.ECall(t, _, args, kind, _) -> sprintf "Call(%A,%s,%d)" kind (go (depth - 1) t) args.Length
        | J.EBuiltinCall(name, args) -> sprintf "Builtin(%s,%d)" name args.Length
        | J.EConditional(c, t, e) -> sprintf "Cond(%s,%s,%s)" (go (depth - 1) c) (go (depth - 1) t) (go (depth - 1) e)
        | J.ESequence xs -> sprintf "Seq(%d)" xs.Length
        | J.EObject ps -> sprintf "Object(%d)" ps.Length
        | J.EArray xs -> sprintf "Array(%d)" xs.Length
        | J.EFunction f -> sprintf "Function(%A)" f.Kind
        | J.EUnary(_, e) -> sprintf "Unary(%s)" (go (depth - 1) e)
        | J.ETypeOf e -> sprintf "TypeOf(%s)" (go (depth - 1) e)
        | J.EInstanceOf(a, b) -> sprintf "InstanceOf(%s,%s)" (go (depth - 1) a) (go (depth - 1) b)
        | J.EIn(a, b) -> sprintf "In(%s,%s)" (go (depth - 1) a) (go (depth - 1) b)
        | J.EDelete(b, k) -> sprintf "Delete(%s%s)" (go (depth - 1) b) (propKeyShape k)
    go 4

let private completionValuePlaceholder = FrameCompletionValue(FrameUnknown "<pending-completion-value>")
let private completionKindReturn = FrameCompletionKind CompletionReturn
let private completionKindThrow = FrameCompletionKind CompletionThrow

let private hasFinallyControl st =
    st.ControlStack
    |> List.exists (function FrameControl _ -> true | _ -> false)

let private withCompletionControl kind st =
    if not (hasFinallyControl st) then st
    else
        let preserved =
            st.ControlStack
            |> List.filter (function
                | FrameControl _
                | FrameCompletionKind _
                | FrameCompletionValue _ -> false
                | _ -> true)
        { st with ControlStack = preserved @ [kind; completionValuePlaceholder] }

let private addSafepoint pending resume shape st =
    let controlStack =
        st.ControlStack
        |> List.map (function FrameCompletionValue(FrameUnknown "<pending-completion-value>") -> FrameCompletionValue resume | o -> o)
    let sp = { Id = st.NextSafepoint; EvalStack = st.Stack @ [resume]; Pending = pending; ResumeValue = resume; ControlStack = controlStack; Shape = shape }
    let nextTemp =
        match resume with
        | FrameEval i -> max st.NextTemp (i + 1)
        | _ -> st.NextTemp
    { st with NextTemp = nextTemp; NextSafepoint = st.NextSafepoint + 1; Safepoints = st.Safepoints @ [sp] }

/// Evaluate an expression left-to-right, returning the origin of its result.
/// Complex results become fresh FrameResult identities; source variables become
/// FrameLocal by name. This is a canonical abstract model, not physical codegen.
let rec private evalExpr (st: WalkState) (expr: J.Expr) : FrameSlotOrigin * WalkState =
    match expr with
    | J.ELiteral lit -> literalOrigin lit, st
    | J.EVar name -> FrameLocal name, st
    | J.EThis -> FrameThis, st
    | J.EGlobalThis -> FrameGlobalThis, st
    | J.EAwait inner ->
        let awaited, st = evalExpr st inner
        let resume = FrameEval st.Stack.Length
        let st = addSafepoint awaited resume (recExprShape expr) st
        resume, st
    | J.EYield inner ->
        let pending, st = match inner with Some e -> evalExpr st e | None -> FrameConst Js.Value.Tagged.Tag.Undefined, st
        let resume = FrameEval st.Stack.Length
        let st = addSafepoint pending resume (recExprShape expr) st
        resume, st
    | J.EYieldStar inner ->
        let _, st = evalExpr st inner
        freshEval st
    | J.EUnary(_, e) | J.ETypeOf e ->
        let _, st = evalExpr st e
        freshEval st
    | J.EBinary(_, a, b) | J.EInstanceOf(a, b) | J.EIn(a, b) ->
        let av, st = evalExpr st a
        let st = push av st
        let _, st = evalExpr st b
        let _, st = pop st
        freshEval st
    | J.EConditional(c, t, e) ->
        let _, st = evalExpr st c
        // Branches see the same incoming abstract stack. Merge result as a fresh temp.
        let _, stT = evalExpr st t
        let _, stE = evalExpr st e
        let st = { st with NextTemp = max stT.NextTemp stE.NextTemp; NextSafepoint = max stT.NextSafepoint stE.NextSafepoint; Safepoints = stT.Safepoints @ (stE.Safepoints |> List.skip st.Safepoints.Length) }
        freshEval st
    | J.EAssign(lhs, rhs) ->
        let _, st = evalExpr st lhs
        let _, st = evalExpr st rhs
        freshEval st
    | J.ERead(J.EGlobalThis, J.Named name, _) ->
        // JsIR lowers global lexical/property reads through globalThis. For
        // frame-state purposes the stable source binding origin is the named
        // binding, not a transient property-get result.
        FrameLocal name, st
    | J.ERead(baseExpr, key, _) | J.EDelete(baseExpr, key) ->
        let baseVal, st = evalExpr st baseExpr
        let st = push baseVal st
        let st = match key with J.Computed k -> let _, st = evalExpr st k in st | _ -> st
        let _, st = pop st
        let kind = match key with J.Computed _ -> ResultPropGetDyn | _ -> ResultPropGet
        freshEvalKind kind st
    | J.EWrite(baseExpr, key, value, _) ->
        let baseVal, st = evalExpr st baseExpr
        let st = push baseVal st
        let st = match key with J.Computed k -> let _, st = evalExpr st k in st | _ -> st
        let _, st = evalExpr st value
        let _, st = pop st
        freshEvalKind ResultPropSet st
    | J.ECall(J.ERead(baseExpr, key, false), Some _, args, J.CallKind.Method, _) ->
        let baseVal, st = evalExpr st baseExpr
        let st = push baseVal st
        let st =
            match key with
            | J.Computed keyExpr ->
                let _, st = evalExpr st keyExpr
                st
            | _ -> st
        let _, st = pop st
        let propKind =
            match key with
            | J.Computed _ -> ResultPropGetDyn
            | _ -> ResultPropGet
        let callee, st = freshEvalKind propKind st
        let st = push callee st |> push baseVal
        let st = evalAndPushAll evalExpr st args
        let st = popN (2 + args.Length) st
        freshEvalKind ResultCall st
    | J.ECall(target, thisArg, args, _, _) ->
        let tv, st = evalExpr st target
        let st = push tv st
        let st =
            match thisArg with
            | Some t ->
                let thisVal, st = evalExpr st t
                push thisVal st
            | None -> st
        let st = evalAndPushAll evalExpr st args
        let popCount = 1 + args.Length + (if thisArg.IsSome then 1 else 0)
        let st = popN popCount st
        freshEvalKind ResultCall st
    | J.EBuiltinCall(_, args) ->
        let st = evalAndPushAll evalExpr st args
        let st = popN args.Length st
        freshEvalKind ResultCall st
    | J.EObject props ->
        let builder, st = freshEvalKind ResultNewObject st
        let st = push builder st
        let evalProp st (k, v) =
            let st =
                match k with
                | J.Computed e ->
                    let _, st = evalExpr st e
                    st
                | _ -> st
            let _, st = evalExpr st v
            st
        let st = props |> List.fold evalProp st
        let _, st = pop st
        builder, st
    | J.EArray items ->
        let builder, st = freshEvalKind ResultNewArray st
        let st = push builder st
        let st = items |> List.fold (fun st item -> snd (evalExpr st item)) st
        let _, st = pop st
        builder, st
    | J.ESequence items ->
        let last, st =
            items |> List.fold (fun (_last, st) item ->
                let v, st = evalExpr st item
                v, st) (FrameConst Js.Value.Tagged.Tag.Undefined, st)
        last, st
    | J.EFunction _ -> freshEval st

let rec private walkStmt (st: WalkState) (stmt: J.Stmt) : WalkState =
    match stmt with
    | J.SExpr e | J.SExportDefault e -> snd (evalExpr st e)
    | J.SThrow e ->
        let st = withCompletionControl completionKindThrow st
        snd (evalExpr st e)
    | J.SReturn e ->
        match e with
        | Some e ->
            let st = withCompletionControl completionKindReturn st
            snd (evalExpr st e)
        | None -> st
    | J.SVarDecl decls ->
        decls |> List.fold (fun st d -> d.Value |> Option.map (fun e -> snd (evalExpr st e)) |> Option.defaultValue st) st
    | J.SBlock body | J.SLabel(_, body) | J.SWith(_, body) -> walkStmts st body
    | J.SFunctionDecl _ -> st
    | J.SBreak _ | J.SContinue _ | J.SExportNamed _ -> st
    | J.SIf(cond, thn, els) ->
        let _, st = evalExpr st cond
        let stT = walkStmts st thn
        let stE = els |> Option.map (walkStmts st) |> Option.defaultValue st
        { st with NextTemp = max stT.NextTemp stE.NextTemp; NextSafepoint = max stT.NextSafepoint stE.NextSafepoint; Safepoints = stT.Safepoints @ (stE.Safepoints |> List.skip st.Safepoints.Length) }
    | J.STry(body, catchClause, finallyBody) ->
        let stBodyIn =
            st
            |> fun st -> if catchClause.IsSome then pushCatchControl st else st
            |> fun st -> if finallyBody.IsSome then pushFinallyControl st else st
        let stBody = walkStmts stBodyIn body
        let stCatchIn = if finallyBody.IsSome then pushFinallyControl st else st
        let stCatch = catchClause |> Option.map (fun c -> walkStmts stCatchIn c.Body) |> Option.defaultValue stCatchIn
        let st =
            { stBody with
                NextTemp = max stBody.NextTemp stCatch.NextTemp
                NextSafepoint = max stBody.NextSafepoint stCatch.NextSafepoint
                Safepoints = stBody.Safepoints @ (stCatch.Safepoints |> List.skip stCatchIn.Safepoints.Length)
                ControlStack = st.ControlStack }
        finallyBody |> Option.map (walkStmts st) |> Option.defaultValue st
    | J.SSwitch(expr, cases) ->
        let _, st = evalExpr st expr
        cases |> List.fold (fun st c ->
            let st = c.Test |> Option.map (fun e -> snd (evalExpr st e)) |> Option.defaultValue st
            walkStmts st c.Body) st
    | J.SLoop(_, init, cond, step, body) ->
        let st = init |> Option.map (walkStmt st) |> Option.defaultValue st
        let st = cond |> Option.map (fun e -> snd (evalExpr st e)) |> Option.defaultValue st
        let st = walkStmts st body
        step |> Option.map (fun e -> snd (evalExpr st e)) |> Option.defaultValue st

and private walkStmts st stmts =
    stmts |> List.fold walkStmt st

let analyzeProgram (program: J.Program) : Safepoint list =
    (walkStmts empty program.Body).Safepoints

let analyzeFunction (fn: J.FuncDef) : Safepoint list =
    (walkStmts empty fn.Body).Safepoints

let private descriptorOfSafepoint siteId ordinal (point: Safepoint) =
    {
        SiteId = siteId
        Ordinal = ordinal
        Pending = point.Pending
        ResumeValue = point.ResumeValue
        EvalStack = point.EvalStack
        ControlStack = point.ControlStack
    }

let private metadataScopeFromState debugName siteStart st =
    {
        DebugName = debugName
        AwaitSafepoints =
            st.Safepoints
            |> List.mapi (fun i point -> descriptorOfSafepoint (Some(siteStart + i)) (Some i) point)
            |> List.rev
        ResultEvents =
            st.ResultEvents
            |> List.rev
            |> List.map (fun event -> event.Kind, event.Origin)
    }

let private collectChildFunctions body =
    let childFns = ResizeArray<J.FuncDef>()
    let rec walkExpr expr =
        match expr with
        | J.EFunction fn ->
            childFns.Add fn
        | J.EObject props ->
            props |> List.iter (fun (key, value) ->
                match key with
                | J.Computed keyExpr -> walkExpr keyExpr
                | _ -> ()
                walkExpr value)
        | J.EArray items
        | J.ESequence items ->
            items |> List.iter walkExpr
        | J.ERead(baseExpr, J.Computed key, _)
        | J.EDelete(baseExpr, J.Computed key) ->
            walkExpr baseExpr
            walkExpr key
        | J.ERead(baseExpr, _, _)
        | J.EDelete(baseExpr, _) ->
            walkExpr baseExpr
        | J.EWrite(baseExpr, J.Computed key, value, _) ->
            walkExpr baseExpr
            walkExpr key
            walkExpr value
        | J.EWrite(baseExpr, _, value, _) ->
            walkExpr baseExpr
            walkExpr value
        | J.ECall(J.ERead(baseExpr, J.Computed key, false), Some _, args, J.CallKind.Method, _) ->
            walkExpr baseExpr
            walkExpr key
            args |> List.iter walkExpr
        | J.ECall(J.ERead(baseExpr, _, false), Some _, args, J.CallKind.Method, _) ->
            walkExpr baseExpr
            args |> List.iter walkExpr
        | J.ECall(target, thisArg, args, _, _) ->
            walkExpr target
            thisArg |> Option.iter walkExpr
            args |> List.iter walkExpr
        | J.EBuiltinCall(_, args) ->
            args |> List.iter walkExpr
        | J.EAwait inner
        | J.EYield(Some inner)
        | J.EYieldStar inner
        | J.EUnary(_, inner)
        | J.ETypeOf inner ->
            walkExpr inner
        | J.EBinary(_, a, b)
        | J.EAssign(a, b)
        | J.EInstanceOf(a, b)
        | J.EIn(a, b) ->
            walkExpr a
            walkExpr b
        | J.EConditional(cond, thn, els) ->
            walkExpr cond
            walkExpr thn
            walkExpr els
        | J.ELiteral _
        | J.EVar _
        | J.EThis
        | J.EGlobalThis
        | J.EYield None -> ()
    let rec walkStmt stmt =
        match stmt with
        | J.SExpr expr
        | J.SThrow expr
        | J.SExportDefault expr ->
            walkExpr expr
        | J.SReturn value ->
            value |> Option.iter walkExpr
        | J.SBlock body
        | J.SLabel(_, body)
        | J.SWith(_, body) ->
            body |> List.iter walkStmt
        | J.SVarDecl decls ->
            decls |> List.iter (fun decl -> decl.Value |> Option.iter walkExpr)
        | J.SFunctionDecl(_, fn) ->
            childFns.Add fn
        | J.SIf(cond, thn, els) ->
            walkExpr cond
            thn |> List.iter walkStmt
            els |> Option.iter (List.iter walkStmt)
        | J.STry(body, catchClause, finallyBody) ->
            body |> List.iter walkStmt
            catchClause |> Option.iter (fun c -> c.Body |> List.iter walkStmt)
            finallyBody |> Option.iter (List.iter walkStmt)
        | J.SSwitch(expr, cases) ->
            walkExpr expr
            cases |> List.iter (fun case ->
                case.Test |> Option.iter walkExpr
                case.Body |> List.iter walkStmt)
        | J.SLoop(_, init, cond, step, body) ->
            init |> Option.iter walkStmt
            cond |> Option.iter walkExpr
            step |> Option.iter walkExpr
            body |> List.iter walkStmt
        | J.SBreak _
        | J.SContinue _
        | J.SExportNamed _ -> ()
    body |> List.iter walkStmt
    childFns.ToArray()

let rec private exprHasDirectSafepoint expr =
    match expr with
    | J.EAwait _
    | J.EYield _
    | J.EYieldStar _ -> true
    | J.EFunction _ -> false
    | J.EObject props ->
        props
        |> List.exists (fun (key, value) ->
            (match key with J.Computed keyExpr -> exprHasDirectSafepoint keyExpr | _ -> false)
            || exprHasDirectSafepoint value)
    | J.EArray items
    | J.ESequence items ->
        items |> List.exists exprHasDirectSafepoint
    | J.ERead(baseExpr, J.Computed key, _)
    | J.EDelete(baseExpr, J.Computed key) ->
        exprHasDirectSafepoint baseExpr || exprHasDirectSafepoint key
    | J.ERead(baseExpr, _, _)
    | J.EDelete(baseExpr, _) ->
        exprHasDirectSafepoint baseExpr
    | J.EWrite(baseExpr, J.Computed key, value, _) ->
        exprHasDirectSafepoint baseExpr || exprHasDirectSafepoint key || exprHasDirectSafepoint value
    | J.EWrite(baseExpr, _, value, _) ->
        exprHasDirectSafepoint baseExpr || exprHasDirectSafepoint value
    | J.ECall(J.ERead(baseExpr, J.Computed key, false), Some _, args, J.CallKind.Method, _) ->
        exprHasDirectSafepoint baseExpr || exprHasDirectSafepoint key || List.exists exprHasDirectSafepoint args
    | J.ECall(J.ERead(baseExpr, _, false), Some _, args, J.CallKind.Method, _) ->
        exprHasDirectSafepoint baseExpr || List.exists exprHasDirectSafepoint args
    | J.ECall(target, thisArg, args, _, _) ->
        exprHasDirectSafepoint target
        || (thisArg |> Option.exists exprHasDirectSafepoint)
        || List.exists exprHasDirectSafepoint args
    | J.EBuiltinCall(_, args) ->
        args |> List.exists exprHasDirectSafepoint
    | J.EUnary(_, inner)
    | J.ETypeOf inner ->
        exprHasDirectSafepoint inner
    | J.EBinary(_, a, b)
    | J.EAssign(a, b)
    | J.EInstanceOf(a, b)
    | J.EIn(a, b) ->
        exprHasDirectSafepoint a || exprHasDirectSafepoint b
    | J.EConditional(cond, thn, els) ->
        exprHasDirectSafepoint cond || exprHasDirectSafepoint thn || exprHasDirectSafepoint els
    | J.ELiteral _
    | J.EVar _
    | J.EThis
    | J.EGlobalThis -> false

let rec private stmtHasDirectSafepoint stmt =
    match stmt with
    | J.SExpr expr
    | J.SThrow expr
    | J.SExportDefault expr ->
        exprHasDirectSafepoint expr
    | J.SReturn value ->
        value |> Option.exists exprHasDirectSafepoint
    | J.SVarDecl decls ->
        decls |> List.exists (fun decl -> decl.Value |> Option.exists exprHasDirectSafepoint)
    | J.SBlock body
    | J.SLabel(_, body)
    | J.SWith(_, body) ->
        stmtListHasDirectSafepoint body
    | J.SIf(cond, thn, els) ->
        exprHasDirectSafepoint cond
        || stmtListHasDirectSafepoint thn
        || (els |> Option.exists stmtListHasDirectSafepoint)
    | J.STry(body, catchClause, finallyBody) ->
        stmtListHasDirectSafepoint body
        || (catchClause |> Option.exists (fun c -> stmtListHasDirectSafepoint c.Body))
        || (finallyBody |> Option.exists stmtListHasDirectSafepoint)
    | J.SSwitch(expr, cases) ->
        exprHasDirectSafepoint expr
        || (cases |> List.exists (fun c ->
            (c.Test |> Option.exists exprHasDirectSafepoint)
            || stmtListHasDirectSafepoint c.Body))
    | J.SLoop(_, init, cond, step, body) ->
        (init |> Option.exists stmtHasDirectSafepoint)
        || (cond |> Option.exists exprHasDirectSafepoint)
        || (step |> Option.exists exprHasDirectSafepoint)
        || stmtListHasDirectSafepoint body
    | J.SFunctionDecl _
    | J.SReturn None
    | J.SBreak _
    | J.SContinue _
    | J.SExportNamed _ -> false

and private stmtListHasDirectSafepoint body =
    body |> List.exists stmtHasDirectSafepoint

let buildCanonicalFunctionInfoMap (program: J.Program) =
    let infos = Dictionary<J.FuncDef, FunctionInfo>(HashIdentity.Reference)
    let nextId = ref 1
    let rec assignFunction (fn: J.FuncDef) =
        let id = nextId.Value
        nextId.Value <- id + 1
        infos.[fn] <- { Ordinal = id; Name = fn.Name |> Option.defaultValue (sprintf "<b4-fn-%d>" id) }
        collectChildFunctions fn.Body |> Array.iter assignFunction
    collectChildFunctions program.Body |> Array.iter assignFunction
    infos

let buildCanonicalFunctionNameMap (program: J.Program) =
    let names = Dictionary<J.FuncDef, string>(HashIdentity.Reference)
    for KeyValue(fn, info) in buildCanonicalFunctionInfoMap program do
        names.[fn] <- info.Name
    names

let private canonicalFunctionName (names: Dictionary<J.FuncDef, string>) (fn: J.FuncDef) =
    match names.TryGetValue fn with
    | true, name -> name
    | false, _ -> fn.Name |> Option.defaultValue "<anonymous>"

let private canonicalFunctionInfo (infos: Dictionary<J.FuncDef, FunctionInfo>) (fn: J.FuncDef) =
    match infos.TryGetValue fn with
    | true, info -> info
    | false, _ -> { Ordinal = -1; Name = fn.Name |> Option.defaultValue "<anonymous>" }

let collectFunctionFrameMetadataScopesForCps (program: J.Program) : FunctionFrameMetadataScope list =
    let functionNames = buildCanonicalFunctionNameMap program
    let scopes = ResizeArray<FunctionFrameMetadataScope>()
    let scriptState =
        if stmtListHasDirectSafepoint program.Body then walkStmts empty program.Body
        else empty
    let mutable nextSite = 1 + scriptState.Safepoints.Length
    let addFunctionScope fn =
        let debugName = canonicalFunctionName functionNames fn
        if stmtListHasDirectSafepoint fn.Body then
            let st = walkStmts empty fn.Body
            if not st.Safepoints.IsEmpty then
                scopes.Add(metadataScopeFromState debugName nextSite st)
            nextSite <- nextSite + st.Safepoints.Length
    let rec walkExpr e =
        match e with
        | J.EFunction fn ->
            addFunctionScope fn
            walkStmtsForFunctions fn.Body
        | J.EObject props -> props |> List.iter (fun (_, v) -> walkExpr v)
        | J.EArray items | J.ESequence items -> items |> List.iter walkExpr
        | J.ERead(b, J.Computed k, _) | J.EDelete(b, J.Computed k) ->
            walkExpr b
            walkExpr k
        | J.ERead(b, _, _) | J.EDelete(b, _) -> walkExpr b
        | J.EWrite(b, J.Computed k, v, _) ->
            walkExpr b
            walkExpr k
            walkExpr v
        | J.EWrite(b, _, v, _) ->
            walkExpr b
            walkExpr v
        | J.ECall(J.ERead(baseExpr, J.Computed key, false), Some _, args, J.CallKind.Method, _) ->
            walkExpr baseExpr
            walkExpr key
            args |> List.iter walkExpr
        | J.ECall(J.ERead(baseExpr, _, false), Some _, args, J.CallKind.Method, _) ->
            walkExpr baseExpr
            args |> List.iter walkExpr
        | J.ECall(t, thisArg, args, _, _) ->
            walkExpr t
            thisArg |> Option.iter walkExpr
            args |> List.iter walkExpr
        | J.EBuiltinCall(_, args) -> args |> List.iter walkExpr
        | J.EAwait e | J.EUnary(_, e) | J.ETypeOf e -> walkExpr e
        | J.EYield e -> e |> Option.iter walkExpr
        | J.EYieldStar e -> walkExpr e
        | J.EBinary(_, a, b) | J.EAssign(a, b) | J.EInstanceOf(a, b) | J.EIn(a, b) ->
            walkExpr a
            walkExpr b
        | J.EConditional(c, t, e) ->
            walkExpr c
            walkExpr t
            walkExpr e
        | J.ELiteral _ | J.EVar _ | J.EThis | J.EGlobalThis -> ()
    and walkStmtForFunctions s =
        match s with
        | J.SFunctionDecl(_, fn) ->
            addFunctionScope fn
            walkStmtsForFunctions fn.Body
        | J.SExpr e | J.SReturn(Some e) | J.SThrow e | J.SExportDefault e -> walkExpr e
        | J.SVarDecl decls -> decls |> List.iter (fun d -> d.Value |> Option.iter walkExpr)
        | J.SBlock body | J.SLabel(_, body) | J.SWith(_, body) -> walkStmtsForFunctions body
        | J.SIf(c, t, e) ->
            walkExpr c
            walkStmtsForFunctions t
            e |> Option.iter walkStmtsForFunctions
        | J.STry(body, catchClause, finallyBody) ->
            walkStmtsForFunctions body
            catchClause |> Option.iter (fun c -> walkStmtsForFunctions c.Body)
            finallyBody |> Option.iter walkStmtsForFunctions
        | J.SSwitch(e, cases) ->
            walkExpr e
            cases |> List.iter (fun c ->
                c.Test |> Option.iter walkExpr
                walkStmtsForFunctions c.Body)
        | J.SLoop(_, init, cond, step, body) ->
            init |> Option.iter walkStmtForFunctions
            cond |> Option.iter walkExpr
            walkStmtsForFunctions body
            step |> Option.iter walkExpr
        | J.SReturn None | J.SBreak _ | J.SContinue _ | J.SExportNamed _ -> ()
    and walkStmtsForFunctions body =
        body |> List.iter walkStmtForFunctions

    walkStmtsForFunctions program.Body
    if not scriptState.Safepoints.IsEmpty then
        scopes.Add(metadataScopeFromState "<script>" 1 scriptState)
    scopes |> Seq.toList

let private addAwaitSites functionName functionOrdinal (nextSite: int) (points: Safepoint list) =
    let sites =
        points
        |> List.mapi (fun i point ->
            {
                SiteId = nextSite + i
                FunctionName = functionName
                FunctionOrdinal = functionOrdinal
                Ordinal = i
                Safepoint = point
            })
    nextSite + sites.Length, sites

let collectAwaitSites (program: J.Program) : Map<string, AwaitSite list> =
    let functionInfos = buildCanonicalFunctionInfoMap program
    let addSitesToMap (functionName: string) (sites: AwaitSite list) (acc: Map<string, AwaitSite list>) =
        if sites.IsEmpty then acc
        else
            let existing = Map.tryFind functionName acc |> Option.defaultValue []
            Map.add functionName (existing @ sites) acc
    let rec walkExpr nextSite acc e =
        match e with
        | J.EFunction fn ->
            let functionInfo = canonicalFunctionInfo functionInfos fn
            let points =
                if stmtListHasDirectSafepoint fn.Body then analyzeFunction fn
                else []
            let nextSite, sites = addAwaitSites functionInfo.Name (Some functionInfo.Ordinal) nextSite points
            let acc = addSitesToMap functionInfo.Name sites acc
            walkStmtsForFunctions nextSite acc fn.Body
        | J.EObject props -> props |> List.fold (fun (n, a) (_, v) -> walkExpr n a v) (nextSite, acc)
        | J.EArray items | J.ESequence items -> items |> List.fold (fun (n, a) item -> walkExpr n a item) (nextSite, acc)
        | J.ERead(b, J.Computed k, _) | J.EDelete(b, J.Computed k) ->
            let nextSite, acc = walkExpr nextSite acc b
            walkExpr nextSite acc k
        | J.ERead(b, _, _) | J.EDelete(b, _) -> walkExpr nextSite acc b
        | J.EWrite(b, J.Computed k, v, _) ->
            let nextSite, acc = walkExpr nextSite acc b
            let nextSite, acc = walkExpr nextSite acc k
            walkExpr nextSite acc v
        | J.EWrite(b, _, v, _) ->
            let nextSite, acc = walkExpr nextSite acc b
            walkExpr nextSite acc v
        | J.ECall(J.ERead(baseExpr, J.Computed key, false), Some _, args, J.CallKind.Method, _) ->
            let nextSite, acc = walkExpr nextSite acc baseExpr
            let nextSite, acc = walkExpr nextSite acc key
            args |> List.fold (fun (n, a) arg -> walkExpr n a arg) (nextSite, acc)
        | J.ECall(J.ERead(baseExpr, _, false), Some _, args, J.CallKind.Method, _) ->
            let nextSite, acc = walkExpr nextSite acc baseExpr
            args |> List.fold (fun (n, a) arg -> walkExpr n a arg) (nextSite, acc)
        | J.ECall(t, thisArg, args, _, _) ->
            let nextSite, acc = walkExpr nextSite acc t
            let nextSite, acc = thisArg |> Option.map (fun thisExpr -> walkExpr nextSite acc thisExpr) |> Option.defaultValue (nextSite, acc)
            args |> List.fold (fun (n, a) arg -> walkExpr n a arg) (nextSite, acc)
        | J.EBuiltinCall(_, args) -> args |> List.fold (fun (n, a) arg -> walkExpr n a arg) (nextSite, acc)
        | J.EAwait e | J.EUnary(_, e) | J.ETypeOf e -> walkExpr nextSite acc e
        | J.EYield e -> e |> Option.map (fun value -> walkExpr nextSite acc value) |> Option.defaultValue (nextSite, acc)
        | J.EYieldStar e -> walkExpr nextSite acc e
        | J.EBinary(_, a, b) | J.EAssign(a, b) | J.EInstanceOf(a, b) | J.EIn(a, b) ->
            let nextSite, acc = walkExpr nextSite acc a
            walkExpr nextSite acc b
        | J.EConditional(c, t, e) ->
            let nextSite, acc = walkExpr nextSite acc c
            let nextSite, acc = walkExpr nextSite acc t
            walkExpr nextSite acc e
        | J.ELiteral _ | J.EVar _ | J.EThis | J.EGlobalThis -> nextSite, acc
    and walkStmtForFunctions nextSite acc s =
        match s with
        | J.SExpr e | J.SReturn(Some e) | J.SThrow e | J.SExportDefault e -> walkExpr nextSite acc e
        | J.SVarDecl decls ->
            decls |> List.fold (fun (n, a) d -> d.Value |> Option.map (fun value -> walkExpr n a value) |> Option.defaultValue (n, a)) (nextSite, acc)
        | J.SFunctionDecl(name, fn) ->
            let functionInfo = canonicalFunctionInfo functionInfos fn
            let points =
                if stmtListHasDirectSafepoint fn.Body then analyzeFunction fn
                else []
            let nextSite, sites = addAwaitSites functionInfo.Name (Some functionInfo.Ordinal) nextSite points
            let acc = addSitesToMap functionInfo.Name sites acc
            walkStmtsForFunctions nextSite acc fn.Body
        | J.SBlock body | J.SLabel(_, body) | J.SWith(_, body) -> walkStmtsForFunctions nextSite acc body
        | J.SIf(c, t, e) ->
            let nextSite, acc = walkExpr nextSite acc c
            let nextSite, acc = walkStmtsForFunctions nextSite acc t
            e |> Option.map (fun body -> walkStmtsForFunctions nextSite acc body) |> Option.defaultValue (nextSite, acc)
        | J.STry(body, catchClause, finallyBody) ->
            let nextSite, acc = walkStmtsForFunctions nextSite acc body
            let nextSite, acc = catchClause |> Option.map (fun c -> walkStmtsForFunctions nextSite acc c.Body) |> Option.defaultValue (nextSite, acc)
            finallyBody |> Option.map (fun body -> walkStmtsForFunctions nextSite acc body) |> Option.defaultValue (nextSite, acc)
        | J.SSwitch(e, cases) ->
            let nextSite, acc = walkExpr nextSite acc e
            cases
            |> List.fold (fun (n, a) c ->
                let n, a = c.Test |> Option.map (fun test -> walkExpr n a test) |> Option.defaultValue (n, a)
                walkStmtsForFunctions n a c.Body) (nextSite, acc)
        | J.SLoop(_, init, cond, step, body) ->
            let nextSite, acc = init |> Option.map (fun initStmt -> walkStmtForFunctions nextSite acc initStmt) |> Option.defaultValue (nextSite, acc)
            let nextSite, acc = cond |> Option.map (fun condExpr -> walkExpr nextSite acc condExpr) |> Option.defaultValue (nextSite, acc)
            let nextSite, acc = walkStmtsForFunctions nextSite acc body
            step |> Option.map (fun stepExpr -> walkExpr nextSite acc stepExpr) |> Option.defaultValue (nextSite, acc)
        | J.SReturn None | J.SBreak _ | J.SContinue _ | J.SExportNamed _ -> nextSite, acc
    and walkStmtsForFunctions nextSite acc body =
        body |> List.fold (fun (n, a) stmt -> walkStmtForFunctions n a stmt) (nextSite, acc)

    let scriptPoints =
        if stmtListHasDirectSafepoint program.Body then analyzeProgram program
        else []
    let nextSite, scriptSites = addAwaitSites "<script>" (Some 0) 1 scriptPoints
    let acc = if scriptSites.IsEmpty then Map.empty else Map.add "<script>" scriptSites Map.empty
    snd (walkStmtsForFunctions nextSite acc program.Body)

let collectFunctionResultOriginEvents (fn: J.FuncDef) : ResultOriginEvent list =
    (walkStmts empty fn.Body).ResultEvents

let collectResultOriginEvents (program: J.Program) : ResultOriginEvent list =
    let events = ResizeArray<ResultOriginEvent>()
    events.AddRange((walkStmts empty program.Body).ResultEvents)
    let rec walkExpr e =
        match e with
        | J.EFunction fn ->
            events.AddRange(collectFunctionResultOriginEvents fn)
            walkStmtsForFunctions fn.Body
        | J.EObject props -> props |> List.iter (fun (_, v) -> walkExpr v)
        | J.EArray items | J.ESequence items -> items |> List.iter walkExpr
        | J.ERead(b, J.Computed k, _) | J.EDelete(b, J.Computed k) ->
            walkExpr b
            walkExpr k
        | J.ERead(b, _, _) | J.EDelete(b, _) -> walkExpr b
        | J.EWrite(b, J.Computed k, v, _) ->
            walkExpr b
            walkExpr k
            walkExpr v
        | J.EWrite(b, _, v, _) ->
            walkExpr b
            walkExpr v
        | J.ECall(J.ERead(baseExpr, J.Computed key, false), Some _, args, J.CallKind.Method, _) ->
            walkExpr baseExpr
            walkExpr key
            args |> List.iter walkExpr
        | J.ECall(J.ERead(baseExpr, _, false), Some _, args, J.CallKind.Method, _) ->
            walkExpr baseExpr
            args |> List.iter walkExpr
        | J.ECall(t, thisArg, args, _, _) ->
            walkExpr t
            thisArg |> Option.iter walkExpr
            args |> List.iter walkExpr
        | J.EBuiltinCall(_, args) -> args |> List.iter walkExpr
        | J.EAwait e | J.EUnary(_, e) | J.ETypeOf e -> walkExpr e
        | J.EYield e -> e |> Option.iter walkExpr
        | J.EYieldStar e -> walkExpr e
        | J.EBinary(_, a, b) | J.EAssign(a, b) | J.EInstanceOf(a, b) | J.EIn(a, b) ->
            walkExpr a
            walkExpr b
        | J.EConditional(c, t, e) ->
            walkExpr c
            walkExpr t
            walkExpr e
        | J.ELiteral _ | J.EVar _ | J.EThis | J.EGlobalThis -> ()
    and walkStmtForFunctions s =
        match s with
        | J.SFunctionDecl(_, fn) ->
            events.AddRange(collectFunctionResultOriginEvents fn)
            walkStmtsForFunctions fn.Body
        | J.SExpr e | J.SReturn(Some e) | J.SThrow e | J.SExportDefault e -> walkExpr e
        | J.SVarDecl decls -> decls |> List.iter (fun d -> d.Value |> Option.iter walkExpr)
        | J.SBlock body | J.SLabel(_, body) | J.SWith(_, body) -> walkStmtsForFunctions body
        | J.SIf(c, t, e) ->
            walkExpr c
            walkStmtsForFunctions t
            e |> Option.iter walkStmtsForFunctions
        | J.STry(body, catchClause, finallyBody) ->
            walkStmtsForFunctions body
            catchClause |> Option.iter (fun c -> walkStmtsForFunctions c.Body)
            finallyBody |> Option.iter walkStmtsForFunctions
        | J.SSwitch(e, cases) ->
            walkExpr e
            cases |> List.iter (fun c ->
                c.Test |> Option.iter walkExpr
                walkStmtsForFunctions c.Body)
        | J.SLoop(_, init, cond, step, body) ->
            init |> Option.iter walkStmtForFunctions
            cond |> Option.iter walkExpr
            walkStmtsForFunctions body
            step |> Option.iter walkExpr
        | J.SReturn None | J.SBreak _ | J.SContinue _ | J.SExportNamed _ -> ()
    and walkStmtsForFunctions body =
        body |> List.iter walkStmtForFunctions

    walkStmtsForFunctions program.Body
    events |> Seq.toList

let collectFunctionSafepoints (program: J.Program) : Map<string, Safepoint list> =
    collectAwaitSites program
    |> Map.map (fun _ sites -> sites |> List.map (fun site -> site.Safepoint))

let private collectLocalNamesFromFunction (fn: J.FuncDef) =
    let rec expr acc e =
        match e with
        | J.EFunction _ -> acc
        | J.EObject props -> props |> List.fold (fun a (_, v) -> expr a v) acc
        | J.EArray items | J.ESequence items -> items |> List.fold expr acc
        | J.ERead(b, J.Computed k, _) | J.EDelete(b, J.Computed k) -> expr (expr acc b) k
        | J.ERead(b, _, _) | J.EDelete(b, _) -> expr acc b
        | J.EWrite(b, J.Computed k, v, _) -> expr (expr (expr acc b) k) v
        | J.EWrite(b, _, v, _) -> expr (expr acc b) v
        | J.ECall(J.ERead(baseExpr, J.Computed key, false), Some _, args, J.CallKind.Method, _) ->
            let acc = expr acc baseExpr
            let acc = expr acc key
            args |> List.fold expr acc
        | J.ECall(J.ERead(baseExpr, _, false), Some _, args, J.CallKind.Method, _) ->
            let acc = expr acc baseExpr
            args |> List.fold expr acc
        | J.ECall(t, thisArg, args, _, _) ->
            let acc = expr acc t
            let acc = thisArg |> Option.map (expr acc) |> Option.defaultValue acc
            args |> List.fold expr acc
        | J.EBuiltinCall(_, args) -> args |> List.fold expr acc
        | J.EAwait e | J.EUnary(_, e) | J.ETypeOf e -> expr acc e
        | J.EYield e -> e |> Option.map (expr acc) |> Option.defaultValue acc
        | J.EYieldStar e -> expr acc e
        | J.EBinary(_, a, b) | J.EAssign(a, b) | J.EInstanceOf(a, b) | J.EIn(a, b) -> expr (expr acc a) b
        | J.EConditional(c, t, e) -> expr (expr (expr acc c) t) e
        | J.ELiteral _ | J.EVar _ | J.EThis | J.EGlobalThis -> acc
    let rec stmt acc s =
        match s with
        | J.SExpr e | J.SReturn(Some e) | J.SThrow e | J.SExportDefault e -> expr acc e
        | J.SVarDecl decls ->
            decls
            |> List.fold (fun a d ->
                let a = Set.add d.Name a
                d.Value |> Option.map (expr a) |> Option.defaultValue a) acc
        | J.SFunctionDecl(name, _) -> Set.add name acc
        | J.SBlock body | J.SLabel(_, body) | J.SWith(_, body) -> body |> List.fold stmt acc
        | J.SIf(c, t, e) ->
            let acc = expr acc c
            let acc = t |> List.fold stmt acc
            e |> Option.map (List.fold stmt acc) |> Option.defaultValue acc
        | J.STry(body, catchClause, finallyBody) ->
            let acc = body |> List.fold stmt acc
            let acc =
                match catchClause with
                | Some c ->
                    let acc = c.Binding |> Option.map (fun b -> Set.add b acc) |> Option.defaultValue acc
                    c.Body |> List.fold stmt acc
                | None -> acc
            finallyBody |> Option.map (List.fold stmt acc) |> Option.defaultValue acc
        | J.SSwitch(e, cases) ->
            let acc = expr acc e
            cases |> List.fold (fun a c ->
                let a = c.Test |> Option.map (expr a) |> Option.defaultValue a
                c.Body |> List.fold stmt a) acc
        | J.SLoop(_, init, cond, step, body) ->
            let acc = init |> Option.map (stmt acc) |> Option.defaultValue acc
            let acc = cond |> Option.map (expr acc) |> Option.defaultValue acc
            let acc = body |> List.fold stmt acc
            step |> Option.map (expr acc) |> Option.defaultValue acc
        | J.SReturn None | J.SBreak _ | J.SContinue _ | J.SExportNamed _ -> acc
    let initial =
        Set.empty
        |> Set.union (Set.ofList fn.Parameters)
        |> fun s -> fn.RestParameter |> Option.map (fun r -> Set.add r s) |> Option.defaultValue s
        |> fun s -> fn.SelfBinding |> Option.map (fun n -> Set.add n s) |> Option.defaultValue s
        |> fun s -> fn.Name |> Option.map (fun n -> Set.add n s) |> Option.defaultValue s
    fn.Body |> List.fold stmt initial

let collectFunctionLocalNames (program: J.Program) : Map<string, Set<string>> =
    let rec walkExpr acc e =
        match e with
        | J.EFunction fn ->
            let acc =
                match fn.Name with
                | Some name -> Map.add name (collectLocalNamesFromFunction fn) acc
                | None -> acc
            walkStmts acc fn.Body
        | J.EObject props -> props |> List.fold (fun a (_, v) -> walkExpr a v) acc
        | J.EArray items | J.ESequence items -> items |> List.fold walkExpr acc
        | J.ERead(b, J.Computed k, _) | J.EDelete(b, J.Computed k) -> walkExpr (walkExpr acc b) k
        | J.ERead(b, _, _) | J.EDelete(b, _) -> walkExpr acc b
        | J.EWrite(b, J.Computed k, v, _) -> walkExpr (walkExpr (walkExpr acc b) k) v
        | J.EWrite(b, _, v, _) -> walkExpr (walkExpr acc b) v
        | J.ECall(J.ERead(baseExpr, J.Computed key, false), Some _, args, J.CallKind.Method, _) ->
            let acc = walkExpr acc baseExpr
            let acc = walkExpr acc key
            args |> List.fold walkExpr acc
        | J.ECall(J.ERead(baseExpr, _, false), Some _, args, J.CallKind.Method, _) ->
            let acc = walkExpr acc baseExpr
            args |> List.fold walkExpr acc
        | J.ECall(t, thisArg, args, _, _) ->
            let acc = walkExpr acc t
            let acc = thisArg |> Option.map (walkExpr acc) |> Option.defaultValue acc
            args |> List.fold walkExpr acc
        | J.EBuiltinCall(_, args) -> args |> List.fold walkExpr acc
        | J.EAwait e | J.EUnary(_, e) | J.ETypeOf e -> walkExpr acc e
        | J.EYield e -> e |> Option.map (walkExpr acc) |> Option.defaultValue acc
        | J.EYieldStar e -> walkExpr acc e
        | J.EBinary(_, a, b) | J.EAssign(a, b) | J.EInstanceOf(a, b) | J.EIn(a, b) -> walkExpr (walkExpr acc a) b
        | J.EConditional(c, t, e) -> walkExpr (walkExpr (walkExpr acc c) t) e
        | J.ELiteral _ | J.EVar _ | J.EThis | J.EGlobalThis -> acc
    and walkStmt acc s =
        match s with
        | J.SFunctionDecl(name, fn) ->
            let acc = Map.add name (collectLocalNamesFromFunction fn) acc
            walkStmts acc fn.Body
        | J.SExpr e | J.SReturn(Some e) | J.SThrow e | J.SExportDefault e -> walkExpr acc e
        | J.SVarDecl decls -> decls |> List.fold (fun a d -> d.Value |> Option.map (walkExpr a) |> Option.defaultValue a) acc
        | J.SBlock body | J.SLabel(_, body) | J.SWith(_, body) -> walkStmts acc body
        | J.SIf(c, t, e) ->
            let acc = walkExpr acc c
            let acc = walkStmts acc t
            e |> Option.map (walkStmts acc) |> Option.defaultValue acc
        | J.STry(body, catchClause, finallyBody) ->
            let acc = walkStmts acc body
            let acc = catchClause |> Option.map (fun c -> walkStmts acc c.Body) |> Option.defaultValue acc
            finallyBody |> Option.map (walkStmts acc) |> Option.defaultValue acc
        | J.SSwitch(e, cases) ->
            let acc = walkExpr acc e
            cases |> List.fold (fun a c ->
                let a = c.Test |> Option.map (walkExpr a) |> Option.defaultValue a
                walkStmts a c.Body) acc
        | J.SLoop(_, init, cond, step, body) ->
            let acc = init |> Option.map (walkStmt acc) |> Option.defaultValue acc
            let acc = cond |> Option.map (walkExpr acc) |> Option.defaultValue acc
            let acc = walkStmts acc body
            step |> Option.map (walkExpr acc) |> Option.defaultValue acc
        | J.SReturn None | J.SBreak _ | J.SContinue _ | J.SExportNamed _ -> acc
    and walkStmts acc body =
        body |> List.fold walkStmt acc

    walkStmts Map.empty program.Body

let collectAwaitSafepointDescriptors (program: J.Program) : AwaitSafepointDescriptor list =
    collectAwaitSites program
    |> Seq.collect (fun kv -> kv.Value)
    |> Seq.sortBy (fun site -> site.SiteId)
    |> Seq.map (fun site ->
        {
            SiteId = Some site.SiteId
            Ordinal = Some site.Ordinal
            Pending = site.Safepoint.Pending
            ResumeValue = site.Safepoint.ResumeValue
            EvalStack = site.Safepoint.EvalStack
            ControlStack = site.Safepoint.ControlStack
        })
    |> Seq.toList

let rec formatOrigin = function
    | FrameThis -> "this"
    | FrameArg i -> sprintf "arg[%d]" i
    | FrameLocal n -> sprintf "local[%s]" n
    | FrameCapture i -> sprintf "capture[%d]" i
    | FrameEval i -> sprintf "eval[%d]" i
    | FrameResult i -> sprintf "result[%d]" i
    | FrameControl i -> sprintf "control[%d]" i
    | FrameCatch i -> sprintf "catch[%d]" i
    | FrameCompletionKind CompletionNormal -> "completionKind[normal]"
    | FrameCompletionKind CompletionReturn -> "completionKind[return]"
    | FrameCompletionKind CompletionThrow -> "completionKind[throw]"
    | FrameCompletionKind(CompletionBreak label) -> sprintf "completionKind[break:%s]" (defaultArg label "")
    | FrameCompletionKind(CompletionContinue label) -> sprintf "completionKind[continue:%s]" (defaultArg label "")
    | FrameCompletionValue v -> sprintf "completionValue[%s]" (formatOrigin v)
    | FrameConst bits -> sprintf "const(0x%X)" (uint64 bits)
    | FrameGlobalThis -> "globalThis"
    | FrameEnv -> "env"
    | FrameEnvSlot i -> sprintf "env[%d]" i
    | FrameAsyncPromise -> "asyncPromise"
    | FrameAsyncResolve -> "asyncResolve"
    | FrameAsyncReject -> "asyncReject"
    | FrameClosure(name, _) -> sprintf "closure(%s)" name
    | FrameBox(name, initial) -> sprintf "box(%s=%s)" name (formatOrigin initial)
    | FrameProperty(baseOrigin, name) -> sprintf "%s.%s" (formatOrigin baseOrigin) name
    | FrameUnknown s -> sprintf "unknown(%s)" s

let formatSafepoint sp =
    let stack = sp.EvalStack |> List.mapi (fun i o -> sprintf "eval[%d]=%s" i (formatOrigin o)) |> String.concat ","
    let control = sp.ControlStack |> List.mapi (fun i o -> sprintf "control[%d]=%s" i (formatOrigin o)) |> String.concat ","
    sprintf "point=%d pending=%s resume=%s stack=[%s] control=[%s] shape=%s" sp.Id (formatOrigin sp.Pending) (formatOrigin sp.ResumeValue) stack control sp.Shape

let formatAwaitSite site =
    sprintf "site=%d fn=%s fnOrdinal=%s ordinal=%d %s"
        site.SiteId
        site.FunctionName
        (site.FunctionOrdinal |> Option.map string |> Option.defaultValue "-")
        site.Ordinal
        (formatSafepoint site.Safepoint)
