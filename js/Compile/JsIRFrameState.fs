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
    /// Identity of the suspension node this safepoint belongs to, read straight
    /// off the JsIR node (EAwait/EYield siteId). Never a walk-order counter.
    SiteId: int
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
    /// == Safepoint.SiteId == the JsIR node's stamped id.
    SiteId: int
    FunctionName: string
    /// The owning function's JsIR FuncId (0 = top-level program body).
    FunctionOrdinal: int option
    /// Position of this site within its function, for diagnostics only. Identity
    /// is SiteId; nothing may correlate tiers by this sequence number.
    Ordinal: int
    Safepoint: Safepoint
}

type ResultOriginEvent = {
    Kind: FrameResultKind
    Origin: FrameSlotOrigin
}

type private WalkState = {
    NextTemp: int
    Stack: FrameSlotOrigin list
    Safepoints: Safepoint list
    ResultEvents: ResultOriginEvent list
    ControlStack: FrameSlotOrigin list
}

let private empty = { NextTemp = 0; Stack = []; Safepoints = []; ResultEvents = []; ControlStack = [] }

/// The one canonical function name. Both tiers derive it from the JsIR FuncId,
/// so a rewritten (pruned/lifted) tree still names the same function.
let canonicalFunctionName (fn: J.FuncDef) =
    fn.Name |> Option.defaultValue (sprintf "<b4-fn-%d>" fn.FuncId)

let [<Literal>] ScriptFunctionName = "<script>"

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
        | J.EAwait(_, e) -> sprintf "Await(%s)" (go (depth - 1) e)
        | J.EYield(_, e) -> sprintf "Yield(%s)" (e |> Option.map (go (depth - 1)) |> Option.defaultValue "")
        | J.EYieldStar(_, e) -> sprintf "YieldStar(%s)" (go (depth - 1) e)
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

let private addSafepoint siteId pending resume shape st =
    let controlStack =
        st.ControlStack
        |> List.map (function FrameCompletionValue(FrameUnknown "<pending-completion-value>") -> FrameCompletionValue resume | o -> o)
    let sp = { SiteId = siteId; EvalStack = st.Stack @ [resume]; Pending = pending; ResumeValue = resume; ControlStack = controlStack; Shape = shape }
    let nextTemp =
        match resume with
        | FrameEval i -> max st.NextTemp (i + 1)
        | _ -> st.NextTemp
    { st with NextTemp = nextTemp; Safepoints = st.Safepoints @ [sp] }

/// Evaluate an expression left-to-right, returning the origin of its result.
/// Complex results become fresh FrameResult identities; source variables become
/// FrameLocal by name. This is a canonical abstract model, not physical codegen.
let rec private evalExpr (st: WalkState) (expr: J.Expr) : FrameSlotOrigin * WalkState =
    match expr with
    | J.ELiteral lit -> literalOrigin lit, st
    | J.EVar name -> FrameLocal name, st
    | J.EThis -> FrameThis, st
    | J.EGlobalThis -> FrameGlobalThis, st
    | J.EAwait(siteId, inner) ->
        let awaited, st = evalExpr st inner
        let resume = FrameEval st.Stack.Length
        let st = addSafepoint siteId awaited resume (recExprShape expr) st
        resume, st
    | J.EYield(siteId, inner) ->
        let pending, st = match inner with Some e -> evalExpr st e | None -> FrameConst Js.Value.Tagged.Tag.Undefined, st
        let resume = FrameEval st.Stack.Length
        let st = addSafepoint siteId pending resume (recExprShape expr) st
        resume, st
    | J.EYieldStar(_, inner) ->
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
        let st = { st with NextTemp = max stT.NextTemp stE.NextTemp; Safepoints = stT.Safepoints @ (stE.Safepoints |> List.skip st.Safepoints.Length) }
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
        { st with NextTemp = max stT.NextTemp stE.NextTemp; Safepoints = stT.Safepoints @ (stE.Safepoints |> List.skip st.Safepoints.Length) }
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

let private descriptorOfSafepoint ordinal (point: Safepoint) =
    {
        SiteId = point.SiteId
        Ordinal = ordinal
        Pending = point.Pending
        ResumeValue = point.ResumeValue
        EvalStack = point.EvalStack
        ControlStack = point.ControlStack
    }

/// One function's canonical frame metadata. The safepoints are a set keyed by the
/// SiteId of the JsIR node that produced each one — their order carries no meaning
/// and nothing downstream may consume them positionally.
let private metadataScopeFromState funcId st =
    {
        FuncId = funcId
        AwaitSafepoints = st.Safepoints |> List.mapi (fun i point -> descriptorOfSafepoint i point)
        ResultEvents =
            st.ResultEvents
            |> List.rev
            |> List.map (fun event -> event.Kind, event.Origin)
    }

/// Direct child functions of `body`, via THE canonical JsIR child-function walk.
let private collectChildFunctions body =
    J.Traversal.collectChildFunctions body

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

/// Every function in the program, in JsIR declaration order: a function is
/// listed before the functions nested inside it. Identity comes from the node
/// (`fn.FuncId`), never from a reference-keyed side table, so this survives any
/// structural rewrite of the tree.
let rec private enumerateFunctions (body: J.Stmt list) : J.FuncDef list =
    collectChildFunctions body
    |> List.collect (fun fn -> fn :: enumerateFunctions fn.Body)

let private safepointsOfBody (body: J.Stmt list) =
    if stmtListHasDirectSafepoint body then (walkStmts empty body).Safepoints
    else []

let private awaitSitesOfBody functionName funcId (points: Safepoint list) =
    points
    |> List.mapi (fun i point ->
        {
            SiteId = point.SiteId
            FunctionName = functionName
            FunctionOrdinal = Some funcId
            Ordinal = i
            Safepoint = point
        })

/// Canonical await/yield sites of a program, in JsIR order. Every SiteId is read
/// off the JsIR node that created it.
let collectAwaitSiteList (program: J.Program) : AwaitSite list =
    let scriptSites =
        awaitSitesOfBody ScriptFunctionName J.ProgramFuncId (safepointsOfBody program.Body)
    let functionSites =
        enumerateFunctions program.Body
        |> List.collect (fun fn ->
            awaitSitesOfBody (canonicalFunctionName fn) fn.FuncId (safepointsOfBody fn.Body))
    scriptSites @ functionSites

/// THE canonical safepoint map: SiteId -> Safepoint (frame layout). Both tiers
/// look a suspension point up by the id stamped on its JsIR node. A miss is a
/// bug, not a cue to fall back to a cursor.
let collectAwaitSitesBySiteId (program: J.Program) : Map<int, AwaitSite> =
    (Map.empty, collectAwaitSiteList program)
    ||> List.fold (fun acc site ->
        match Map.tryFind site.SiteId acc with
        | Some existing ->
            failwithf
                "JsIR suspension site id %d is not unique (claimed by %s and %s)"
                site.SiteId existing.FunctionName site.FunctionName
        | None -> Map.add site.SiteId site acc)

let collectAwaitSites (program: J.Program) : Map<string, AwaitSite list> =
    (Map.empty, collectAwaitSiteList program)
    ||> List.fold (fun acc site ->
        let existing = Map.tryFind site.FunctionName acc |> Option.defaultValue []
        Map.add site.FunctionName (existing @ [site]) acc)

/// Frame metadata for every function that suspends, keyed by JsIR FuncId. The CPS
/// tier looks a scope up by the FuncId owning the site ids it is emitting, so this
/// list's order is irrelevant and duplicate FuncDefs (a rewritten tree may embed
/// the same function twice) collapse onto the same scope.
let collectFunctionFrameMetadataScopesForCps (program: J.Program) : FunctionFrameMetadataScope list =
    let scopes = ResizeArray<FunctionFrameMetadataScope>()
    for fn in enumerateFunctions program.Body do
        let st =
            if stmtListHasDirectSafepoint fn.Body then walkStmts empty fn.Body
            else empty
        if not st.Safepoints.IsEmpty then
            scopes.Add(metadataScopeFromState fn.FuncId st)
    let scriptState =
        if stmtListHasDirectSafepoint program.Body then walkStmts empty program.Body
        else empty
    if not scriptState.Safepoints.IsEmpty then
        scopes.Add(metadataScopeFromState J.ProgramFuncId scriptState)
    scopes |> Seq.toList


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
    sprintf "point=%d pending=%s resume=%s stack=[%s] control=[%s] shape=%s" sp.SiteId (formatOrigin sp.Pending) (formatOrigin sp.ResumeValue) stack control sp.Shape

let formatAwaitSite site =
    sprintf "site=%d fn=%s fnOrdinal=%s ordinal=%d %s"
        site.SiteId
        site.FunctionName
        (site.FunctionOrdinal |> Option.map string |> Option.defaultValue "-")
        site.Ordinal
        (formatSafepoint site.Safepoint)
