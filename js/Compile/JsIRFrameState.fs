/// Canonical JSIR frame-state walk for OSR/deopt metadata.
///
/// This pass does not lower JS. It defines the abstract l2r evaluation stack
/// that baseline and CPS/optimized code should agree on at safepoints. Unnamed
/// intermediates are identified by stack position (`FrameEval i`) rather than by
/// backend-generated temporary names.
module Js.Compile.JsIRFrameState

open Js.IR.FrameState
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

let private popFinallyControl st =
    match st.ControlStack with
    | [] | [_] -> { st with ControlStack = [] }
    | xs -> { st with ControlStack = xs |> List.rev |> List.skip 2 |> List.rev }

let private freshEvalKind kind st =
    let origin = FrameEval st.NextTemp
    origin, { st with NextTemp = st.NextTemp + 1; ResultEvents = st.ResultEvents @ [{ Kind = kind; Origin = origin }] }

let private freshEval st = freshEvalKind ResultEval st

let private push origin st = { st with Stack = st.Stack @ [origin] }
let private pop st =
    match List.rev st.Stack with
    | top :: restRev -> top, { st with Stack = List.rev restRev }
    | [] -> FrameUnknown "<empty-eval-stack>", st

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
/// Complex results become fresh FrameEval temps; source variables become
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
    | J.ECall(target, thisArg, args, _, _) ->
        let tv, st = evalExpr st target
        let st = push tv st
        let st =
            match thisArg with
            | Some t ->
                let thisVal, st = evalExpr st t
                push thisVal st
            | None -> st
        let st =
            args |> List.fold (fun st arg ->
                let av, st = evalExpr st arg
                push av st) st
        let rec popN n st =
            if n <= 0 then st
            else
                let _, st = pop st
                popN (n - 1) st
        let popCount = 1 + args.Length + (if thisArg.IsSome then 1 else 0)
        let st = popN popCount st
        freshEvalKind ResultCall st
    | J.EBuiltinCall(_, args) ->
        let st =
            args |> List.fold (fun st arg ->
                let av, st = evalExpr st arg
                push av st) st
        let rec popN n st =
            if n <= 0 then st
            else
                let _, st = pop st
                popN (n - 1) st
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
        let st = if st.ControlStack.IsEmpty then st else { st with ControlStack = [completionKindThrow; completionValuePlaceholder] }
        snd (evalExpr st e)
    | J.SReturn e ->
        match e with
        | Some e ->
            let st = if st.ControlStack.IsEmpty then st else { st with ControlStack = [completionKindReturn; completionValuePlaceholder] }
            snd (evalExpr st e)
        | None -> st
    | J.SVarDecl decls ->
        decls |> List.fold (fun st d -> d.Value |> Option.map (fun e -> snd (evalExpr st e)) |> Option.defaultValue st) st
    | J.SBlock body | J.SLabel(_, body) | J.SWith(_, body) -> walkStmts st body
    | J.SFunctionDecl(_, fn) -> walkStmts st fn.Body
    | J.SBreak _ | J.SContinue _ | J.SExportNamed _ -> st
    | J.SIf(cond, thn, els) ->
        let _, st = evalExpr st cond
        let stT = walkStmts st thn
        let stE = els |> Option.map (walkStmts st) |> Option.defaultValue st
        { st with NextTemp = max stT.NextTemp stE.NextTemp; NextSafepoint = max stT.NextSafepoint stE.NextSafepoint; Safepoints = stT.Safepoints @ (stE.Safepoints |> List.skip st.Safepoints.Length) }
    | J.STry(body, catchClause, finallyBody) ->
        let stBodyIn = if finallyBody.IsSome then pushFinallyControl st else st
        let stBody = walkStmts stBodyIn body
        let stCatch = catchClause |> Option.map (fun c -> walkStmts stBodyIn c.Body) |> Option.defaultValue stBodyIn
        let st =
            { stBody with
                NextTemp = max stBody.NextTemp stCatch.NextTemp
                NextSafepoint = max stBody.NextSafepoint stCatch.NextSafepoint
                Safepoints = stBody.Safepoints @ (stCatch.Safepoints |> List.skip stBodyIn.Safepoints.Length) }
        let st = if finallyBody.IsSome then popFinallyControl st else st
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

let collectFunctionResultOriginEvents (fn: J.FuncDef) : ResultOriginEvent list =
    (walkStmts empty fn.Body).ResultEvents

let collectFunctionSafepoints (program: J.Program) : Map<string, Safepoint list> =
    let rec walkExpr acc e =
        match e with
        | J.EFunction fn ->
            let acc =
                match fn.Name with
                | Some name -> Map.add name (analyzeFunction fn) acc
                | None -> acc
            walkStmtsForFunctions acc fn.Body
        | J.EObject props -> props |> List.fold (fun a (_, v) -> walkExpr a v) acc
        | J.EArray items | J.ESequence items -> items |> List.fold walkExpr acc
        | J.ERead(b, J.Computed k, _) | J.EDelete(b, J.Computed k) -> walkExpr (walkExpr acc b) k
        | J.ERead(b, _, _) | J.EDelete(b, _) -> walkExpr acc b
        | J.EWrite(b, J.Computed k, v, _) -> walkExpr (walkExpr (walkExpr acc b) k) v
        | J.EWrite(b, _, v, _) -> walkExpr (walkExpr acc b) v
        | J.ECall(t, thisArg, args, _, _) ->
            let acc = walkExpr acc t
            let acc = thisArg |> Option.map (walkExpr acc) |> Option.defaultValue acc
            args |> List.fold walkExpr acc
        | J.EBuiltinCall(_, args) ->
            args |> List.fold walkExpr acc
        | J.EAwait e | J.EUnary(_, e) | J.ETypeOf e -> walkExpr acc e
        | J.EYield e -> e |> Option.map (walkExpr acc) |> Option.defaultValue acc
        | J.EBinary(_, a, b) | J.EAssign(a, b) | J.EInstanceOf(a, b) | J.EIn(a, b) -> walkExpr (walkExpr acc a) b
        | J.EConditional(c, t, e) -> walkExpr (walkExpr (walkExpr acc c) t) e
        | J.ELiteral _ | J.EVar _ | J.EThis | J.EGlobalThis -> acc
    and walkStmtForFunctions acc s =
        match s with
        | J.SExpr e | J.SReturn(Some e) | J.SThrow e | J.SExportDefault e -> walkExpr acc e
        | J.SVarDecl decls -> decls |> List.fold (fun a d -> d.Value |> Option.map (walkExpr a) |> Option.defaultValue a) acc
        | J.SFunctionDecl(name, fn) -> Map.add name (analyzeFunction fn) acc |> fun a -> walkStmtsForFunctions a fn.Body
        | J.SBlock body | J.SLabel(_, body) | J.SWith(_, body) -> walkStmtsForFunctions acc body
        | J.SIf(c, t, e) ->
            let acc = walkExpr acc c |> fun a -> walkStmtsForFunctions a t
            e |> Option.map (walkStmtsForFunctions acc) |> Option.defaultValue acc
        | J.STry(body, catchClause, finallyBody) ->
            let acc = walkStmtsForFunctions acc body
            let acc = catchClause |> Option.map (fun c -> walkStmtsForFunctions acc c.Body) |> Option.defaultValue acc
            finallyBody |> Option.map (walkStmtsForFunctions acc) |> Option.defaultValue acc
        | J.SSwitch(e, cases) ->
            let acc = walkExpr acc e
            cases |> List.fold (fun a c ->
                let a = c.Test |> Option.map (walkExpr a) |> Option.defaultValue a
                walkStmtsForFunctions a c.Body) acc
        | J.SLoop(_, init, cond, step, body) ->
            let acc = init |> Option.map (walkStmtForFunctions acc) |> Option.defaultValue acc
            let acc = cond |> Option.map (walkExpr acc) |> Option.defaultValue acc
            let acc = walkStmtsForFunctions acc body
            step |> Option.map (walkExpr acc) |> Option.defaultValue acc
        | J.SReturn None | J.SBreak _ | J.SContinue _ | J.SExportNamed _ -> acc
    and walkStmtsForFunctions acc body = body |> List.fold walkStmtForFunctions acc
    walkStmtsForFunctions Map.empty program.Body

let rec formatOrigin = function
    | FrameThis -> "this"
    | FrameArg i -> sprintf "arg[%d]" i
    | FrameLocal n -> sprintf "local[%s]" n
    | FrameCapture i -> sprintf "capture[%d]" i
    | FrameEval i -> sprintf "eval[%d]" i
    | FrameControl i -> sprintf "control[%d]" i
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
    | FrameClosure(name, _) -> sprintf "closure(%s)" name
    | FrameBox(name, initial) -> sprintf "box(%s=%s)" name (formatOrigin initial)
    | FrameProperty(baseOrigin, name) -> sprintf "%s.%s" (formatOrigin baseOrigin) name
    | FrameUnknown s -> sprintf "unknown(%s)" s

let formatSafepoint sp =
    let stack = sp.EvalStack |> List.mapi (fun i o -> sprintf "eval[%d]=%s" i (formatOrigin o)) |> String.concat ","
    let control = sp.ControlStack |> List.mapi (fun i o -> sprintf "control[%d]=%s" i (formatOrigin o)) |> String.concat ","
    sprintf "point=%d pending=%s resume=%s stack=[%s] control=[%s] shape=%s" sp.Id (formatOrigin sp.Pending) (formatOrigin sp.ResumeValue) stack control sp.Shape
