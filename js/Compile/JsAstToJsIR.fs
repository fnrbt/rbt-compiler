module Js.Compile.JsAstToJsIR

module AST = Js.Lang.Ast
module JIR = Js.Compile.JsIR
module Parser = Js.Lang.Parser
open System.Collections.Generic

exception UnsupportedJsIrLowering of string

let private unsupported fmt =
    Printf.ksprintf (UnsupportedJsIrLowering >> raise) fmt

/// A materialization can happen after any number of unrelated program compiles.
/// All identities, including temporary binding names, belong to the original
/// program. Lazy bodies share their result between all consumers.
type private Identities() =
    let mutable functionId = JIR.ProgramFuncId
    let mutable siteId = 0
    let mutable synthetic = -1
    member _.Function() = System.Threading.Interlocked.Increment(&functionId)
    member _.Site() = System.Threading.Interlocked.Increment(&siteId)
    member _.Synthetic prefix =
        sprintf "$bc$%s%d" prefix (System.Threading.Interlocked.Increment(&synthetic))

let private hasUseStrict (body: AST.Stmt list) =
    body |> List.exists (function
        | AST.SUseStrict -> true
        | AST.SDeferredBody span -> span.IsStrict
        | _ -> false)

let private splitParameters (parameters: string list) =
    let rest =
        parameters
        |> List.tryPick (fun p -> if p.StartsWith("...") then Some(p.Substring(3)) else None)
    match rest with
    | None -> struct(parameters, None)
    | Some _ -> struct(List.filter (fun (p: string) -> not (p.StartsWith("..."))) parameters, rest)

let private stripRestPrefix (p: string) =
    if p.StartsWith("...") then p.Substring(3) else p

// `with` and direct eval need the complete set of inherited source bindings. Retain each
// contribution and materialize the chain on demand, caching each prefix.
type private BoundSource = {
    Parent: BoundSource option
    Parameters: string list
    Additional: string list
    FunctionBody: AST.Stmt list option
    KnownFunctionNames: Set<string> voption
    mutable Cached: Set<string> voption
    mutable EvalCached: Set<string> voption
    GlobalScript: bool
}

type private LowerScope = {
    Bound: BoundSource option
    Lexical: Map<string, string>
    ThisAlias: string option
    InArrow: bool
    IsStrict: bool
    Ids: Identities
    Synthetics: ResizeArray<string>
    /// The temporal dead zone, as far as it is static: the renamed `let` / `const`
    /// bindings of this function whose declaration has not been lowered yet. A use
    /// while lowering is textually before the declaration in the same activation of its
    /// scope, so it throws (Intrinsic.TdzError). One set per function: a nested
    /// function may run later and gets its own. Uses from closures and from later
    /// `switch` cases are checked at run time (Dynamic).
    Pending: System.Collections.Generic.HashSet<string>
    /// The dead zone a use cannot be decided for while lowering (markPending): a
    /// function created before the declaration completes can read the binding, and so
    /// can a later `switch` case. Such a binding is declared at the start of its block
    /// holding the hole marker (JIR.LHole), its declaration becomes an assignment, and a
    /// use from another function or another case of its switch compares with the hole
    /// first (tdzRead / tdzWrite). Renamed binding -> (FunctionId, CaseKey) of its
    /// declaration. Shared by the whole program.
    Dynamic: System.Collections.Concurrent.ConcurrentDictionary<string, struct(obj * obj)>
    /// The function being lowered: a fresh object per function body.
    FunctionId: obj
    /// The `switch` case being lowered (null outside one).
    CaseKey: obj
    /// The Dynamic bindings this block declares, put at its start by the first
    /// Statements that lowers it.
    Holes: string list ref
    /// Named function declarations scoped to the current block (strict-mode block
    /// functions, plus async/generator functions in any block) that lower to `let` bindings
    /// rather than function-hoisted `SFunctionDecl`.
    BlockFunctions: Set<string>
    /// Inside the body of a loop of the function being lowered: a `let` / `const` a
    /// block declares here is a new binding every iteration.
    InLoop: bool
    /// The per-iteration bindings (renamed) a closure may capture by value: a function
    /// created while one is in scope gets it as a parameter of an arrow wrapper called on
    /// the spot (byValueCaptures), so every iteration's closures keep their own value
    /// whatever the tier does with the loop's environment. Only bindings nothing
    /// assigns after their declaration (the step of a `for` aside, which runs on the next
    /// iteration's copy) are listed: for those a copy is the binding.
    PerIteration: Set<string>
}

let private sanitizeSyntheticPart (name: string) =
    name
    |> Seq.map (fun ch -> if System.Char.IsLetterOrDigit ch || ch = '_' then ch else '_')
    |> System.String.Concat

/// The prefix of a by-value capture wrapper's parameters (byValueWrap).
let private byValueParameterPrefix = "byValue_"
let private isByValueParameter (name: string) = name.StartsWith("$bc$" + byValueParameterPrefix)

let private freshLexicalName (ids: Identities) name =
    ids.Synthetic ("lex_" + sanitizeSyntheticPart name + "_")

let private bindName (scope: LowerScope) (name: string) =
    Map.tryFind name scope.Lexical |> Option.defaultValue name

let private boundChild parent parameters additional body known =
    Some {
        Parent = parent
        Parameters = parameters
        Additional = additional
        FunctionBody = body
        KnownFunctionNames = known
        Cached = ValueNone
        EvalCached = ValueNone
        GlobalScript = false
    }

let private withLexicalBindings (names: string list) (scope: LowerScope) =
    let mutable lexical = scope.Lexical
    let mutable additional = []
    for name in names do
        let renamed = freshLexicalName scope.Ids name
        lexical <- Map.add name renamed lexical
        additional <- name :: additional
    if List.isEmpty additional then scope
    else
        { scope with
            Bound = boundChild scope.Bound [] additional None ValueNone
            Lexical = lexical }

[<Struct>]
type private MentionWork = {
    IsInFn: bool
    IsStmt: bool
    Stmt: AST.Stmt
    Expr: AST.Expr
}

/// Collect names a statement mentions into `target` (optionally filtered by `filter`),
/// reusing caller-supplied `pending` stack to avoid per-statement allocations.
let private collectMentionedInto
    (insideFunctions: bool)
    (filter: System.Collections.Generic.HashSet<string> option)
    (target: System.Collections.Generic.HashSet<string>)
    (pending: Stack<MentionWork>)
    (root: AST.Stmt) =
    pending.Clear()
    let pushS f s = pending.Push({ IsInFn = f; IsStmt = true; Stmt = s; Expr = AST.EUndefined })
    let pushE f e = pending.Push({ IsInFn = f; IsStmt = false; Stmt = AST.SEmpty; Expr = e })
    let fnBody (b: AST.Stmt list) = for s in b do pushS true s
    let addName n =
        match filter with
        | Some f -> if f.Contains n then target.Add n |> ignore
        | None -> target.Add n |> ignore
    pushS (not insideFunctions) root
    while pending.Count > 0 do
        let w = pending.Pop()
        let inFn = w.IsInFn
        if not w.IsStmt then
            match w.Expr with
            | AST.EVar n -> if inFn then addName n
            | AST.EBinary(_, a, b) | AST.EIndex(a, b) | AST.EAssign(a, b) | AST.ECompoundAssign(_, a, b) ->
                pushE inFn a; pushE inFn b
            | AST.EUnary(_, a) | AST.EProperty(a, _) | AST.EAwait a | AST.EYield a | AST.EYieldStar a
            | AST.ESpread a | AST.ETemps(_, a) -> pushE inFn a
            | AST.ECall(fn, args) | AST.ENew(fn, args) -> pushE inFn fn; for a in args do pushE inFn a
            | AST.EObject props ->
                for key, value in props do
                    match key with AST.PropExpr k -> pushE inFn k | _ -> ()
                    pushE inFn value
            | AST.EArray xs | AST.EComma xs | AST.EBuiltinCall(_, xs) | AST.ETemplateLiteral(_, xs) ->
                for x in xs do pushE inFn x
            | AST.ETernary(a, b, c) -> pushE inFn a; pushE inFn b; pushE inFn c
            | AST.EFunction(_, _, b) | AST.EAsyncFunction(_, _, b) | AST.EGeneratorFunction(_, _, b) | AST.EAsyncGeneratorFunction(_, _, b)
            | AST.EArrowFunction(_, b) | AST.EAsyncArrowFunction(_, b) -> fnBody b
            | AST.ENumber _ | AST.EString _ | AST.EBool _ | AST.ENull | AST.EUndefined | AST.EThis
            | AST.ERegex _ | AST.EPrivateSymbol _ | AST.EIntrinsic _ -> ()
        else
            let ve x = pushE inFn x
            let vs x = pushS inFn x
            match w.Stmt with
            | AST.SDeferredBody span -> for n in span.References do addName n
            | AST.SVar(_, v) | AST.SLet(_, v) | AST.SReturn v -> Option.iter ve v
            | AST.SConst(_, v) | AST.SSyntheticDecl(_, v) | AST.SExpr v | AST.SThrow v | AST.SExportDefault v -> ve v
            | AST.SBlock b | AST.SSeq b | AST.SIteratorGuard(b, _) -> List.iter vs b
            | AST.SWith(x, b) -> ve x; List.iter vs b
            | AST.SIf(c, t, f) -> ve c; vs t; Option.iter vs f
            | AST.SWhile(c, b) | AST.SDoWhile(b, c) -> ve c; vs b
            | AST.SFor(i, c, st, b) -> Option.iter vs i; Option.iter ve c; Option.iter ve st; vs b
            | AST.SForIn(d, x, b) | AST.SForOf(d, x, b) ->
                match d with
                | AST.ForExisting n when inFn -> addName n
                | _ -> ()
                ve x; vs b
            | AST.SFunction(_, _, b) | AST.SAsyncFunction(_, _, b) | AST.SGeneratorFunction(_, _, b)
            | AST.SAsyncGeneratorFunction(_, _, b) -> fnBody b
            | AST.SLabel(_, b) -> vs b
            | AST.SExport(AST.ExportDecl b) -> vs b
            | AST.STry(b, _, h, f) -> List.iter vs b; List.iter vs h; Option.iter (List.iter vs) f
            | AST.SSwitch(x, cases) ->
                ve x
                for c in cases do
                    Option.iter ve c.Test
                    List.iter vs c.Body
            | AST.SUseStrict | AST.SBreak _ | AST.SContinue _ | AST.SEmpty | AST.SImport _ | AST.SExport _ -> ()

/// The names a statement mentions: every variable read or written, with the outward
/// references of a deferred body (over-approximated: shadowing is ignored). With
/// `insideFunctions` only those inside a function the statement creates.
let private mentionedNames (insideFunctions: bool) (root: AST.Stmt) =
    let names = System.Collections.Generic.HashSet<string>()
    collectMentionedInto insideFunctions None names (Stack()) root
    names

/// The names a statement assigns after their declaration (`=`, compound assignment,
/// `++` / `--`, a `for (x in / of ...)` head), including inside the functions it creates;
/// None when it has an assignment pattern (any name may be assigned). Over-approximated:
/// shadowing is ignored.
let private assignedNames (root: AST.Stmt) : System.Collections.Generic.HashSet<string> option =
    let names = System.Collections.Generic.HashSet<string>()
    let mutable pattern = false
    let pending = Stack<Choice<AST.Stmt, AST.Expr>>()
    let pushS s = pending.Push(Choice1Of2 s)
    let pushE e = pending.Push(Choice2Of2 e)
    pushS root
    while not pattern && pending.Count > 0 do
        match pending.Pop() with
        | Choice2Of2 expr ->
            match expr with
            | AST.EAssign(AST.EVar n, b) | AST.ECompoundAssign(_, AST.EVar n, b) -> names.Add n |> ignore; pushE b
            | AST.EAssign((AST.EArray _ | AST.EObject _) as lhs, rhs) ->
                let targetPending = Stack<AST.Expr>()
                targetPending.Push lhs
                while targetPending.Count > 0 do
                    match targetPending.Pop() with
                    | AST.EVar n -> names.Add n |> ignore
                    | AST.ESpread inner -> targetPending.Push inner
                    | AST.EAssign(target, defVal) -> targetPending.Push target; pushE defVal
                    | AST.EArray xs -> for x in xs do targetPending.Push x
                    | AST.EObject props ->
                        for key, value in props do
                            match key with AST.PropExpr k -> pushE k | _ -> ()
                            targetPending.Push value
                    | AST.EProperty(obj, _) -> pushE obj
                    | AST.EIndex(obj, idx) -> pushE obj; pushE idx
                    | other -> pushE other
                pushE rhs
            | AST.EUnary((AST.PreInc | AST.PreDec | AST.PostInc | AST.PostDec), AST.EVar n) -> names.Add n |> ignore
            | AST.EBinary(_, a, b) | AST.EIndex(a, b) | AST.EAssign(a, b) | AST.ECompoundAssign(_, a, b) -> pushE a; pushE b
            | AST.EUnary(_, a) | AST.EProperty(a, _) | AST.EAwait a | AST.EYield a | AST.EYieldStar a
            | AST.ESpread a | AST.ETemps(_, a) -> pushE a
            | AST.ECall(fn, args) | AST.ENew(fn, args) -> pushE fn; for a in args do pushE a
            | AST.EObject props ->
                for key, value in props do
                    match key with AST.PropExpr k -> pushE k | _ -> ()
                    pushE value
            | AST.EArray xs | AST.EComma xs | AST.EBuiltinCall(_, xs) | AST.ETemplateLiteral(_, xs) -> for x in xs do pushE x
            | AST.ETernary(a, b, c) -> pushE a; pushE b; pushE c
            | AST.EFunction(_, _, b) | AST.EAsyncFunction(_, _, b) | AST.EGeneratorFunction(_, _, b) | AST.EAsyncGeneratorFunction(_, _, b)
            | AST.EArrowFunction(_, b) | AST.EAsyncArrowFunction(_, b) -> for x in b do pushS x
            | AST.ENumber _ | AST.EString _ | AST.EBool _ | AST.ENull | AST.EUndefined | AST.EThis | AST.EVar _
            | AST.ERegex _ | AST.EPrivateSymbol _ | AST.EIntrinsic _ -> ()
        | Choice1Of2 stmt ->
            match stmt with
            // A deferred body records all free variable assignments (and destructuring/eval flags).
            | AST.SDeferredBody span ->
                if span.HasPatternAssign || span.HasDirectEval then pattern <- true
                else for n in span.Assigned do names.Add n |> ignore
            | AST.SVar(_, v) | AST.SLet(_, v) | AST.SReturn v -> Option.iter pushE v
            | AST.SConst(_, v) | AST.SSyntheticDecl(_, v) | AST.SExpr v | AST.SThrow v | AST.SExportDefault v -> pushE v
            | AST.SBlock b | AST.SSeq b | AST.SIteratorGuard(b, _) -> List.iter pushS b
            | AST.SWith _ -> pattern <- true
            | AST.SIf(c, t, f) -> pushE c; pushS t; Option.iter pushS f
            | AST.SWhile(c, b) | AST.SDoWhile(b, c) -> pushE c; pushS b
            | AST.SFor(i, c, st, b) -> Option.iter pushS i; Option.iter pushE c; Option.iter pushE st; pushS b
            | AST.SForIn(d, x, b) | AST.SForOf(d, x, b) ->
                match d with
                | AST.ForExisting n | AST.ForVar n -> names.Add n |> ignore
                | _ -> ()
                pushE x; pushS b
            | AST.SFunction(_, _, b) | AST.SAsyncFunction(_, _, b) | AST.SGeneratorFunction(_, _, b)
            | AST.SAsyncGeneratorFunction(_, _, b) -> List.iter pushS b
            | AST.SLabel(_, b) -> pushS b
            | AST.SExport(AST.ExportDecl b) -> pushS b
            | AST.STry(b, _, h, f) -> List.iter pushS b; List.iter pushS h; Option.iter (List.iter pushS) f
            | AST.SSwitch(x, cases) ->
                pushE x
                for c in cases do
                    Option.iter pushE c.Test
                    List.iter pushS c.Body
            | AST.SUseStrict | AST.SBreak _ | AST.SContinue _ | AST.SEmpty | AST.SImport _ | AST.SExport _ -> ()
    if pattern then None else Some names

/// Add the per-iteration bindings (`constNames` always, `letNames` when `body` assigns none of them)
/// to the scope's PerIteration.
let private withPerIteration (constNames: string list) (letNames: string list) (body: AST.Stmt) (scope: LowerScope) =
    if List.isEmpty constNames && List.isEmpty letNames then scope
    else
        let safeConsts = constNames |> List.choose (fun n -> Map.tryFind n scope.Lexical)
        let safeLets =
            if List.isEmpty letNames then []
            else
                match assignedNames body with
                | None -> []
                | Some assigned ->
                    letNames
                    |> List.filter (fun n -> not (assigned.Contains n))
                    |> List.choose (fun n -> Map.tryFind n scope.Lexical)
        let safe = safeConsts @ safeLets
        if List.isEmpty safe then scope
        else { scope with PerIteration = Set.union scope.PerIteration (Set.ofList safe) }

/// Mark the `let` / `const` declarations of a block, or of the cases of a `switch`
/// (one scope, `blocks` one statement list per case, `caseKeys` theirs), as in their
/// dead zone (see Pending), and decide which need a check at run time (see Dynamic):
/// one that a function created before its declaration completes mentions (a function
/// declaration of the block is created on entry), or that another case mentions.
/// Returns the renamed Dynamic bindings, to be declared holding the hole at the start.
let private markPendingCases (blocks: AST.Stmt list list) (caseKeys: obj list) (scope: LowerScope) =
    let declared = ResizeArray<struct(string * string * int)>()
    let rec visit index stmts =
        for stmt in stmts do
            match stmt with
            | AST.SLet(n,_) | AST.SConst(n,_) ->
                match Map.tryFind n scope.Lexical with
                | Some renamed ->
                    scope.Pending.Add renamed |> ignore
                    declared.Add(struct(n, renamed, index))
                | None -> ()
            | AST.SSeq xs -> visit index xs
            | _ -> ()
    blocks |> List.iteri visit
    if declared.Count = 0 then []
    else
        let dynamic = System.Collections.Generic.HashSet<string>()
        let undeclared = System.Collections.Generic.HashSet<string>()
        for item in declared do
            let struct(n, _, _) = item
            undeclared.Add n |> ignore
        let all = System.Collections.Generic.HashSet<string>(undeclared)
        let allFilter = Some all
        let undeclFilter = Some undeclared
        let scratchStack = Stack<MentionWork>()
        let rec scan stmts =
            for stmt in stmts do
                if dynamic.Count < all.Count then
                    match stmt with
                    | AST.SSeq xs -> scan xs
                    | AST.SFunction _ | AST.SAsyncFunction _ | AST.SGeneratorFunction _ | AST.SAsyncGeneratorFunction _ ->
                        collectMentionedInto true allFilter dynamic scratchStack stmt
                    | _ ->
                        if undeclared.Count > 0 then
                            collectMentionedInto true undeclFilter dynamic scratchStack stmt
                        match stmt with
                        | AST.SLet(n,_) | AST.SConst(n,_) -> undeclared.Remove n |> ignore
                        | _ -> ()
        for b in blocks do scan b
        if dynamic.Count < all.Count && List.length blocks > 1 then
            let mentions =
                blocks
                |> List.map (fun b ->
                    let s = System.Collections.Generic.HashSet<string>()
                    collectMentionedInto false allFilter s scratchStack (AST.SSeq b)
                    s)
                |> Array.ofList
            for item in declared do
                let struct(n, _, index) = item
                if mentions |> Array.indexed |> Array.exists (fun (j, m) -> j <> index && m.Contains n) then
                    dynamic.Add n |> ignore
        let keys = Array.ofList caseKeys
        [ for item in declared do
            let struct(n, renamed, index) = item
            if dynamic.Contains n then
                scope.Dynamic.[renamed] <- struct(scope.FunctionId, (if keys.Length = 0 then null else keys.[index]))
                yield renamed ]

let private markPending (body: AST.Stmt list) (scope: LowerScope) =
    let holes = markPendingCases [ body ] [] scope
    { scope with Holes = ref holes }

/// The declaration of a Dynamic binding at the start of its block: the hole marker.
let private holeDecl name =
    JIR.SVarDecl [{ Name = name; Kind = JIR.BindingKind.Let; Value = Some(JIR.ELiteral JIR.LHole) }]

let private freshSyntheticVar (scope: LowerScope) prefix =
    let name = scope.Ids.Synthetic prefix
    scope.Synthetics.Add name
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

// A this-reference matters below a lexical arrow or an expression for
// which this lowering establishes an implicit receiver capture. Ordinary
// functions stop either search. List cursors keep the query short-circuiting.
[<Struct>]
type private CaptureFrame =
    | Expr of exprArrow: bool * exprValue: AST.Expr
    | Stmt of stmtArrow: bool * stmtValue: AST.Stmt
    | Exprs of exprsArrow: bool * exprsValues: AST.Expr list
    | Stmts of stmtsArrow: bool * stmtsValues: AST.Stmt list
    | Props of propsArrow: bool * propsValues: (AST.PropKey * AST.Expr) list
    | Cases of casesArrow: bool * casesValues: AST.SwitchCase list

let private bodyNeedsArrowThisCapture body =
    let work = Stack<CaptureFrame>()
    let push f = work.Push f
    let irrelevant = function
        | AST.ENumber _ | AST.EString _ | AST.EBool _ | AST.ENull | AST.EUndefined | AST.EVar _
        | AST.ERegex _ | AST.EPrivateSymbol _ | AST.EIntrinsic _
        | AST.EFunction _ | AST.EAsyncFunction _ | AST.EGeneratorFunction _ | AST.EAsyncGeneratorFunction _ -> true
        | _ -> false
    let expr d x =
        let mutable current = x
        let mutable scanning = true
        while scanning do
            match current with
            | AST.EBinary(_,a,b) | AST.EAssign(a,b) | AST.EIndex(a,b) | AST.ECompoundAssign(_,a,b) ->
                if not (irrelevant b) then push (Expr(d,b))
                current <- a
            | AST.EUnary(_,a) | AST.EProperty(a,_) | AST.ESpread a | AST.EAwait a | AST.EYield a | AST.EYieldStar a
            | AST.ETemps(_,a) -> current <- a
            | _ ->
                if not (irrelevant current) then push (Expr(d,current))
                scanning <- false
    let stmt d x = push (Stmt(d,x))
    let exprs d xs = if not (List.isEmpty xs) then push (Exprs(d,xs))
    let stmts d xs = if not (List.isEmpty xs) then push (Stmts(d,xs))
    let spread xs = List.exists (function AST.ESpread _ -> true | _ -> false) xs
    let mutable found = false
    stmts false body
    while not found && work.Count > 0 do
        match work.Pop() with
        | Stmts(d,h::t) -> stmts d t; stmt d h
        | Exprs(d,h::t) -> exprs d t; expr d h
        | Props(d,(k,v)::t) ->
            if not t.IsEmpty then push (Props(d,t))
            expr d v
            match k with AST.PropExpr e | AST.PropComputedAccessor(_,e) -> expr d e | _ -> ()
        | Cases(d,c::t) ->
            if not t.IsEmpty then push (Cases(d,t))
            stmts d c.Body
            Option.iter (expr d) c.Test
        | Expr(d,x) ->
            match x with
            | AST.EThis -> found <- d
            | AST.EArrowFunction(_,b) | AST.EAsyncArrowFunction(_,b) -> stmts true b
            | AST.EBinary _ | AST.EAssign _ | AST.EIndex _ | AST.ECompoundAssign _
            | AST.EUnary _ | AST.EProperty _ | AST.ESpread _ | AST.EAwait _ | AST.EYield _ | AST.EYieldStar _
            | AST.ETemps _ -> expr d x
            | AST.ECall(fn,args) ->
                let capture = d || spread args
                exprs capture args; expr capture fn
            | AST.ENew(fn,args) -> exprs (d || spread args) args; expr d fn
            | AST.EObject props ->
                let capture =
                    // A member lowerObject turns into an intrinsic call (isLiteralMember).
                    d || (props |> List.exists (function
                        | (AST.PropSpread | AST.PropGetter _ | AST.PropSetter _ | AST.PropProto | AST.PropExpr _ | AST.PropComputedAccessor _),_ -> true
                        | _ -> false))
                push (Props(capture,props))
            | AST.EArray xs -> exprs (d || spread xs) xs
            | AST.EComma xs | AST.EBuiltinCall(_,xs) | AST.ETemplateLiteral(_,xs) -> exprs d xs
            | AST.ETernary(c,t,f) -> expr d f; expr d t; expr d c
            | _ -> ()
        | Stmt(d,x) ->
            match x with
            | AST.SDeferredBody span -> found <- span.UsesThis
            | AST.SVar(_,v) | AST.SLet(_,v) | AST.SReturn v -> Option.iter (expr d) v
            | AST.SConst(_,v) | AST.SSyntheticDecl(_,v) | AST.SExpr v | AST.SThrow v | AST.SExportDefault v -> expr d v
            | AST.SBlock b | AST.SSeq b | AST.SIteratorGuard(b,_) -> stmts d b
            | AST.SWith(v,b) -> stmts d b; expr d v
            | AST.SIf(c,t,f) -> Option.iter (stmt d) f; stmt d t; expr d c
            | AST.SWhile(c,b) | AST.SForIn(_,c,b) | AST.SForOf(_,c,b) -> stmt d b; expr d c
            | AST.SDoWhile(b,c) -> expr d c; stmt d b
            | AST.SFor(i,c,p,b) -> stmt d b; Option.iter (expr d) p; Option.iter (expr d) c; Option.iter (stmt d) i
            | AST.STry(b,_,h,f) -> Option.iter (stmts d) f; stmts d h; stmts d b
            | AST.SSwitch(e,cs) -> push (Cases(d,cs)); expr d e
            | AST.SExport(AST.ExportDecl b) | AST.SLabel(_,b) -> stmt d b
            | _ -> ()
        | _ -> ()
    found

// SSeq is transparent at a statement-list boundary (unlike SBlock).
// The cursor is shared by scope scans and lowering, without an iterator for
// every lowered statement list. Only declaration scans look through iterator guards.
let private transparentChildren declarations = function
    | AST.SSeq body -> ValueSome body
    | AST.SIteratorGuard(body,_) when declarations -> ValueSome body
    | _ -> ValueNone

type private StmtCursor(stmts: AST.Stmt list, declarations: bool) =
    let mutable current = stmts
    let mutable pending: Stack<AST.Stmt list> = null
    member _.Next() =
        let mutable result = ValueNone
        let mutable scanning = true
        while scanning do
            match current with
            | [] ->
                if isNull pending || pending.Count = 0 then scanning <- false
                else current <- pending.Pop()
            | h :: rest ->
                match transparentChildren declarations h with
                | ValueSome b ->
                    if not (List.isEmpty rest) then
                        if isNull pending then pending <- Stack<AST.Stmt list>()
                        pending.Push rest
                    current <- b
                | ValueNone ->
                    current <- rest
                    result <- ValueSome h
                    scanning <- false
        result

/// The statements a statement list declares in its own scope: SSeq and SIteratorGuard
/// are transparent.
let private declarationLeaves stmts = seq {
    let cursor = StmtCursor(stmts, declarations=true)
    let mutable next = cursor.Next()
    while next.IsSome do
        yield next.Value
        next <- cursor.Next()
}

let private isBlockScopedFunctionStmt (isStrict: bool) (stmt: AST.Stmt) =
    match stmt with
    | AST.SAsyncFunction _
    | AST.SGeneratorFunction _
    | AST.SAsyncGeneratorFunction _ -> true
    | AST.SFunction _ -> isStrict
    | _ -> false

let private blockLexicalFunctionNames (isStrict: bool) (stmts: AST.Stmt list) =
    let names = ResizeArray<string>()
    for stmt in declarationLeaves stmts do
        match stmt with
        | AST.SFunction(n,_,_)
        | AST.SAsyncFunction(n,_,_)
        | AST.SGeneratorFunction(n,_,_)
        | AST.SAsyncGeneratorFunction(n,_,_) when isBlockScopedFunctionStmt isStrict stmt ->
            names.Add n
        | _ -> ()
    names |> Seq.distinct |> Seq.toList

let private withBlockLexicalFunctions (isStrict: bool) (stmts: AST.Stmt list) (scope: LowerScope) =
    let fnNames = blockLexicalFunctionNames isStrict stmts
    if List.isEmpty fnNames then scope
    else
        let scope' = withLexicalBindings fnNames scope
        let blockFns =
            fnNames
            |> List.fold (fun acc n ->
                match Map.tryFind n scope'.Lexical with
                | Some renamed -> Set.add renamed acc
                | None -> acc) scope'.BlockFunctions
        { scope' with BlockFunctions = blockFns }

let private extractBlockFunctions (isStrict: bool) (stmts: AST.Stmt list) : AST.Stmt list * AST.Stmt list =
    let fns = ResizeArray<AST.Stmt>()
    let rec strip s =
        match s with
        | _ when isBlockScopedFunctionStmt isStrict s ->
            fns.Add s
            None
        | AST.SSeq xs ->
            let ys = xs |> List.choose strip
            if List.isEmpty ys then None else Some (AST.SSeq ys)
        | _ -> Some s
    let rest = stmts |> List.choose strip
    List.ofSeq fns, rest

let private hoistBlockFunctions (isStrict: bool) (stmts: AST.Stmt list) : AST.Stmt list =
    let fns, rest = extractBlockFunctions isStrict stmts
    if List.isEmpty fns then stmts else fns @ rest

let private lexicalNamesInStmtList stmts =
    let names = ResizeArray<string>()
    for stmt in declarationLeaves stmts do
        match stmt with
        | AST.SLet(n,_) | AST.SConst(n,_) | AST.SSyntheticDecl(n,_) -> names.Add n
        | AST.SDeferredBody span -> names.AddRange span.LexicalNames
        | _ -> ()
    names |> Seq.distinct |> Seq.toList

/// The parser stores try/catch/finally bodies and switch arms as statement
/// lists, not SBlocks. Their lexical bindings are just as fresh on loop re-entry.
let private withBlockIterations declarations catchBinding region (scope: LowerScope) =
    if not scope.InLoop then scope
    else
        let mutable candidates = Option.toList catchBinding
        for declaration in declarationLeaves declarations do
            match declaration with
            | AST.SLet(n,_) | AST.SConst(n,_) -> candidates <- n :: candidates
            | _ -> ()
        // Wrapper parameters are mutable. A write (including a failed write
        // to const) must still target the original binding. byValueCaptures
        // separately excludes pending and runtime-TDZ bindings.
        withPerIteration [] candidates region scope

let private blockScope body catchBinding scope =
    withLexicalBindings (lexicalNamesInStmtList body) scope
    |> markPending body
    |> withBlockLexicalFunctions scope.IsStrict body
    |> withBlockIterations body catchBinding (AST.SBlock body)

let private scriptLexicalDecls stmts =
    declarationLeaves stmts
    |> Seq.choose (function
        | AST.SLet(n,_) -> Some(n,JIR.BindingKind.Let)
        | AST.SConst(n,_) -> Some(n,JIR.BindingKind.Const)
        | _ -> None)
    |> Seq.toList

let private syntheticNamesInStmtList stmts =
    [ for stmt in declarationLeaves stmts do
          match stmt with
          | AST.SSyntheticDecl(n,_) -> yield n
          | _ -> () ]
    |> List.distinct

let private collectFunctionScopedNamesInBody (isStrict: bool) (stmts: AST.Stmt list) : Set<string> =
    let names = ResizeArray<string>()
    let add name = names.Add(name)
    let pending = Stack<struct(AST.Stmt * bool)>()
    let walkStmt inNested s = pending.Push(struct(s, inNested))
    List.iter (walkStmt false) stmts
    while pending.Count <> 0 do
        let struct(stmt, inNested) = pending.Pop()
        match stmt with
        | AST.SDeferredBody span -> names.AddRange span.VarNames
        | AST.SVar(name, _) -> add name
        | AST.SFunction(name, _, _) ->
            if not inNested || not isStrict then add name
        | AST.SAsyncFunction(name, _, _)
        | AST.SGeneratorFunction(name, _, _)
        | AST.SAsyncGeneratorFunction(name, _, _) ->
            if not inNested then add name
        | AST.SSeq xs
        | AST.SIteratorGuard(xs, _) -> xs |> List.iter (walkStmt inNested)
        | AST.SBlock xs -> xs |> List.iter (walkStmt true)
        | AST.SIf(_, t, e) -> walkStmt true t; e |> Option.iter (walkStmt true)
        | AST.SWhile(_, body)
        | AST.SDoWhile(body, _) -> walkStmt true body
        | AST.SFor(init, _, _, body) -> init |> Option.iter (walkStmt inNested); walkStmt true body
        | AST.SForIn(v, _, body)
        | AST.SForOf(v, _, body) ->
            match v with
            | AST.ForVar n -> add n
            | AST.ForLet _
            | AST.ForConst _
            | AST.ForExisting _ -> ()
            walkStmt true body
        | AST.STry(tb, _, cb, fb) ->
            tb |> List.iter (walkStmt true)
            cb |> List.iter (walkStmt true)
            fb |> Option.iter (List.iter (walkStmt true))
        | AST.SSwitch(_, cases) -> cases |> List.iter (fun c -> c.Body |> List.iter (walkStmt true))
        | AST.SLabel(_, inner) -> walkStmt inNested inner
        | AST.SExport(AST.ExportDecl decl) -> walkStmt inNested decl
        | _ -> ()
    Set.ofSeq names

let private realizeBoundLock = obj()

let private realizeBoundNames forEval source =
    lock realizeBoundLock (fun () ->
        let pending = Stack<BoundSource>()
        let mutable current = source
        let mutable bound = Set.empty
        let mutable searching = true
        while searching do
            match current with
            | None -> searching <- false
            | Some node ->
                match (if forEval then node.EvalCached else node.Cached) with
                | ValueSome names -> bound <- names; searching <- false
                | ValueNone -> pending.Push node; current <- node.Parent
        while pending.Count <> 0 do
            let node = pending.Pop()
            for parameter in node.Parameters do bound <- Set.add (stripRestPrefix parameter) bound
            for name in node.Additional do bound <- Set.add name bound
            match node.FunctionBody with
            | Some body ->
                let functionNames =
                    match node.KnownFunctionNames with
                    | ValueSome names -> names
                    | ValueNone -> collectFunctionScopedNamesInBody (hasUseStrict body) body
                bound <- Set.union bound functionNames
            | None -> ()
            if forEval then node.EvalCached <- ValueSome bound else node.Cached <- ValueSome bound
        bound)

let private hasSpreadArgs (args: AST.Expr list) =
    args |> List.exists (function | AST.ESpread _ -> true | _ -> false)

/// An anonymous function definition: under a computed key it takes its `name` from the
/// key at runtime (SetFunctionName; LangIntrinsicsRuntime.defineData).
let private isAnonymousFunctionDefinition = function
    | AST.EFunction(None,_,_) | AST.EAsyncFunction(None,_,_) | AST.EGeneratorFunction(None,_,_) | AST.EAsyncGeneratorFunction(None,_,_)
    | AST.EArrowFunction _ | AST.EAsyncArrowFunction _ -> true
    | _ -> false

/// A member JIR.EObject holds: EObject's members are data properties defined under a
/// literal name (never set: no setter or read-only property up the prototype chain is
/// consulted). A computed key, a spread, an accessor and `__proto__: v` (the parser's
/// PropProto) go through lowerObject.
let private isLiteralMember (key: AST.PropKey) =
    match key with
    | AST.PropName _ -> true
    | _ -> false

/// A call of an engine intrinsic: the function in its runtime-context slot, called
/// with `this` = undefined. Not a name lookup.
/// The function value of an intrinsic: its runtime-context slot, or for one that is an
/// entry of the realm-intrinsics array (JIR.realmIntrinsicIndex), that entry.
let private intrinsicFunction (intrinsic: AST.Intrinsic) : JIR.Expr =
    match JIR.realmIntrinsicIndex intrinsic with
    | ValueSome index ->
        JIR.ERead(JIR.EIntrinsic AST.DirectEval,JIR.Computed(JIR.ELiteral(JIR.LNumber(float index))),false)
    | ValueNone -> JIR.EIntrinsic intrinsic

let private intrinsicCall (intrinsic: AST.Intrinsic) (args: JIR.Expr list) : JIR.Expr =
    JIR.ECall(intrinsicFunction intrinsic, Some(JIR.ELiteral JIR.LUndefined), args, JIR.CallKind.Plain, false)

/// Private names: the member lives in the object's hidden storage, reached only through
/// the private-name intrinsics (never a property key: JIR.Private does not reach a tier).
/// The runtime id of a private name is the value of the binding its class body declares
/// (AST.privateNameBinding, allocated per class evaluation); `id` is only the parser's number.
/// A use of a binding in its temporal dead zone (LowerScope.Pending).
let private tdzError (name: string) =
    intrinsicCall AST.TdzError [JIR.ELiteral(JIR.LString name)]

/// A use of a Dynamic binding (LowerScope.Dynamic) whose initialization is not
/// proven: from another function than the declaring one, or another `switch` case.
let private needsTdzCheck (sc: LowerScope) (bound: string) =
    sc.Dynamic.Count > 0 &&
    match sc.Dynamic.TryGetValue bound with
    | true, struct(fn, case) ->
        not (obj.ReferenceEquals(fn, sc.FunctionId))
        || (not (isNull case) && not (obj.ReferenceEquals(case, sc.CaseKey)))
    | _ -> false

let private isHole (bound: string) =
    JIR.EBinary(AST.StrictEq, JIR.EVar bound, JIR.ELiteral JIR.LHole)

let private tdzRead (sc: LowerScope) (name: string) (bound: string) =
    if needsTdzCheck sc bound then JIR.EConditional(isHole bound, tdzError name, JIR.EVar bound)
    else JIR.EVar bound

/// An assignment: the value is computed first, then the binding is checked.
let private tdzWrite (sc: LowerScope) (name: string) (bound: string) (value: JIR.Expr) =
    if needsTdzCheck sc bound then
        let tmp = JIR.EVar(freshSyntheticVar sc "tdzValue")
        JIR.EAssign(JIR.EVar bound,
            JIR.ESequence [ JIR.EAssign(tmp, value)
                            JIR.EConditional(isHole bound, tdzError name, JIR.ELiteral JIR.LUndefined)
                            tmp ])
    else JIR.EAssign(JIR.EVar bound, value)

let private privateId (scope: LowerScope) (id: int) = JIR.EVar(bindName scope (AST.privateNameBinding id))
/// A read / write of a private member is one builtin call (Builtins js_private_get /
/// js_private_set): a field is read or written in the object's hidden storage there, and
/// everything else goes on to the realm's PrivateGet / PrivateSet intrinsic.
let private privateRead scope (obj: JIR.Expr) (id: int) = JIR.EBuiltinCall("js_private_get", [obj; privateId scope id])
let private privateWrite scope (obj: JIR.Expr) (id: int) (value: JIR.Expr) = JIR.EBuiltinCall("js_private_set", [obj; privateId scope id; value])
/// A read / write of `key`: a property access, or a private member's intrinsic call.
let private readKey scope (obj: JIR.Expr) (key: JIR.PropertyKey) =
    match key with
    | JIR.Private id -> privateRead scope obj id
    | _ -> JIR.ERead(obj,key,false)
let private writeKey scope (obj: JIR.Expr) (key: JIR.PropertyKey) (value: JIR.Expr) =
    match key with
    | JIR.Private id -> privateWrite scope obj id value
    | _ -> JIR.EWrite(obj,key,value,scope.IsStrict)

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

// Lower leaves without a visit/finish round trip. In particular, a binary
// parent with a leaf on the right never needs to save its completed left.
let private leaf sc = function
    | AST.ENumber n -> ValueSome(JIR.ELiteral(JIR.LNumber n))
    | AST.EString s -> ValueSome(JIR.ELiteral(JIR.LString s))
    | AST.EBool b -> ValueSome(JIR.ELiteral(JIR.LBool b))
    | AST.ENull -> ValueSome(JIR.ELiteral JIR.LNull)
    | AST.EUndefined -> ValueSome(JIR.ELiteral JIR.LUndefined)
    | AST.EThis ->
        ValueSome(match sc.InArrow,sc.ThisAlias with true,Some n -> JIR.EVar n | _ -> JIR.EThis)
    | AST.EVar n ->
        let name = bindName sc n
        if sc.Pending.Contains name then ValueSome(tdzError n)
        else ValueSome(tdzRead sc n name)
    | AST.EIntrinsic i -> ValueSome(JIR.EIntrinsic i)
    | AST.EPrivateSymbol i -> ValueSome(privateId sc i)
    | AST.ERegex(p,f) ->
        ValueSome(JIR.EBuiltinCall("regex_compile",[JIR.ELiteral(JIR.LString p);JIR.ELiteral(JIR.LString f)]))
    | _ -> ValueNone

let private isLeaf = function
    | AST.ENumber _ | AST.EString _ | AST.EBool _ | AST.ENull | AST.EUndefined
    | AST.EThis | AST.EVar _ | AST.EIntrinsic _ | AST.EPrivateSymbol _ | AST.ERegex _ -> true
    | _ -> false

let private leafList scope xs =
    List.map (fun x ->
        match leaf scope x with
        | ValueSome value -> value
        | ValueNone -> invalidOp "expected leaf expression") xs

// A suspended lowering operation owns its shallow iterator; recursion between
// operations is exclusively through requests handled by lowerProgramBody.
// The common arithmetic/member spines use compact frames, not iterators.
type private LowerRequest =
    | Value of LowerScope * AST.Expr
    | CollectValues of LowerScope * AST.Expr list
    | ContinueValues of LowerScope * AST.Expr list * ResizeArray<JIR.Expr>
    | Named of LowerScope * string * AST.Expr
    | Statement of LowerScope * AST.Stmt
    | Statements of LowerScope * AST.Stmt list
    | FinishSingleton
    | ContinueStatements of LowerScope * StmtCursor * ResizeArray<JIR.Stmt>
    | Function of LowerScope * JIR.FuncKind * bool * string option * string option * string list * AST.Stmt list
    | FinishValues of LowerScope * int
    | FinishName of string
    | FinishVarAssignment of LowerScope * string * string
    | FinishTdzAssignment of string
    | FinishDeclaration of string * JIR.BindingKind * string voption * System.Collections.Generic.HashSet<string> * dynamic: bool
    | FinishSequence
    | FinishArray
    | FinishBuiltinCall of string
    | FinishReturn
    | FinishThrow
    | FinishBlock
    | FinishFunctionDecl of string
    | FinishBlockFunctionDecl of string
    | FinishExportDefault
    | FinishExpressionStatement
    /// Give the statement just lowered (r.S) the source position of the one it lowers.
    | FinishPosition of AST.SourcePosition
    | Resume of IEnumerator<LowerRequest>

type private LowerResults = {
    mutable V: JIR.Expr
    mutable Values: JIR.Expr list
    mutable S: JIR.Stmt
    mutable Body: JIR.Stmt list
    mutable Fn: JIR.FuncDef
    mutable Key: JIR.PropertyKey
}

/// The per-iteration bindings (LowerScope.PerIteration) a function expression
/// mentions and can capture by value now: (source name, binding, wrapper parameter).
let private byValueCaptures (scope: LowerScope) (expr: AST.Expr) =
    if scope.PerIteration.IsEmpty then []
    else
        [ for n in mentionedNames true (AST.SExpr expr) do
            match Map.tryFind n scope.Lexical with
            | Some bound when scope.PerIteration.Contains bound
                              && not (scope.Pending.Contains bound)
                              && not (scope.Dynamic.ContainsKey bound) ->
                yield n, bound, scope.Ids.Synthetic(byValueParameterPrefix + sanitizeSyntheticPart n + "_")
            | _ -> () ]
        |> List.sortBy (fun (_, bound, _) -> bound)

/// The scope a function expression is lowered in: its by-value captures name the
/// wrapper's parameters.
let private byValueScope (scope: LowerScope) captures =
    if List.isEmpty captures then scope
    else { scope with Lexical = captures |> List.fold (fun lexical (n, _, param) -> Map.add n param lexical) scope.Lexical }

/// `((p1, ..) => function ...)(b1, ..)`: the function sees this iteration's values.
let private byValueWrap (scope: LowerScope) captures (fnExpr: JIR.Expr) =
    match captures, fnExpr with
    | [], _ -> fnExpr
    | _, JIR.EFunction inner ->
        let parameters = captures |> List.map (fun (_, _, param) -> param)
        let wrapper : JIR.FuncDef = {
            FuncId = scope.Ids.Function()
            Name = None
            InferredName = None
            SelfBinding = None
            CalleeBinding = None
            Kind = JIR.FuncKind.Ordinary
            Parameters = parameters
            RestParameter = None
            Body = [ JIR.SReturn(Some fnExpr) ]
            PrologueLength = 0
            IsStrict = scope.IsStrict
            IsArrow = true
            IsMethod = false
            FormalLength = parameters.Length
            SourceId = inner.SourceId
            SourceStart = inner.SourceStart
            SourceEnd = inner.SourceEnd
        }
        let args = captures |> List.map (fun (_, bound, _) -> JIR.EVar bound)
        JIR.ECall(JIR.EFunction wrapper, Some(JIR.ELiteral JIR.LUndefined), args, JIR.CallKind.Plain, false)
    | _ -> fnExpr

let rec private inferredName name expr =
    match expr with
    | JIR.EFunction fn when fn.Name.IsNone && fn.InferredName.IsNone ->
        JIR.EFunction { fn with InferredName = Some name }
    // A by-value capture wrapper (byValueWrap): the name is the inner function's.
    | JIR.ECall(JIR.EFunction wrapper, receiver, args, kind, optional)
        when wrapper.IsArrow && not wrapper.Parameters.IsEmpty
             && wrapper.Parameters |> List.forall isByValueParameter ->
        match wrapper.Body with
        | [ JIR.SReturn(Some inner) ] ->
            JIR.ECall(JIR.EFunction { wrapper with Body = [ JIR.SReturn(Some(inferredName name inner)) ] }, receiver, args, kind, optional)
        | _ -> expr
    // A class expression without a name: the wrapper's one argument is the class's
    // `name` (AST.ClassExpressionName).
    | JIR.ECall(JIR.EFunction wrapper, receiver, [JIR.ELiteral(JIR.LString "")], kind, optional)
        when wrapper.Parameters = [AST.ClassExpressionName] ->
        JIR.ECall(JIR.EFunction wrapper, receiver, [JIR.ELiteral(JIR.LString name)], kind, optional)
    | _ -> expr


let private lowerSpreadArray r scope items = seq {
    let plain = function AST.ESpread _ -> false | _ -> true
    let leading, tail = splitLeading plain items
    yield CollectValues(scope,leading)
    let mutable acc = JIR.EArray r.Values
    let mutable rest = tail
    while not (List.isEmpty rest) do
        match rest with
        | AST.ESpread x :: xs ->
            yield Value(scope,x)
            acc <- intrinsicCall AST.SpreadAppend [acc;r.V]
            rest <- xs
        | _ ->
            let run, xs = splitLeading plain rest
            yield CollectValues(scope,run)
            acc <- intrinsicCall AST.ArrayAppend [acc;JIR.EArray r.Values]
            rest <- xs
    r.V <- acc
}


let private lowerMembers r scope props = seq {
    let members = ResizeArray<JIR.PropertyKey * JIR.Expr>()
    for k,v in props do
        match leaf scope v with
        | ValueSome value ->
            r.V <- match k with AST.PropName n -> inferredName n value | _ -> value
        | ValueNone ->
            match k with
            | AST.PropName n -> yield Named(scope,n,v)
            | _ -> yield Value(scope,v)
        let value = r.V
        match k with
        | AST.PropName n | AST.PropGetter n | AST.PropSetter n -> r.Key <- JIR.Named n
        | AST.PropExpr e ->
            match leaf scope e with
            | ValueSome key -> r.Key <- JIR.Computed key
            | ValueNone ->
                yield Value(scope,e)
                r.Key <- JIR.Computed r.V
        | AST.PropSpread -> unsupported "object spread property is not yet supported in JsIR lowering"
        members.Add(r.Key,value)
    r.V <- JIR.EObject(List.ofSeq members)
}

let private lowerObject r scope props = seq {
    let plain (k,_) = isLiteralMember k
    let named (k,_) = isLiteralMember k
    let copy a b = intrinsicCall AST.CopyDataProperties [a;b]
    let undef = JIR.ELiteral JIR.LUndefined
    let leading,tail = splitLeading plain props
    yield! lowerMembers r scope leading
    let mutable acc = r.V
    let mutable rest = tail
    while not (List.isEmpty rest) do
        match rest with
        | (AST.PropSpread,v)::xs ->
            yield Value(scope,v)
            acc <- copy acc r.V
            rest <- xs
        | ((AST.PropGetter n | AST.PropSetter n) as k,v)::xs ->
            let getter = match k with AST.PropGetter _ -> true | _ -> false
            yield Named(scope,(if getter then "get " else "set ") + n,v)
            let a,b = if getter then r.V,undef else undef,r.V
            acc <- intrinsicCall AST.DefineAccessor [acc;JIR.ELiteral(JIR.LString n);a;b]
            rest <- xs
        | (AST.PropComputedAccessor(getter,key),v)::xs ->
            yield Value(scope,key)
            let key = r.V
            yield Value(scope,v)
            let a,b = if getter then r.V,undef else undef,r.V
            // The fifth argument: name the function "get " / "set " + the key (SetFunctionName).
            acc <- intrinsicCall AST.DefineAccessor [acc;key;a;b;JIR.ELiteral(JIR.LBool true)]
            rest <- xs
        | (AST.PropExpr key,v)::xs ->
            yield Value(scope,key)
            let key = r.V
            yield Value(scope,v)
            let nameFromKey = JIR.ELiteral(JIR.LBool(isAnonymousFunctionDefinition v))
            acc <- intrinsicCall AST.DefineData [acc;key;r.V;nameFromKey]
            rest <- xs
        | (AST.PropProto,v)::xs ->
            yield Value(scope,v)
            acc <- intrinsicCall AST.ObjectLiteralProto [acc;r.V]
            rest <- xs
        | (AST.PropName _,_)::_ ->
            let run,xs = splitLeading named rest
            yield! lowerMembers r scope run
            acc <- copy acc r.V
            rest <- xs
        | [] -> ()
    r.V <- acc
}

let private lowerClassMemberGroups r scope groups = seq {
    let groupSize = Js.QuoteLang.LangIntrinsicsRuntime.MemberKind.groupSize
    let length = List.length groups
    if length % groupSize <> 0 then
        unsupported "classDefineMembers: member array length %d is not a multiple of %d" length groupSize
    let values = ResizeArray<JIR.Expr>(length)
    for group in List.chunkBySize groupSize groups do
        match group with
        | [kind;key;a;b] ->
            let accessor = match kind with AST.ENumber n -> (int n &&& 2) <> 0 | _ -> false
            let named prefix x = match key with AST.EString n -> Named(scope,prefix + n,x) | _ -> Value(scope,x)
            yield Value(scope,kind)
            values.Add r.V
            yield Value(scope,key)
            values.Add r.V
            yield named (if accessor then "get " else "") a
            values.Add r.V
            yield (if accessor then named "set " b else Value(scope,b))
            values.Add r.V
        | _ -> unsupported "classDefineMembers: malformed member group"
    r.V <- JIR.EArray(List.ofSeq values)
}

let private lowerForDecl (scope: LowerScope) (decl: AST.ForVarDecl) : JIR.Stmt =
    match decl with
    | AST.ForVar name ->
        JIR.SVarDecl [{ Name = name; Kind = JIR.BindingKind.Var; Value = None }]
    | AST.ForLet name ->
        JIR.SVarDecl [{ Name = bindName scope name; Kind = JIR.BindingKind.Let; Value = None }]
    | AST.ForConst name ->
        JIR.SVarDecl [{ Name = bindName scope name; Kind = JIR.BindingKind.Const; Value = None }]
    | AST.ForExisting name ->
        JIR.SExpr(JIR.EVar(bindName scope name))

let private compoundToBinary = function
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

let private lowerAssignment r scope lhs rhs = seq {
    match lhs with
    | AST.EVar name ->
        yield Named(scope,name,rhs)
        let target = bindName scope name
        if scope.Pending.Contains target then r.V <- JIR.ESequence [r.V; tdzError name]
        else r.V <- tdzWrite scope name target r.V
    | AST.EProperty(obj,_) | AST.EIndex(obj,_) ->
        yield Value(scope,obj)
        let obj = r.V
        let mutable key = Unchecked.defaultof<JIR.PropertyKey>
        match lhs with
        | AST.EProperty(_,name) -> key <- JIR.Named name
        | AST.EIndex(_,AST.EPrivateSymbol id) -> key <- JIR.Private id
        | AST.EIndex(_,k) ->
            yield Value(scope,k)
            key <- JIR.Computed r.V
        | _ -> invalidOp "expected member"
        yield Value(scope,rhs)
        r.V <- writeKey scope obj key r.V
    | _ -> unsupported "unsupported assignment lhs: %A" lhs
}

/// `&&=`, `||=`, `??=`: the operator of a logical assignment.
let private isLogicalOp op =
    match op with
    | AST.BinOp.And | AST.BinOp.Or | AST.BinOp.NullCoalesce -> true
    | _ -> false

let private lowerCompound r scope lhs op rhs = seq {
    match lhs with
    | AST.EProperty(obj,_) | AST.EIndex(obj,_) ->
        let objVar = JIR.EVar(freshSyntheticVar scope "compoundObj")
        let keyVar =
            match lhs with
            | AST.EIndex(_,AST.EPrivateSymbol _) -> None
            | AST.EIndex _ -> Some(JIR.EVar(freshSyntheticVar scope "compoundKey"))
            | _ -> None
        yield Value(scope,obj)
        let initObj = JIR.EAssign(objVar,r.V)
        let mutable key = Unchecked.defaultof<JIR.PropertyKey>
        let mutable initKey = None
        match lhs,keyVar with
        | AST.EProperty(_,n),_ -> key <- JIR.Named n
        | AST.EIndex(_,AST.EPrivateSymbol id),_ -> key <- JIR.Private id
        | AST.EIndex(_,k),Some v ->
            yield Value(scope,k)
            initKey <- Some(JIR.EAssign(v,r.V)); key <- JIR.Computed v
        | _ -> invalidOp "expected member"
        yield Value(scope,rhs)
        let update =
            if isLogicalOp op then
                // `a.k ||= v`: the write happens only when the operator does not short-circuit.
                JIR.EBinary(op,readKey scope objVar key,writeKey scope objVar key r.V)
            else writeKey scope objVar key (JIR.EBinary(op,readKey scope objVar key,r.V))
        r.V <- JIR.ESequence(match initKey with Some k -> [initObj;k;update] | None -> [initObj;update])
    | AST.EVar _ when isLogicalOp op -> yield Value(scope,AST.EBinary(op,lhs,AST.EAssign(lhs,rhs)))
    | AST.EVar _ -> yield! lowerAssignment r scope lhs (AST.EBinary(op,lhs,rhs))
    | _ -> unsupported "unsupported compound assignment lhs: %A" lhs
}

/// `++x` / `--x`: the read, the update value (`EUnary(PreInc | PreDec, old)`: ToNumeric
/// and one of the old value's own type, so `++s` of the string "5" is 6 and a BigInt
/// stays one) and the write; the result is the new value.
let private lowerPreUpdate r (scope: LowerScope) (op: AST.UnaryOp) (inner: AST.Expr) = seq {
    match inner with
    | AST.EVar name ->
        yield Value(scope,inner)
        r.V <- JIR.EAssign(JIR.EVar(bindName scope name), JIR.EUnary(op, r.V))
    | AST.EProperty(obj,_) | AST.EIndex(obj,_) ->
        let objVar = JIR.EVar(freshSyntheticVar scope "compoundObj")
        let keyVar =
            match inner with
            | AST.EIndex(_,AST.EPrivateSymbol _) -> None
            | AST.EIndex _ -> Some(JIR.EVar(freshSyntheticVar scope "compoundKey"))
            | _ -> None
        yield Value(scope,obj)
        let initObj = JIR.EAssign(objVar,r.V)
        let mutable key = Unchecked.defaultof<JIR.PropertyKey>
        let mutable initKey = None
        match inner,keyVar with
        | AST.EProperty(_,n),_ -> key <- JIR.Named n
        | AST.EIndex(_,AST.EPrivateSymbol id),_ -> key <- JIR.Private id
        | AST.EIndex(_,k),Some v ->
            yield Value(scope,k)
            initKey <- Some(JIR.EAssign(v,r.V)); key <- JIR.Computed v
        | _ -> invalidOp "expected member"
        let update = writeKey scope objVar key (JIR.EUnary(op,readKey scope objVar key))
        r.V <- JIR.ESequence(match initKey with Some k -> [initObj;k;update] | None -> [initObj;update])
    | _ -> unsupported "unsupported update lhs: %A" inner
}

/// `x++` / `x--`: the old value is ToNumeric of what was read, the new one its update
/// value (see lowerPreUpdate); the result is the old value.
let private lowerPostUpdate r (scope: LowerScope) (op: AST.UnaryOp) (inner: AST.Expr) = seq {
    let oldName = freshSyntheticVar scope "postUpdateOld"
    let oldVar = JIR.EVar oldName
    let stepOp =
        match op with
        | AST.PostInc -> AST.PreInc
        | AST.PostDec -> AST.PreDec
        | _ -> failwith "unreachable"
    let numericOld value = JIR.EUnary(AST.ToNumeric, value)
    let updatedValue = JIR.EUnary(stepOp, oldVar)
    match inner with
    | AST.EVar name ->
        let write = JIR.EAssign(JIR.EVar(bindName scope name), updatedValue)
        yield Value(scope,inner)
        r.V <- JIR.ESequence [
            JIR.EAssign(oldVar, numericOld r.V)
            write
            oldVar
        ]
    | AST.EProperty(obj, name) ->
        let objName = freshSyntheticVar scope "postUpdateObj"
        let objVar = JIR.EVar objName
        yield Value(scope,obj)
        r.V <- JIR.ESequence [
            JIR.EAssign(objVar, r.V)
            JIR.EAssign(oldVar, numericOld (JIR.ERead(objVar, JIR.Named name, false)))
            JIR.EWrite(objVar, JIR.Named name, updatedValue, scope.IsStrict)
            oldVar
        ]
    | AST.EIndex(obj, AST.EPrivateSymbol id) ->
        let objName = freshSyntheticVar scope "postUpdateObj"
        let objVar = JIR.EVar objName
        yield Value(scope,obj)
        r.V <- JIR.ESequence [
            JIR.EAssign(objVar, r.V)
            JIR.EAssign(oldVar, numericOld (privateRead scope objVar id))
            privateWrite scope objVar id updatedValue
            oldVar
        ]
    | AST.EIndex(obj, key) ->
        let objName = freshSyntheticVar scope "postUpdateObj"
        let keyName = freshSyntheticVar scope "postUpdateKey"
        let objVar = JIR.EVar objName
        let keyVar = JIR.EVar keyName
        yield Value(scope,obj)
        let obj = r.V
        yield Value(scope,key)
        r.V <- JIR.ESequence [
            JIR.EAssign(objVar, obj)
            JIR.EAssign(keyVar, r.V)
            JIR.EAssign(oldVar, numericOld (JIR.ERead(objVar, JIR.Computed keyVar, false)))
            JIR.EWrite(objVar, JIR.Computed keyVar, updatedValue, scope.IsStrict)
            oldVar
        ]
    | _ -> unsupported "unsupported post-update lhs: %A" inner
}

let private lowerCall r scope callee args = seq {
    match callee,args with
    | AST.EIntrinsic AST.DirectEval,[callee;receiver;outer;actuals] ->
        // Evaluate the Reference and ArgumentList once, in source order,
        // before the intrinsic identity test. Only genuine direct eval needs
        // the live lexical environment (not a snapshot of the current values).
        let temp label = JIR.EVar(freshSyntheticVar scope label)
        let fn,argv = temp "evalFn",temp "evalArgs"
        yield Value(scope,callee)
        let resolve = JIR.EAssign(fn,r.V)
        yield Value(scope,actuals)
        let evaluateArgs = JIR.EAssign(argv,r.V)
        yield Value(scope,receiver)
        let receiver = r.V
        yield Value(scope,outer)
        let environment = temp "evalEnv"
        let bindings = ResizeArray<JIR.Expr>()
        bindings.Add(JIR.EAssign(environment,JIR.EBuiltinCall("obj_create",[r.V])))
        for name in realizeBoundNames true scope.Bound do
            yield Value(scope,AST.EArrowFunction([],[AST.SReturn(Some(AST.EVar name))]))
            let getter = r.V
            let value = "%evalValue"
            yield Value(scope,AST.EArrowFunction([value],[AST.SExpr(AST.EAssign(AST.EVar name,AST.EVar value))]))
            bindings.Add(intrinsicCall AST.DefineAccessor [environment;JIR.ELiteral(JIR.LString name);getter;r.V])
        let env =
            match scope.Bound with
            | Some root when root.GlobalScript -> JIR.ELiteral JIR.LNull
            | _ ->
                bindings.Add environment
                JIR.ESequence(List.ofSeq bindings)
        let realm (index: int64) =
            JIR.ERead(JIR.EIntrinsic AST.DirectEval,JIR.Computed(JIR.ELiteral(JIR.LNumber(float index))),false)
        let direct = realm Js.QuoteLang.JsHeap.IteratorIntrinsic.directEval
        let original = realm Js.QuoteLang.JsHeap.IteratorIntrinsic.originalEval
        let evaluate =
            JIR.ECall(direct,None,[argv;env;JIR.ELiteral(JIR.LBool scope.IsStrict);receiver],JIR.CallKind.Plain,false)
        r.V <- JIR.ESequence [resolve;evaluateArgs;JIR.EConditional(JIR.EBinary(AST.StrictEq,fn,original),evaluate,applyCall fn (JIR.ELiteral JIR.LUndefined) argv)]
    | AST.EIntrinsic AST.DirectEval,_ -> invalidOp "malformed direct eval"
    | AST.EIntrinsic AST.CallWithThis,fn::receiver::args ->
        yield Value(scope,fn)
        let fn = r.V
        yield Value(scope,receiver)
        let receiver = r.V
        if hasSpreadArgs args then
            yield! lowerSpreadArray r scope args
            r.V <- applyCall fn receiver r.V
        else
            yield CollectValues(scope,args)
            r.V <- JIR.ECall(fn,Some receiver,r.Values,JIR.CallKind.Plain,false)
    | AST.EIntrinsic AST.CallWithThis,_ -> unsupported "Intrinsic.CallWithThis needs a callee and a receiver"
    | AST.EIntrinsic AST.NamedEvaluation,[AST.EString name;definition] ->
        yield Named(scope,name,definition)
    | AST.EIntrinsic AST.NamedEvaluation,_ -> unsupported "Intrinsic.NamedEvaluation needs a name and a definition"
    | AST.EIndex(obj,AST.EPrivateSymbol i),_ ->
        // obj.#m(args): the receiver is evaluated once, then the member read, then the
        // arguments.
        let receiver = JIR.EVar(freshSyntheticVar scope "privateThis")
        yield Value(scope,obj)
        let obj = r.V
        let fn = JIR.EVar(freshSyntheticVar scope "privateFn")
        if hasSpreadArgs args then
            let init = [JIR.EAssign(receiver,obj);JIR.EAssign(fn,privateRead scope receiver i)]
            yield! lowerSpreadArray r scope args
            r.V <- JIR.ESequence(init @ [applyCall fn receiver r.V])
        else
            let init = [JIR.EAssign(receiver,obj);JIR.EAssign(fn,privateRead scope receiver i)]
            yield CollectValues(scope,args)
            r.V <- JIR.ESequence(init @ [JIR.ECall(fn,Some receiver,r.Values,JIR.CallKind.Plain,false)])
    | AST.EIntrinsic AST.ClassDefineMembers,[ctor;AST.EArray groups] ->
        yield Value(scope,ctor)
        let ctor = r.V
        yield! lowerClassMemberGroups r scope groups
        r.V <- intrinsicCall AST.ClassDefineMembers [ctor;r.V]
    | AST.EIntrinsic i,_ ->
        yield CollectValues(scope,args)
        r.V <- intrinsicCall i r.Values
    | _ when hasSpreadArgs args ->
        match callee with
        | AST.EProperty(obj,_) | AST.EIndex(obj,AST.EPrivateSymbol _) ->
            let receiver = JIR.EVar(freshSyntheticVar scope "spreadThis")
            yield Value(scope,obj)
            let obj = r.V
            let fn = JIR.EVar(freshSyntheticVar scope "spreadFn")
            let key = match callee with AST.EProperty(_,n) -> JIR.Named n | AST.EIndex(_,AST.EPrivateSymbol i) -> JIR.Private i | _ -> invalidOp "expected member"
            yield! lowerSpreadArray r scope args
            r.V <- JIR.ESequence [JIR.EAssign(receiver,obj);JIR.EAssign(fn,readKey scope receiver key);applyCall fn receiver r.V]
        | AST.EIndex(obj,k) ->
            let receiver = JIR.EVar(freshSyntheticVar scope "spreadThis")
            let key = JIR.EVar(freshSyntheticVar scope "spreadKey")
            let fn = JIR.EVar(freshSyntheticVar scope "spreadFn")
            yield Value(scope,obj)
            let obj = r.V
            yield Value(scope,k)
            let k = r.V
            yield! lowerSpreadArray r scope args
            r.V <- JIR.ESequence [JIR.EAssign(receiver,obj);JIR.EAssign(key,k);JIR.EAssign(fn,JIR.ERead(receiver,JIR.Computed key,false));applyCall fn receiver r.V]
        | _ ->
            yield Value(scope,callee)
            let fn = r.V
            yield! lowerSpreadArray r scope args
            r.V <- applyCall fn (JIR.ELiteral JIR.LUndefined) r.V
    | _ ->
        match callee with
        | AST.EProperty(obj,_) | AST.EIndex(obj,_) ->
            yield Value(scope,obj)
            let receiver = r.V
            match callee with
            | AST.EProperty(_,n) -> r.Key <- JIR.Named n
            | AST.EIndex(_,AST.EPrivateSymbol i) -> r.Key <- JIR.Private i
            | AST.EIndex(_,k) ->
                yield Value(scope,k)
                r.Key <- JIR.Computed r.V
            | _ -> invalidOp "expected member"
            let fn = JIR.ERead(receiver,r.Key,false)
            yield CollectValues(scope,args)
            r.V <- JIR.ECall(fn,Some receiver,r.Values,JIR.CallKind.Method,false)
        | _ ->
            yield Value(scope,callee)
            let fn = r.V
            yield CollectValues(scope,args)
            r.V <- JIR.ECall(fn,None,r.Values,JIR.CallKind.Plain,false)
}

// A call whose receiver, computed key and arguments are leaves needs no
// suspended iterator. All other calls retain the same ordered lowering path.
let private leafCall scope callee args =
    if not (List.forall isLeaf args) then ValueNone
    else
        let target =
            match callee with
            | AST.EIntrinsic _ -> ValueNone
            | AST.EProperty(obj,n) ->
                match leaf scope obj with
                | ValueSome receiver ->
                    ValueSome(JIR.ERead(receiver,JIR.Named n,false),Some receiver,JIR.CallKind.Method)
                | ValueNone -> ValueNone
            | AST.EIndex(obj,key) ->
                match leaf scope obj with
                | ValueSome receiver ->
                    match key with
                    | AST.EPrivateSymbol _ -> ValueNone
                    | _ ->
                        match leaf scope key with
                        | ValueSome k ->
                            ValueSome(JIR.ERead(receiver,JIR.Computed k,false),Some receiver,JIR.CallKind.Method)
                        | ValueNone -> ValueNone
                | ValueNone -> ValueNone
            | _ ->
                match leaf scope callee with
                | ValueSome fn -> ValueSome(fn,None,JIR.CallKind.Plain)
                | ValueNone -> ValueNone
        match target with
        | ValueNone -> ValueNone
        | ValueSome(fn,receiver,kind) ->
            ValueSome(JIR.ECall(fn,receiver,leafList scope args,kind,false))

let private lowerComplexValue r scope expr = seq {
    match expr with
    | AST.EUnary((AST.PreInc | AST.PreDec) as op,inner) -> yield! lowerPreUpdate r scope op inner
    | AST.EUnary((AST.PostInc | AST.PostDec) as op,inner) -> yield! lowerPostUpdate r scope op inner
    | AST.EUnary(AST.Delete,inner) ->
        // Strict code: a delete the object refuses (a non-configurable property) throws a
        // TypeError (the realm's strictFailure, reason 6).
        let strictDelete (deletion: JIR.Expr) (obj: JIR.Expr) (key: JIR.Expr) =
            if not scope.IsStrict then deletion
            else
                let fail = JIR.ECall(intrinsicFunction AST.StrictFailure, Some(JIR.ELiteral(JIR.LNumber 6.0)), [key; obj], JIR.CallKind.Plain, false)
                JIR.EConditional(deletion, JIR.ELiteral(JIR.LBool true), fail)
        match inner with
        | AST.EProperty(obj,n) ->
            yield Value(scope,obj)
            r.V <- strictDelete (JIR.EDelete(r.V,JIR.Named n)) r.V (JIR.ELiteral(JIR.LString n))
        | AST.EIndex(_,AST.EPrivateSymbol _) ->
            failwith "SyntaxError: Private fields can not be deleted"
        | AST.EIndex(obj,k) ->
            yield Value(scope,obj)
            let obj = r.V
            yield Value(scope,k)
            r.V <- strictDelete (JIR.EDelete(obj,JIR.Computed r.V)) obj r.V
        | AST.EVar n ->
            if scope.IsStrict then failwith "SyntaxError: deleting an unqualified identifier in strict mode"
            r.V <- JIR.EUnary(AST.Delete,JIR.EVar(bindName scope n))
        | _ ->
            yield Value(scope,inner)
            r.V <- JIR.ESequence [r.V;JIR.ELiteral(JIR.LBool true)]
    | AST.EIndex(obj,k) ->
        yield Value(scope,obj)
        let obj = r.V
        yield Value(scope,k)
        r.V <- JIR.ERead(obj,JIR.Computed r.V,false)
    | AST.ENew(ctor,args) ->
        yield Value(scope,ctor)
        let ctor = r.V
        if hasSpreadArgs args then
            yield! lowerSpreadArray r scope args
            r.V <- constructCall ctor r.V
        else
            yield CollectValues(scope,args)
            r.V <- JIR.ECall(ctor,None,r.Values,JIR.CallKind.Construct,false)
    | AST.ETernary(c,t,f) ->
        yield Value(scope,c)
        let c = r.V
        yield Value(scope,t)
        let t = r.V
        yield Value(scope,f)
        r.V <- JIR.EConditional(c,t,r.V)
    | AST.EFunction(n,p,b) | AST.EAsyncFunction(n,p,b) | AST.EGeneratorFunction(n,p,b) | AST.EAsyncGeneratorFunction(n,p,b) ->
        let kind =
            match expr with
            | AST.EFunction _ -> JIR.FuncKind.Ordinary
            | AST.EAsyncFunction _ -> JIR.FuncKind.Async
            | AST.EAsyncGeneratorFunction _ -> JIR.FuncKind.AsyncGenerator
            | _ -> JIR.FuncKind.Generator
        let captures = byValueCaptures scope expr
        yield Function(byValueScope scope captures,kind,false,n,n,p,b)
        r.V <- byValueWrap scope captures (JIR.EFunction r.Fn)
    | AST.EArrowFunction(p,b) | AST.EAsyncArrowFunction(p,b) ->
        let kind = match expr with AST.EArrowFunction _ -> JIR.FuncKind.Ordinary | _ -> JIR.FuncKind.Async
        let captures = byValueCaptures scope expr
        yield Function(byValueScope scope captures,kind,true,None,None,p,b)
        r.V <- byValueWrap scope captures (JIR.EFunction r.Fn)
    | AST.ETemps(names,x) ->
        // Locals of the function being lowered (declared in front of its body), like the
        // temporaries this lowering makes itself.
        scope.Synthetics.AddRange names
        yield Value(scope,x)
    | AST.EAwait x | AST.EYield x | AST.EYieldStar x ->
        yield Value(scope,x)
        let site = scope.Ids.Site()
        r.V <- match expr with AST.EAwait _ -> JIR.EAwait(site,r.V) | AST.EYield _ -> JIR.EYield(site,Some r.V) | _ -> JIR.EYieldStar(site,r.V)
    | AST.ETemplateLiteral(strings,exprs) ->
        let mutable result = None
        let append x = result <- Some(match result with None -> x | Some v -> JIR.EBinary(AST.BinOp.Add,v,x))
        let mutable rest = exprs
        for s in strings do
            if s <> "" then append (JIR.ELiteral(JIR.LString s))
            match rest with
            | x::xs ->
                yield Value(scope,x)
                append (JIR.EBuiltinCall("to_string",[r.V]))
                rest <- xs
            | [] -> ()
        r.V <- Option.defaultValue (JIR.ELiteral(JIR.LString "")) result
    | _ -> invalidOp "expected complex expression"
}

let private lowerFunction r enclosingScope kind isArrow name (selfBinding: string option) parameters body = seq {
    let funcId = enclosingScope.Ids.Function()
    let prologueLength = AST.FunctionInfo.parameterPrologueLength body
    let isMethod = AST.FunctionInfo.isMethod body
    let (formalLength, sourceId, sourceStart, sourceEnd, body) = AST.FunctionInfo.extract body
    let struct(positional, rest) = splitParameters parameters
    let inheritedLexical = enclosingScope.Lexical
    let needFunctionNames = selfBinding.IsSome || not (Map.isEmpty inheritedLexical)
    let paramNames =
        if needFunctionNames then parameters |> List.map stripRestPrefix |> Set.ofList
        else Set.empty
    // A lone deferred body already has distinct declarations and capture facts.
    // Parameter prologues and other mixed bodies still need the full scans.
    let struct(deferred, functionIsStrict, functionScopedNames, directLexicalList, captureThis) =
        match body with
        | [AST.SDeferredBody span] ->
            let vars = if needFunctionNames then ValueSome(Set.ofList span.VarNames) else ValueNone
            struct(true, enclosingScope.IsStrict || span.IsStrict, vars, span.LexicalNames, not isArrow && span.UsesThis)
        | _ ->
            let strict = enclosingScope.IsStrict || hasUseStrict body
            let vars = if needFunctionNames then ValueSome(collectFunctionScopedNamesInBody strict body) else ValueNone
            struct(false, strict, vars, lexicalNamesInStmtList body, not isArrow && bodyNeedsArrowThisCapture body)
    let thisAlias =
        if captureThis then Some(enclosingScope.Ids.Synthetic "arrowThis") else None
    let selfBinding =
        selfBinding
        |> Option.filter (fun selfName ->
            not (Set.contains selfName paramNames)
            && not (Set.contains selfName (ValueOption.defaultValue Set.empty functionScopedNames))
            && not (List.contains selfName directLexicalList))
    let lexical =
        if Map.isEmpty inheritedLexical then inheritedLexical
        else
            let localNames =
                Set.unionMany
                    [ paramNames
                      ValueOption.defaultValue Set.empty functionScopedNames
                      selfBinding |> Option.map Set.singleton |> Option.defaultValue Set.empty
                      thisAlias |> Option.map Set.singleton |> Option.defaultValue Set.empty ]
            localNames |> Seq.fold (fun names name -> Map.remove name names) inheritedLexical
    // The parser's makeArguments statement passes the function itself as `callee`:
    // that binding (Ast.CalleeBindingName) is the function object, set at entry.
    let calleeBinding =
        if not deferred && (body |> List.exists (function
            | AST.SExpr(AST.ECall(AST.EIntrinsic AST.MakeArguments, [_; AST.EVar n; _])) -> n = AST.CalleeBindingName
            | _ -> false))
        then Some AST.CalleeBindingName
        else None
    let syntheticVars = ResizeArray<string>()
    let bodyScope =
        {
            Bound =
                boundChild enclosingScope.Bound parameters
                    (Option.toList selfBinding @ Option.toList calleeBinding)
                    (Some body) functionScopedNames
            Lexical = lexical
            ThisAlias = if isArrow then enclosingScope.ThisAlias else thisAlias
            InArrow = isArrow
            IsStrict = functionIsStrict
            Ids = enclosingScope.Ids
            Synthetics = syntheticVars
            Pending = System.Collections.Generic.HashSet<string>()
            Dynamic = enclosingScope.Dynamic
            FunctionId = obj()
            CaseKey = null
            Holes = ref []
            BlockFunctions = Set.empty
            InLoop = false
            PerIteration = Set.empty
        }
        |> withLexicalBindings directLexicalList
        // Deferred declarations are marked when the concrete statements are lowered.
        |> fun scope -> if deferred then scope else markPending body scope
    // A generator's parameter-binding statements are lowered on their own so that the
    // number of statements they become is known (FuncDef.PrologueLength).
    let splitPrologue = (kind = JIR.FuncKind.Generator || kind = JIR.FuncKind.AsyncGenerator) && prologueLength > 0 && prologueLength <= List.length body
    let mutable loweredPrologue = []
    if splitPrologue then
        yield Statements(bodyScope,List.take prologueLength body)
        loweredPrologue <- r.Body
    yield Statements(bodyScope,(if splitPrologue then List.skip prologueLength body else body))
    let loweredRest = r.Body
    let loweredBody =
        match thisAlias with
        | Some alias ->
            JIR.SVarDecl [{ Name = alias; Kind = JIR.BindingKind.Var; Value = Some JIR.EThis }] :: (loweredPrologue @ loweredRest)
        | None -> loweredPrologue @ loweredRest
        |> prependSyntheticVarDecls syntheticVars
    // The declarations put in front (this alias, synthetic temporaries) run with the prologue.
    let loweredPrologueLength =
        if splitPrologue then loweredBody.Length - loweredRest.Length else 0
    r.Fn <- {
        FuncId = funcId
        Name = name
        InferredName = None
        SelfBinding = selfBinding
        CalleeBinding = calleeBinding
        Kind = kind
        Parameters = positional
        RestParameter = rest
        Body = loweredBody
        PrologueLength = loweredPrologueLength
        IsStrict = bodyScope.IsStrict
        IsArrow = isArrow
        IsMethod = isMethod
        FormalLength = (if formalLength >= 0 then formalLength else positional.Length)
        SourceId = sourceId
        SourceStart = sourceStart
        SourceEnd = sourceEnd
    }
}

let private lowerMany r scope stmt = seq {
    match stmt with
    | AST.SSeq b -> yield Statements(scope,b)
    | _ ->
        yield Statement(scope,stmt)
        r.Body <- [r.S]
}

let private lowerStatement r scope stmt = seq {
    match stmt with
    | AST.SVar _ | AST.SLet _ | AST.SConst _ | AST.SSyntheticDecl _ | AST.SExpr _ ->
        invalidOp "expected complex statement"
    | AST.SIf(c,t,f) ->
        yield Value(scope,c)
        let cond = r.V
        yield! lowerMany r scope t
        let yes = r.Body
        let mutable no = None
        match f with
        | Some f ->
            yield! lowerMany r scope f
            no <- Some r.Body
        | None -> ()
        r.S <- JIR.SIf(cond,yes,no)
    | AST.SWhile(c,b) | AST.SDoWhile(b,c) ->
        let kind = match stmt with AST.SWhile _ -> JIR.IterationKind.While | _ -> JIR.IterationKind.DoWhile
        let site = scope.Ids.Site()
        yield Value(scope,c)
        let cond = r.V
        yield! lowerMany r { scope with InLoop = true } b
        r.S <- JIR.SLoop(site,kind,None,Some cond,None,r.Body)
    | AST.SFor(init,cond,step,b) ->
        let constNames, letNames =
            match init with
            | Some(AST.SConst(n,_)) -> [n], []
            | Some(AST.SLet(n,_)) -> [], [n]
            | Some(AST.SSeq xs) ->
                let leaves = declarationLeaves xs |> Seq.toList
                let cs = leaves |> List.choose (function AST.SConst(n,_) -> Some n | _ -> None)
                let ls = leaves |> List.choose (function AST.SLet(n,_) -> Some n | _ -> None)
                cs, ls
            | _ -> [], []
        let names = constNames @ letNames
        let sc = withLexicalBindings names scope
        let site = scope.Ids.Site()
        let mutable init' = None
        let mutable cond' = None
        let mutable step' = None
        match init with
        | Some i ->
            yield Statement(sc,i)
            init' <- Some r.S
        | None -> ()
        match cond with
        | Some c ->
            yield Value(sc,c)
            cond' <- Some r.V
        | None -> ()
        match step with
        | Some x ->
            yield Value(sc,x)
            step' <- Some r.V
        | None -> ()
        yield! lowerMany r ({ sc with InLoop = true } |> withPerIteration constNames letNames b) b
        r.S <- JIR.SLoop(site,JIR.IterationKind.For,init',cond',step',r.Body)
    | AST.SForIn(d,obj,b) | AST.SForOf(d,obj,b) ->
        let sc = match d with AST.ForLet n | AST.ForConst n -> withLexicalBindings [n] scope | _ -> scope
        let kind = match stmt with AST.SForIn _ -> JIR.IterationKind.ForIn | _ -> JIR.IterationKind.ForOf
        let site = scope.Ids.Site()
        let decl = lowerForDecl sc d
        yield Value(scope,obj)
        let obj = r.V
        let constNames, letNames =
            match d with
            | AST.ForConst n -> [n], []
            | AST.ForLet n -> [], [n]
            | _ -> [], []
        yield! lowerMany r ({ sc with InLoop = true } |> withPerIteration constNames letNames b) b
        r.S <- JIR.SLoop(site,kind,Some decl,Some obj,None,r.Body)
    | AST.SLabel(n,b) ->
        yield! lowerMany r scope b
        r.S <- JIR.SLabel(n,r.Body)
    | AST.SIteratorGuard(b,records) ->
        // The steps in the enclosing scope (their declarations are its own), protected:
        // an abrupt completion closes every iterator record still open, last first;
        // quietly for a throw, whose exception then propagates.
        let exn = freshLexicalName scope.Ids "iteratorGuard"
        let close isThrow =
            records |> List.rev |> List.map (fun record ->
                JIR.SExpr(intrinsicCall AST.DestructClose [JIR.EVar(bindName scope record); JIR.ELiteral(JIR.LBool isThrow)]))
        yield Statements(scope,b)
        r.S <- JIR.STry(r.Body, Some { Binding=Some exn; Body=close true @ [JIR.SThrow(JIR.EVar exn)] }, Some(close false))
    | AST.STry(b,n,h,f) ->
        let sc = blockScope b None scope
        let mutable handler: JIR.CatchClause option = None
        // Lower the handler before the protected body: its fresh bindings,
        // function and suspension ids precede the body's in the reference IR.
        if n <> "" || not (List.isEmpty h) then
            let name = freshLexicalName scope.Ids n
            let hs =
                { scope with
                    Bound = boundChild scope.Bound [] [n] None ValueNone
                    Lexical = Map.add n name scope.Lexical }
                |> blockScope h (if n = "" then None else Some n)
            yield Statements(hs, hoistBlockFunctions scope.IsStrict h)
            handler <- Some { Binding=Some name; Body=r.Body }
        yield Statements(sc, hoistBlockFunctions scope.IsStrict b)
        let body = r.Body
        let mutable cleanup = None
        match f with
        | Some f ->
            yield Statements(blockScope f None scope, hoistBlockFunctions scope.IsStrict f)
            cleanup <- Some r.Body
        | None -> ()
        r.S <- JIR.STry(body,handler,cleanup)
    | AST.SSwitch(x,cases) ->
        yield Value(scope,x)
        let value = r.V
        // The cases share one scope: a binding one case declares is visible (and in its
        // dead zone unless that case ran) in the others.
        let bodies = cases |> List.map (fun c -> c.Body)
        let keys = cases |> List.map (fun _ -> obj())
        let declarations = List.concat bodies
        let sc0 = withLexicalBindings (lexicalNamesInStmtList declarations) scope
        let holes = markPendingCases bodies keys sc0
        let sc =
            withBlockLexicalFunctions scope.IsStrict declarations sc0
            |> withBlockIterations declarations None stmt
        let hoistedFns = ResizeArray<AST.Stmt>()
        let arms = ResizeArray<JIR.SwitchCase>()
        for c, key in List.zip cases keys do
            let caseFns, caseRest = extractBlockFunctions scope.IsStrict c.Body
            hoistedFns.AddRange caseFns
            let mutable test = None
            match c.Test with
            | Some x ->
                yield Value(sc,x)
                test <- Some r.V
            | None -> ()
            yield Statements({ sc with CaseKey = key; Holes = ref [] }, caseRest)
            arms.Add { Test=test; Body=r.Body }
        let mutable fnStmts = []
        if hoistedFns.Count > 0 then
            yield Statements({ sc with CaseKey = null; Holes = ref [] }, List.ofSeq hoistedFns)
            fnStmts <- r.Body
        let switch = JIR.SSwitch(value,List.ofSeq arms)
        let prefix = List.map holeDecl holes @ fnStmts
        r.S <- if prefix.IsEmpty then switch else JIR.SBlock(prefix @ [switch])
    | AST.SWith(x,b) ->
        let n = scope.Ids.Synthetic "with"
        // The object comes first on the scope chain for every name the body does not declare
        // lexically itself (desugarWithBody adds those), whatever binds it outside: a parameter,
        // a local or a script-level var. Only the lowering's own synthetic names are not looked
        // up on it.
        let visibleNames =
            Map.fold (fun names original _ -> Set.add original names)
                (realizeBoundNames false scope.Bound) scope.Lexical
            |> Set.filter AST.isSyntheticName
        let rewritten = AST.desugarWithBody Parser.parseDeferredBody n visibleNames b
        yield Value(scope,x)
        let decl = JIR.SVarDecl [{Name=n;Kind=JIR.BindingKind.Let;Value=Some r.V}]
        let sc =
            scope
            |> withLexicalBindings (lexicalNamesInStmtList rewritten)
            |> withBlockLexicalFunctions scope.IsStrict rewritten
        yield Statements(sc, hoistBlockFunctions scope.IsStrict rewritten)
        r.S <- JIR.SBlock [decl;JIR.SBlock r.Body]
    | _ -> invalidOp "expected complex statement"
}



// Arithmetic/member spines can be arbitrarily deep. Reuse their backing array
// rather than allocating every intermediate capacity while walking them.
type private ExprSpine() =
    let pool = System.Buffers.ArrayPool<AST.Expr>.Shared
    let mutable items = pool.Rent 16
    let mutable count = 0
    member _.Count = count
    member _.Push(x) =
        if count = items.Length then
            let larger = pool.Rent(items.Length * 2)
            System.Array.Copy(items,larger,count)
            pool.Return(items,clearArray=true)
            items <- larger
        items.[count] <- x
        count <- count + 1
    member _.Pop() =
        count <- count - 1
        let x = items.[count]
        items.[count] <- Unchecked.defaultof<_>
        x
    interface System.IDisposable with
        member _.Dispose() = pool.Return(items,clearArray=true)

let rec private runLowering initial : LowerResults =
    let r = { V=JIR.EThis; Values=[]; S=JIR.SBlock []; Body=[]; Fn=Unchecked.defaultof<_>; Key=Unchecked.defaultof<_> }
    let work = Stack<LowerRequest>()
    let push x = work.Push x
    let suspend (steps: seq<LowerRequest>) = push (Resume(steps.GetEnumerator()))
    let collect sc items (buffer: ResizeArray<JIR.Expr>) =
        let mutable rest = items
        let mutable paused = false
        while not paused && not (List.isEmpty rest) do
            match rest with
            | x :: xs ->
                match leaf sc x with
                | ValueSome value ->
                    buffer.Add value
                    rest <- xs
                | ValueNone ->
                    push (ContinueValues(sc,xs,buffer))
                    push (Value(sc,x))
                    paused <- true
            | [] -> ()
        if not paused then r.Values <- List.ofSeq buffer
    // The usual left-associated binary/member chain needs just one pointer
    // per parent. Save the lowered left operand only while evaluating a right
    // child, tagged with its parent depth. Nested complex requests start a
    // new segment at spine.Count, and never consume a caller's parent.
    use spine = new ExprSpine()
    let lefts = Stack<struct(int * JIR.Expr)>()
    let values sc boundary first =
        let mutable current = first
        let mutable running = true
        while running do
            match current with
            | ValueSome x ->
                current <- ValueNone
                match x with
                | AST.EUnary _ when AST.Elision.isElision x -> r.V <- JIR.ELiteral JIR.LHole
                | AST.EUnary(AST.Neg,AST.ENumber n) -> r.V <- JIR.ELiteral(JIR.LNumber -n)
                | AST.EUnary(AST.Pos,AST.ENumber n) -> r.V <- JIR.ELiteral(JIR.LNumber n)
                | AST.EUnary((AST.Neg | AST.Pos | AST.Not | AST.TypeOf | AST.BitNot | AST.Void),a)
                | AST.EBinary(_,a,_) | AST.EProperty(a,_) | AST.EIndex(a,AST.EPrivateSymbol _) ->
                    spine.Push x
                    current <- ValueSome a
                | AST.ESpread a -> current <- ValueSome a
                | AST.EAssign(AST.EVar name,rhs) ->
                    let bound = bindName sc name
                    match leaf sc rhs with
                    | ValueSome v when sc.Pending.Contains bound -> r.V <- JIR.ESequence [v; tdzError name]
                    | ValueSome v -> r.V <- tdzWrite sc name bound (inferredName name v)
                    | ValueNone when sc.Pending.Contains bound ->
                        if spine.Count > boundary then push (FinishValues(sc,boundary))
                        push (FinishTdzAssignment name)
                        push (Value(sc,rhs))
                        running <- false
                    | ValueNone ->
                        if spine.Count > boundary then push (FinishValues(sc,boundary))
                        push (FinishVarAssignment(sc,name,bound))
                        push (Value(sc,rhs))
                        running <- false
                | AST.EComma xs ->
                    if List.forall isLeaf xs then r.V <- JIR.ESequence(leafList sc xs)
                    else
                        if spine.Count > boundary then push (FinishValues(sc,boundary))
                        push FinishSequence
                        push (CollectValues(sc,xs))
                        running <- false
                | AST.EArray xs ->
                    if List.forall isLeaf xs then r.V <- JIR.EArray(leafList sc xs)
                    else
                        if spine.Count > boundary then push (FinishValues(sc,boundary))
                        if hasSpreadArgs xs then suspend (lowerSpreadArray r sc xs)
                        else
                            push FinishArray
                            push (CollectValues(sc,xs))
                        running <- false
                | AST.EBuiltinCall(name,xs) ->
                    if List.forall isLeaf xs then r.V <- JIR.EBuiltinCall(name,leafList sc xs)
                    else
                        if spine.Count > boundary then push (FinishValues(sc,boundary))
                        push (FinishBuiltinCall name)
                        push (CollectValues(sc,xs))
                        running <- false
                | AST.ECall(fn,args) ->
                    match leafCall sc fn args with
                    | ValueSome result -> r.V <- result
                    | ValueNone ->
                        if spine.Count > boundary then push (FinishValues(sc,boundary))
                        suspend (lowerCall r sc fn args)
                        running <- false
                | _ ->
                    match leaf sc x with
                    | ValueSome v -> r.V <- v
                    | ValueNone ->
                        if spine.Count > boundary then push (FinishValues(sc,boundary))
                        let steps =
                            match x with
                            | AST.EAssign(a,b) -> lowerAssignment r sc a b
                            | AST.ECompoundAssign(op,a,b) -> lowerCompound r sc a (compoundToBinary op) b
                            | AST.EObject props when props |> List.exists (fun (k,_) -> not (isLiteralMember k)) -> lowerObject r sc props
                            | AST.EObject props -> lowerMembers r sc props
                            | _ -> lowerComplexValue r sc x
                        suspend steps
                        running <- false
            | ValueNone when spine.Count = boundary -> running <- false
            | ValueNone ->
                match spine.Pop() with
                | AST.EBinary(op,_,b) as parent ->
                    match b with
                    | AST.ENumber n -> r.V <- JIR.EBinary(op,r.V,JIR.ELiteral(JIR.LNumber n))
                    | _ ->
                        match leaf sc b with
                        | ValueSome right -> r.V <- JIR.EBinary(op,r.V,right)
                        | ValueNone ->
                            let depth = spine.Count + 1
                            let mutable saved = Unchecked.defaultof<struct(int * JIR.Expr)>
                            if lefts.TryPeek(&saved) && (let struct(d,_) = saved in d = depth) then
                                let struct(_,left) = lefts.Pop()
                                r.V <- JIR.EBinary(op,left,r.V)
                            else
                                spine.Push parent
                                lefts.Push(struct(depth,r.V))
                                current <- ValueSome b
                | AST.EUnary(op,_) -> r.V <- JIR.EUnary(op,r.V)
                | AST.EProperty(_,n) -> r.V <- JIR.ERead(r.V,JIR.Named n,false)
                | AST.EIndex(_,AST.EPrivateSymbol i) -> r.V <- privateRead sc r.V i
                | _ -> invalidOp "expected operand parent"
    let pushPositioned sc (stmt: AST.Stmt) =
        match AST.StatementPositions.tryFind stmt with
        | null -> ()
        | position -> push (FinishPosition position)
        push (Statement(sc,stmt))
    push initial
    while work.Count <> 0 do
        match work.Pop() with
        | Resume f as frame ->
            if f.MoveNext() then
                push frame
                push f.Current
            else f.Dispose()
        | CollectValues(sc,items) ->
            if List.isEmpty items then r.Values <- []
            else collect sc items (ResizeArray<JIR.Expr>())
        | ContinueValues(sc,items,buffer) ->
            buffer.Add r.V
            collect sc items buffer
        | FinishValues(sc,boundary) -> values sc boundary ValueNone
        | Named(sc,n,x) -> push (FinishName n); values sc spine.Count (ValueSome x)
        | FinishName n -> r.V <- inferredName n r.V
        | FinishVarAssignment(sc,name,bound) ->
            r.V <- tdzWrite sc name bound (inferredName name r.V)
        | FinishTdzAssignment name -> r.V <- JIR.ESequence [r.V; tdzError name]
        | FinishSequence -> r.V <- JIR.ESequence r.Values
        | FinishArray -> r.V <- JIR.EArray r.Values
        | FinishBuiltinCall name -> r.V <- JIR.EBuiltinCall(name,r.Values)
        | FinishReturn -> r.S <- JIR.SReturn(Some r.V)
        | FinishThrow -> r.S <- JIR.SThrow r.V
        | FinishBlock -> r.S <- JIR.SBlock r.Body
        | FinishFunctionDecl name -> r.S <- JIR.SFunctionDecl(name,r.Fn)
        | FinishBlockFunctionDecl name ->
            r.S <- JIR.SVarDecl [{ Name = name; Kind = JIR.BindingKind.Let; Value = Some (JIR.EFunction r.Fn) }]
        | FinishExportDefault -> r.S <- JIR.SExportDefault r.V
        | FinishDeclaration(name,kind,infer,pending,dynamic) ->
            pending.Remove name |> ignore
            let value = match infer with ValueSome n -> inferredName n r.V | ValueNone -> r.V
            // A Dynamic binding is declared at the start of its block (Holes).
            r.S <-
                if dynamic then JIR.SExpr(JIR.EAssign(JIR.EVar name, value))
                else JIR.SVarDecl [{ Name=name; Kind=kind; Value=Some value }]
        | FinishExpressionStatement -> r.S <- JIR.SExpr r.V
        | Statements(sc,body) ->
            let holes = sc.Holes.Value
            if not holes.IsEmpty then sc.Holes.Value <- []
            match body with
            | [] -> r.Body <- []
            | [stmt] when holes.IsEmpty && (transparentChildren false stmt).IsNone ->
                push FinishSingleton
                pushPositioned sc stmt
            | _ ->
                let cursor = StmtCursor(body, declarations=false)
                let lowered = ResizeArray<JIR.Stmt>()
                for name in holes do lowered.Add(holeDecl name)
                match cursor.Next() with
                | ValueSome next ->
                    push (ContinueStatements(sc,cursor,lowered))
                    pushPositioned sc next
                | ValueNone -> r.Body <- []
        | FinishSingleton -> r.Body <- [r.S]
        | ContinueStatements(sc,cursor,lowered) ->
            lowered.Add r.S
            match cursor.Next() with
            | ValueSome next ->
                push (ContinueStatements(sc,cursor,lowered))
                pushPositioned sc next
            | ValueNone -> r.Body <- List.ofSeq lowered
        | FinishPosition position -> AST.StatementPositions.record r.S position
        | Statement(sc,AST.SBlock body) ->
            push FinishBlock
            push (Statements(blockScope body None sc, hoistBlockFunctions sc.IsStrict body))
        | Statement(sc,AST.SSeq body) ->
            push FinishBlock
            push (Statements(sc,body))
        | Statement(sc,((AST.SFunction(n,p,b) | AST.SAsyncFunction(n,p,b) | AST.SGeneratorFunction(n,p,b) | AST.SAsyncGeneratorFunction(n,p,b)) as stmt)) ->
            let kind =
                match stmt with
                | AST.SFunction _ -> JIR.FuncKind.Ordinary
                | AST.SAsyncFunction _ -> JIR.FuncKind.Async
                | AST.SAsyncGeneratorFunction _ -> JIR.FuncKind.AsyncGenerator
                | _ -> JIR.FuncKind.Generator
            match Map.tryFind n sc.Lexical with
            | Some renamed when Set.contains renamed sc.BlockFunctions ->
                push (FinishBlockFunctionDecl renamed)
            | _ ->
                push (FinishFunctionDecl n)
            push (Function(sc,kind,false,Some n,None,p,b))
        | Statement(_,AST.SReturn None) -> r.S <- JIR.SReturn None
        | Statement(sc,AST.SReturn(Some x)) ->
            push FinishReturn
            values sc spine.Count (ValueSome x)
        | Statement(_,AST.SUseStrict) -> r.S <- JIR.SExpr(JIR.ELiteral(JIR.LString "use strict"))
        | Statement(sc,AST.SDeferredBody span) ->
            // A dynamic lookup can see enclosing declarations that never occur
            // as identifier tokens. Save the two exact name sets (script globals
            // are implicit for eval), not the ASTs used to compute those sets.
            let bound, references =
                if span.HasDirectEval then
                    let visible = realizeBoundNames false sc.Bound
                    let eval = realizeBoundNames true sc.Bound
                    let snapshot =
                        { Parent=None; Parameters=[]; Additional=[]; FunctionBody=None
                          KnownFunctionNames=ValueNone; Cached=ValueSome visible
                          EvalCached=ValueSome eval; GlobalScript=false }
                    let locals = Set.union (Set.ofList span.VarNames) (Set.ofList span.LexicalNames)
                    let outward = Set.union (Set.ofList span.References) (Set.difference eval locals)
                    Some snapshot, Set.toList outward
                else None, span.References
            let refs =
                let names = if Map.isEmpty sc.Lexical then references else List.map (bindName sc) references
                match span.UsesThis, sc.ThisAlias with
                | true, Some alias -> alias :: names
                | _ -> names
            let saved = { sc with Bound=bound; Synthetics=ResizeArray(); Pending=System.Collections.Generic.HashSet<string>(); FunctionId=obj(); CaseKey=null; Holes=ref []; InLoop=false; PerIteration=Set.empty }
            let body = lazy (
                let stmts = Parser.parseDeferredBody span
                // Rebuilding class syntax can introduce hidden home-object
                // and private slots that have no declaration token in source.
                let newBindings =
                    syntheticNamesInStmtList stmts
                    |> List.filter (fun name -> not (List.contains name span.LexicalNames))
                let concreteScope = withLexicalBindings newBindings saved |> markPending stmts
                let lowered = (runLowering (Statements(concreteScope,stmts))).Body
                prependSyntheticVarDecls saved.Synthetics lowered)
            r.S <- JIR.SDeferredBody(refs,body)
        | Statement(_,AST.SBreak n) -> r.S <- JIR.SBreak n
        | Statement(_,AST.SContinue n) -> r.S <- JIR.SContinue n
        | Statement(sc,AST.SThrow x) ->
            push FinishThrow
            values sc spine.Count (ValueSome x)
        | Statement(_,AST.SEmpty) | Statement(_,AST.SImport _)
        | Statement(_,AST.SExport(AST.ExportFrom _)) | Statement(_,AST.SExport(AST.ExportAllFrom _)) ->
            r.S <- JIR.SBlock []
        | Statement(_,AST.SExport(AST.ExportNames names)) -> r.S <- JIR.SExportNamed(List.map snd names)
        | Statement(sc,AST.SExport(AST.ExportDecl decl)) -> push (Statement(sc,decl))
        | Statement(sc,AST.SExportDefault x) ->
            push FinishExportDefault
            push (Named(sc,"default",x))
        | Function(sc,k,arrow,n,self,ps,b) -> suspend (lowerFunction r sc k arrow n self ps b)
        | Statement(sc,((AST.SVar(n,init) | AST.SLet(n,init)) as stmt)) ->
            let kind,name =
                match stmt with
                | AST.SVar _ -> JIR.BindingKind.Var,n
                | _ -> JIR.BindingKind.Let,bindName sc n
            match init with
            | Some x ->
                push (FinishDeclaration(name,kind,ValueSome n,sc.Pending,sc.Dynamic.ContainsKey name))
                values sc spine.Count (ValueSome x)
            | None ->
                sc.Pending.Remove name |> ignore
                r.S <-
                    if sc.Dynamic.ContainsKey name then JIR.SExpr(JIR.EAssign(JIR.EVar name, JIR.ELiteral JIR.LUndefined))
                    else JIR.SVarDecl [{ Name=name; Kind=kind; Value=None }]
        | Statement(sc,AST.SConst(n,x)) ->
            push (FinishDeclaration(bindName sc n,JIR.BindingKind.Const,ValueSome n,sc.Pending,sc.Dynamic.ContainsKey(bindName sc n)))
            values sc spine.Count (ValueSome x)
        | Statement(sc,AST.SSyntheticDecl(n,x)) ->
            push (FinishDeclaration(bindName sc n,JIR.BindingKind.Let,ValueNone,sc.Pending,false))
            values sc spine.Count (ValueSome x)
        | Statement(sc,AST.SExpr x) ->
            push FinishExpressionStatement
            values sc spine.Count (ValueSome x)
        | Statement(sc,s) -> suspend (lowerStatement r sc s)
        | Value(sc,x) -> values sc spine.Count (ValueSome x)
    r

let compileProgram (program: AST.Program) : JIR.Program =
    let ids = Identities()
    let sourceType = AST.classifySource program
    let thisAlias =
        if bodyNeedsArrowThisCapture program then Some(ids.Synthetic "arrowThis")
        else None
    let syntheticVars = ResizeArray<string>()
    let syntheticNames = syntheticNamesInStmtList program
    let topScope =
        {
            Bound =
                let root = boundChild None [] [] (Some program) ValueNone
                if sourceType = AST.SourceType.Script then
                    // Global bindings are already available to eval. Do not
                    // manufacture a getter and setter per page-level name.
                    root |> Option.map (fun n -> {n with GlobalScript=true; EvalCached=ValueSome Set.empty})
                else root
            Lexical = Map.empty
            ThisAlias = thisAlias
            InArrow = false
            IsStrict = sourceType = AST.SourceType.Module || hasUseStrict program
            Ids = ids
            Synthetics = syntheticVars
            Pending = System.Collections.Generic.HashSet<string>()
            Dynamic = System.Collections.Concurrent.ConcurrentDictionary<string, struct(obj * obj)>()
            FunctionId = obj()
            CaseKey = null
            Holes = ref []
            BlockFunctions = Set.empty
            InLoop = false
            PerIteration = Set.empty
        }
        // Script lexical declarations live in the global declarative
        // environment, so their source names must survive lowering. Module and
        // nested lexical scopes retain their independent renamed bindings.
        |> fun scope ->
            match sourceType with
            | AST.SourceType.Script -> withLexicalBindings syntheticNames scope
            | AST.SourceType.Module -> withLexicalBindings (lexicalNamesInStmtList program) scope
    let loweredBody = (runLowering (Statements(topScope,program))).Body
    let loweredBody =
        match thisAlias with
        | Some alias ->
            JIR.SVarDecl [{ Name = alias; Kind = JIR.BindingKind.Var; Value = Some JIR.EThis }] :: loweredBody
        | None -> loweredBody
        |> prependSyntheticVarDecls syntheticVars
    {
        Kind =
            match sourceType with
            | AST.SourceType.Script -> JIR.ProgramKind.Script
            | AST.SourceType.Module -> JIR.ProgramKind.Module
        IsStrict = topScope.IsStrict
        ScriptLexicalDecls =
            match sourceType with
            | AST.SourceType.Script -> scriptLexicalDecls program
            | AST.SourceType.Module -> []
        SyntheticLocals =
            [ yield! syntheticNames |> Seq.map (bindName topScope)
              yield! syntheticVars
              match thisAlias with
              | Some name -> yield name
              | None -> () ]
        Body = loweredBody
    }
