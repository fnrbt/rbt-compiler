/// JavaScript parser (recursive descent with factored patterns)
module Js.Lang.Parser

open Js.Lang.Ast
open Js.Lang.Lexer
open System.Diagnostics

type ParserState = {
    Tokens: TokenInfo array
    mutable Pos: int
    /// Original input for regex re-lexing
    OriginalInput: string
    /// Id of the input in the function-source registry (FuncTable.registerSource);
    /// -1 until the first function of the script is parsed.
    mutable SourceId: int
    mutable ModuleUrl: string voption
    mutable UsesImportMeta: bool
    /// Lazily computed matching ')' token index for each '(' token; -1 if unmatched.
    mutable MatchingParens: int array
    /// Token positions that may synthesize an `arguments` reference, built on demand.
    mutable ArgumentsTokens: int array
}

/// A typed parser computation whose continuation is resumed by the iterative
/// driver. No grammar production needs a managed call frame while it waits for
/// a child production; token-state mutations happen only when resumed.
[<Struct>]
type private ParseAction =
    | ResumeParse of (unit -> ParseAction)
    | FinishParse

[<Struct>]
type private Parse<'T> =
    | Completed of value: 'T
    // A deferred producer returns a driver action without invoking its continuation.
    | Deferred of resume: (('T -> ParseAction) -> ParseAction)
    // A bound producer can contain another producer; starting it needs a driver step.
    | Suspended of resume: (('T -> ParseAction) -> ParseAction)

let private resumeNext (next: 'T -> Parse<'U>) (continuation: 'U -> ParseAction) value =
    ResumeParse(fun () ->
        match next value with
        | Completed result -> continuation result
        | Deferred resume | Suspended resume -> resume continuation)

type private ParseBuilder() =
    member _.Return(value: 'T) : Parse<'T> = Completed value

    member _.ReturnFrom(task: Parse<'T>) = task

    member _.Bind(task: Parse<'T>, next: 'T -> Parse<'U>) : Parse<'U> =
        match task with
        | Completed value -> next value
        | Deferred start ->
            Suspended(fun continuation -> start (resumeNext next continuation))
        | Suspended resume ->
            Suspended(fun continuation ->
                ResumeParse(fun () -> resume (resumeNext next continuation)))

    member _.Delay(next: unit -> Parse<'T>) : Parse<'T> =
        Deferred(fun continuation ->
            ResumeParse(fun () ->
                match next() with
                | Completed value -> continuation value
                | Deferred resume | Suspended resume -> resume continuation))

    member this.Zero() = this.Return()
    member this.Combine(first: Parse<unit>, second: Parse<'T>) =
        this.Bind(first, fun () -> second)

    member _.While(guard: unit -> bool, body: Parse<unit>) : Parse<unit> =
        Deferred(fun continuation ->
            let rec step () =
                if guard() then
                    match body with
                    | Completed () -> ResumeParse step
                    | Deferred resume -> resume continueLoop
                    | Suspended resume -> ResumeParse(fun () -> resume continueLoop)
                else continuation ()
            and continueLoop () = ResumeParse step
            ResumeParse step)

    member _.For(items: seq<'T>, body: 'T -> Parse<unit>) : Parse<unit> =
        Deferred(fun continuation ->
            let cursor = items.GetEnumerator()
            let rec step () =
                if cursor.MoveNext() then
                    match body cursor.Current with
                    | Completed () -> ResumeParse step
                    | Deferred resume -> resume continueLoop
                    | Suspended resume -> ResumeParse(fun () -> resume continueLoop)
                else
                    cursor.Dispose()
                    continuation ()
            and continueLoop () = ResumeParse step
            ResumeParse step)

let private parseTask = ParseBuilder()

let private parseRun (task: Parse<'T>) : 'T =
    match task with
    | Completed value -> value
    | Deferred resume | Suspended resume ->
        let mutable value = Unchecked.defaultof<'T>
        let mutable finished = false
        let mutable action = resume (fun result ->
            value <- result
            FinishParse)
        while not finished do
            match action with
            | ResumeParse next -> action <- next()
            | FinishParse -> finished <- true
        value

// Only grammar production entries use this builder. Delayed loop and combine
// bodies must remain deferred until their guards and predecessors have run.
// Below the fixed depth, completing a production here avoids continuation
// chains for its parent; at the bound the ordinary iterative driver takes over.
[<Literal>]
let private maxProductionDepth = 16

[<AbstractClass; Sealed>]
type private ProductionDepth =
    [<System.ThreadStatic; DefaultValue>]
    static val mutable private depth: int
    static member Depth
        with get () = ProductionDepth.depth
        and set value = ProductionDepth.depth <- value

type private ProductionBuilder() =
    inherit ParseBuilder()
    member _.Run(task: Parse<'T>) : Parse<'T> =
        if ProductionDepth.Depth >= maxProductionDepth then task
        else
            ProductionDepth.Depth <- ProductionDepth.Depth + 1
            try Completed(parseRun task)
            finally ProductionDepth.Depth <- ProductionDepth.Depth - 1

let private parseProduction = ProductionBuilder()

let create (tokens: TokenInfo list) =
    { Tokens = Array.ofList tokens; Pos = 0; OriginalInput = ""; SourceId = -1
      ModuleUrl = ValueNone; UsesImportMeta = false; MatchingParens = null; ArgumentsTokens = null }

let createWithInputArray (tokens: TokenInfo array) (input: string) =
    { Tokens = tokens; Pos = 0; OriginalInput = input; SourceId = -1
      ModuleUrl = ValueNone; UsesImportMeta = false; MatchingParens = null; ArgumentsTokens = null }

/// The arrow probe only needs the close of its opening parenthesis. Cache all
/// pairs on first use so a run of nested groups never rescans the same prefix.
/// Match the original probe's token-level parentheses (including those inside
/// defaults); parameter grammar still validates brackets, braces, and contents.
let private matchingParen state opening =
    if isNull state.MatchingParens then
        let matches = Array.create state.Tokens.Length -1
        let opens = System.Collections.Generic.Stack<int>()
        for i = 0 to state.Tokens.Length - 1 do
            match state.Tokens.[i].Token with
            | TLParen -> opens.Push i
            | TRParen when opens.Count > 0 -> matches.[opens.Pop()] <- i
            | _ -> ()
        state.MatchingParens <- matches
    state.MatchingParens.[opening]

/// A negative token witness avoids traversing a function AST. Include string
/// keys because the parser also turns shorthand string keys into EVar nodes.
/// The index is shared by overlapping nested functions and defaults.
let private mayUseArguments state start =
    if isNull state.ArgumentsTokens then
        let positions = ResizeArray<int>()
        for i = 0 to state.Tokens.Length - 1 do
            match state.Tokens.[i].Token with
            | TIdent "arguments" | TString "arguments" -> positions.Add i
            | _ -> ()
        state.ArgumentsTokens <- positions.ToArray()
    let positions = state.ArgumentsTokens
    let mutable index = System.Array.BinarySearch(positions, start)
    if index < 0 then index <- ~~~index
    index < positions.Length && positions.[index] < state.Pos

[<AbstractClass; Sealed>]
type private ParserThreadState =
    [<System.ThreadStatic; DefaultValue>]
    static val mutable private destructTmpCounter: int
    [<System.ThreadStatic; DefaultValue>]
    static val mutable private forOfTmpCounter: int
    [<System.ThreadStatic; DefaultValue>]
    static val mutable private optionalChainCounter: int
    [<System.ThreadStatic; DefaultValue>]
    static val mutable private privateScopeCounter: int
    /// Maps private field name -> unique int ID for the current class being parsed.
    [<System.ThreadStatic; DefaultValue>]
    static val mutable private privateSymbolMap: Map<string, int>
    /// Stack of private symbol maps for nested classes.
    [<System.ThreadStatic; DefaultValue>]
    static val mutable private privateSymbolStack: Map<string, int> list

    static member DestructTmpCounter
        with get () = ParserThreadState.destructTmpCounter
        and set value = ParserThreadState.destructTmpCounter <- value

    static member ForOfTmpCounter
        with get () = ParserThreadState.forOfTmpCounter
        and set value = ParserThreadState.forOfTmpCounter <- value

    static member OptionalChainCounter
        with get () = ParserThreadState.optionalChainCounter
        and set value = ParserThreadState.optionalChainCounter <- value

    static member PrivateScopeCounter
        with get () = ParserThreadState.privateScopeCounter
        and set value = ParserThreadState.privateScopeCounter <- value

    static member PrivateSymbolMap
        with get () = ParserThreadState.privateSymbolMap
        and set value = ParserThreadState.privateSymbolMap <- value

    static member PrivateSymbolStack
        with get () = ParserThreadState.privateSymbolStack
        and set value = ParserThreadState.privateSymbolStack <- value

let resetParserState () =
    ParserThreadState.DestructTmpCounter <- 0
    ParserThreadState.ForOfTmpCounter <- 0
    ParserThreadState.OptionalChainCounter <- 0
    ParserThreadState.PrivateScopeCounter <- 0
    ParserThreadState.PrivateSymbolMap <- Map.empty
    ParserThreadState.PrivateSymbolStack <- []

let private getOrCreatePrivateSymbol (name: string) : int =
    match Map.tryFind name ParserThreadState.PrivateSymbolMap with
    | Some id -> id
    | None ->
        ParserThreadState.PrivateScopeCounter <- ParserThreadState.PrivateScopeCounter + 1
        ParserThreadState.PrivateSymbolMap <- Map.add name ParserThreadState.PrivateScopeCounter ParserThreadState.PrivateSymbolMap
        ParserThreadState.PrivateScopeCounter

let private resolvePrivateIdent (name: string) : Expr =
    match Map.tryFind name ParserThreadState.PrivateSymbolMap with
    | Some id -> EPrivateSymbol id
    | None ->
        // Check outer class scopes without consuming the managed stack.
        let mutable scopes = ParserThreadState.PrivateSymbolStack
        let mutable result = None
        while result.IsNone && not scopes.IsEmpty do
            match scopes with
            | m :: rest ->
                result <- Map.tryFind name m
                scopes <- rest
            | [] -> ()
        match result with
        | Some id -> EPrivateSymbol id
        | None -> failwithf "Private field #%s used outside of class body" name

let private atEnd state =
    state.Pos >= state.Tokens.Length || state.Tokens.[state.Pos].Token = TEof

let private peek state =
    if state.Pos >= state.Tokens.Length then TEof
    else state.Tokens.[state.Pos].Token

let private currentTokenInfo state =
    if state.Tokens.Length = 0 then
        { Token = TEof; Line = 1; Column = 1; Offset = 0; EndOffset = 0 }
    else
        let index =
            if state.Pos < state.Tokens.Length then state.Pos
            else state.Tokens.Length - 1
        state.Tokens.[index]

let private failAt state message =
    let info = currentTokenInfo state
    failwithf "%s at line %d, column %d near %A" message info.Line info.Column info.Token

let private advance state =
    let tok = peek state
    state.Pos <- state.Pos + 1
    tok

let private check state tok = peek state = tok

/// Function metadata travels from the parser to the lowering as directive-like
/// statements at the top level of the function body (Ast.FunctionInfo): the formal
/// parameter count (`length`) and the source span (Function.prototype.toString).
/// `startTok` is the index of the function's first token; the span ends with the
/// token consumed last.
let private withFunctionSpan state (startTok: int) (body: Stmt list) : Stmt list =
    if state.OriginalInput.Length = 0 || startTok < 0 || startTok >= state.Tokens.Length || state.Pos <= startTok then body
    else
        if state.SourceId < 0 then state.SourceId <- Js.Runtime.FuncTable.registerSource state.OriginalInput
        let startOffset = state.Tokens.[startTok].Offset
        let endOffset = state.Tokens.[min (state.Pos - 1) (state.Tokens.Length - 1)].EndOffset
        FunctionInfo.spanStmt state.SourceId startOffset endOffset :: body

let private checkAt state offset tok =
    let index = state.Pos + offset
    index < state.Tokens.Length && state.Tokens.[index].Token = tok

let private matchTok state tok =
    if check state tok then
        advance state |> ignore
        true
    else false

let private expect state tok =
    if not (matchTok state tok) then
        failAt state (sprintf "Expected %A but got %A" tok (peek state))

/// Try to consume a token as an identifier name (including contextual keywords).
/// Returns Some name if the current token can be an identifier, None otherwise.
let private tryConsumeIdent state =
    match peek state with
    | TIdent n -> advance state |> ignore; Some n
    | TFrom -> advance state |> ignore; Some "from"
    | TAs -> advance state |> ignore; Some "as"
    | TOf -> advance state |> ignore; Some "of"
    | TStatic -> advance state |> ignore; Some "static"
    // undefined/NaN/Infinity are not reserved words in JS, allow as identifiers
    | TUndefined -> advance state |> ignore; Some "undefined"
    // Contextual keywords usable as identifiers
    | TAsync -> advance state |> ignore; Some "async"
    | TAwait -> advance state |> ignore; Some "await"
    // NOTE: "get" and "set" are not keywords, they lex as TIdent "get"/"set", covered above
    | TLet -> advance state |> ignore; Some "let"
    | TYield -> advance state |> ignore; Some "yield"
    | _ -> None

/// Consume any token as an identifier name for import/export specifiers.
/// In ES modules, any keyword can appear as a binding name in specifiers
/// (e.g., `export { as as patchProp }`, `import { delete as del } from "..."`).
let private consumeSpecifierName state =
    match peek state with
    | TIdent n -> advance state |> ignore; n
    | TDefault -> advance state |> ignore; "default"
    | TFrom -> advance state |> ignore; "from"
    | TAs -> advance state |> ignore; "as"
    | TOf -> advance state |> ignore; "of"
    | TVar -> advance state |> ignore; "var"
    | TLet -> advance state |> ignore; "let"
    | TConst -> advance state |> ignore; "const"
    | TFunction -> advance state |> ignore; "function"
    | TReturn -> advance state |> ignore; "return"
    | TIf -> advance state |> ignore; "if"
    | TElse -> advance state |> ignore; "else"
    | TWhile -> advance state |> ignore; "while"
    | TFor -> advance state |> ignore; "for"
    | TDo -> advance state |> ignore; "do"
    | TIn -> advance state |> ignore; "in"
    | TSwitch -> advance state |> ignore; "switch"
    | TCase -> advance state |> ignore; "case"
    | TFinally -> advance state |> ignore; "finally"
    | TTrue -> advance state |> ignore; "true"
    | TFalse -> advance state |> ignore; "false"
    | TNull -> advance state |> ignore; "null"
    | TUndefined -> advance state |> ignore; "undefined"
    | TNew -> advance state |> ignore; "new"
    | TThis -> advance state |> ignore; "this"
    | TTypeOf -> advance state |> ignore; "typeof"
    | TVoid -> advance state |> ignore; "void"
    | TBreak -> advance state |> ignore; "break"
    | TContinue -> advance state |> ignore; "continue"
    | TThrow -> advance state |> ignore; "throw"
    | TTry -> advance state |> ignore; "try"
    | TCatch -> advance state |> ignore; "catch"
    | TAsync -> advance state |> ignore; "async"
    | TAwait -> advance state |> ignore; "await"
    | TYield -> advance state |> ignore; "yield"
    | TClass -> advance state |> ignore; "class"
    | TExtends -> advance state |> ignore; "extends"
    | TSuper -> advance state |> ignore; "super"
    | TStatic -> advance state |> ignore; "static"
    | TInstanceOf -> advance state |> ignore; "instanceof"
    | TDelete -> advance state |> ignore; "delete"
    | TImport -> advance state |> ignore; "import"
    | TExport -> advance state |> ignore; "export"
    | tok -> failwithf "Expected identifier in specifier, got %A" tok

// ============================================================================
// Combinators
// ============================================================================

/// Precedence is explicit so a single iterative pass handles all binary
/// operators. Higher numbers bind more tightly; each tier associates left.
let private tryBinaryOp = function
    | TStar -> Some(Mul, 10)
    | TSlash -> Some(Div, 10)
    | TPercent -> Some(Mod, 10)
    | TPlus -> Some(Add, 9)
    | TMinus -> Some(Sub, 9)
    | TLeftShift -> Some(Shl, 8)
    | TRightShift -> Some(Shr, 8)
    | TUnsignedRightShift -> Some(UShr, 8)
    | TLt -> Some(Lt, 7)
    | TGt -> Some(Gt, 7)
    | TLe -> Some(Le, 7)
    | TGe -> Some(Ge, 7)
    | TIn -> Some(In, 7)
    | TInstanceOf -> Some(InstanceOf, 7)
    | TEq -> Some(Eq, 6)
    | TNe -> Some(Ne, 6)
    | TStrictEq -> Some(StrictEq, 6)
    | TStrictNe -> Some(StrictNe, 6)
    | TBitAnd -> Some(BitAnd, 5)
    | TBitXor -> Some(BitXor, 4)
    | TBitOr -> Some(BitOr, 3)
    | TAnd -> Some(And, 2)
    | TOr -> Some(Or, 1)
    | TQuestionQuestion -> Some(NullCoalesce, 0)
    | _ -> None

let private tryCompoundOp = function
    | TPlusAssign -> Some AddAssign
    | TMinusAssign -> Some SubAssign
    | TStarAssign -> Some MulAssign
    | TSlashAssign -> Some DivAssign
    | TPercentAssign -> Some ModAssign
    | TStarStarAssign -> Some ExpAssign
    | TBitAndAssign -> Some BitAndAssign
    | TBitOrAssign -> Some BitOrAssign
    | TBitXorAssign -> Some BitXorAssign
    | TLeftShiftAssign -> Some ShlAssign
    | TRightShiftAssign -> Some ShrAssign
    | TUnsignedRightShiftAssign -> Some UShrAssign
    | TAndAssign -> Some AndAssign
    | TOrAssign -> Some OrAssign
    | TQuestionQuestionAssign -> Some NullCoalesceAssign
    | _ -> None

let private sepByUntilParse state stop sep parseItem = parseTask {
    let items = ResizeArray()
    while not (check state stop) && not (atEnd state) do
        let! item = parseItem state
        items.Add item
        if not (check state stop) then expect state sep
    return List.ofSeq items
}

let private manyUntilParse state stop parseItem = parseTask {
    let items = ResizeArray()
    while not (check state stop) && not (atEnd state) do
        let! item = parseItem state
        items.Add item
    return List.ofSeq items
}

let private bracketedParse state open' close parser = parseTask {
    expect state open'
    let! result = parser state
    expect state close
    return result
}

// ============================================================================
// Expression parsing
// ============================================================================

/// Array destructuring reads its elements through the iteration protocol:
/// `iter_take(source, count)` is the builtin (reached by address, not through a
/// binding page code can replace) that turns the source into something the pattern
/// can index - see ForOfRuntime `iterTake`. `count` is the number of element
/// positions, -1 for a pattern ending in a rest element.
let private iterTakeExpr (source: Expr) (count: int) : Expr =
    EBuiltinCall("iter_take", [source; ENumber(float count)])

/// A call of an engine intrinsic (Ast.Intrinsic): reached through a runtime-context
/// slot, not through any binding or property the page can see or replace.
let private intrinsicCall (intrinsic: Intrinsic) (args: Expr list) : Expr =
    ECall(EIntrinsic intrinsic, args)

// Parser-generated initializers must not hide "use strict" or other directives.
let private afterDirectives initializers body =
    let mutable rest = body
    let directives = ResizeArray<Stmt>()
    let mutable inPrefix = true
    while inPrefix do
        match rest with
        | (SExpr(EString _) as directive) :: tail ->
            directives.Add directive
            rest <- tail
        | _ -> inPrefix <- false
    List.ofSeq directives @ initializers @ rest

/// `fn` called with an explicit `this` - what `fn.call(thisArg, ...args)` means when
/// nobody has touched `Function.prototype.call` or given `fn` a `call` of its own.
let private callWithThis (fn: Expr) (thisArg: Expr) (args: Expr list) : Expr =
    ECall(EIntrinsic CallWithThis, fn :: thisArg :: args)

/// [[GetPrototypeOf]] of an object, by builtin address (the code behind
/// `Object.getPrototypeOf`).
let private prototypeOfExpr (obj: Expr) : Expr =
    EBuiltinCall("js_object_get_prototype_static", [obj])

/// CopyDataProperties(target, source) by builtin address (the code behind
/// `Object.assign`); evaluates to `target`.
let private copyPropertiesExpr (target: Expr) (source: Expr) : Expr =
    EBuiltinCall("js_object_assign", [target; source])

/// Names of compiler temporaries start with a character no identifier can contain,
/// so nothing in the source text can name (or collide with) one.
let private syntheticName (prefix: string) (n: int) : string =
    "%" + prefix + string n

/// Parser-time AST queries share an explicit expression/statement work stack.
type private AstQuery = ArgumentsQuery | AwaitQuery
type private AstNode = ExprNode of Expr | StmtNode of Stmt
type private AstQueryFrame =
    | QueryExpr of Expr
    | QueryStmt of Stmt
    | QueryExprs of Expr list
    | QueryStmts of Stmt list
    | QueryProps of (PropKey * Expr) list
    | QueryCases of SwitchCase list
type private UnaryPrefix = PrefixOp of UnaryOp | PrefixAwait

type private DestructAssignTask =
    | AssignTarget of Expr * Expr
    | AssignObject of Expr * (PropKey * Expr) list * string list
    | DeleteExtracted of string * string

type private DestructPatternFrame = {
    Source: Expr
    IsArray: bool
    mutable Index: int
    mutable HasRest: bool
    Keys: ResizeArray<string>
    mutable Nested: (string * Expr * int) option
}

let private astContains query (root: AstQueryFrame) =
    let pending = System.Collections.Generic.Stack<AstQueryFrame>()
    let pushExpr e = pending.Push(QueryExpr e)
    let pushStmt s = pending.Push(QueryStmt s)
    let pushExprs xs = if not (List.isEmpty xs) then pending.Push(QueryExprs xs)
    let pushStmts xs = if not (List.isEmpty xs) then pending.Push(QueryStmts xs)
    pending.Push(root)
    let mutable found = false
    while pending.Count > 0 && not found do
        match pending.Pop() with
        | QueryExprs (head :: tail) ->
            if not tail.IsEmpty then pending.Push(QueryExprs tail)
            pushExpr head
        | QueryStmts (head :: tail) ->
            if not tail.IsEmpty then pending.Push(QueryStmts tail)
            pushStmt head
        | QueryProps ((key, value) :: tail) ->
            if not tail.IsEmpty then pending.Push(QueryProps tail)
            pushExpr value
            match key with PropExpr e -> pushExpr e | _ -> ()
        | QueryCases (c :: tail) ->
            if not tail.IsEmpty then pending.Push(QueryCases tail)
            pushStmts c.Body
            Option.iter pushExpr c.Test
        | QueryExprs [] | QueryStmts [] | QueryProps [] | QueryCases [] -> ()
        | QueryExpr expr ->
            match expr with
            | EVar "arguments" when query = ArgumentsQuery -> found <- true
            | EAwait _ when query = AwaitQuery -> found <- true
            | EBinary(_, a, b) | EIndex(a, b) | EAssign(a, b) | ECompoundAssign(_, a, b) ->
                pushExpr b; pushExpr a
            | EUnary(_, e) | EProperty(e, _) | EAwait e | EYield e | EYieldStar e | ESpread e ->
                pushExpr e
            | ECall(fn, args) | ENew(fn, args) ->
                pushExprs args; pushExpr fn
            | EObject props -> pending.Push(QueryProps props)
            | EArray items | EComma items | EBuiltinCall(_, items) | ETemplateLiteral(_, items) ->
                pushExprs items
            | ETernary(cond, yes, no) ->
                pushExpr no; pushExpr yes; pushExpr cond
            | EArrowFunction(parameters, body) ->
                if query = AwaitQuery || not (List.exists (fun p -> p = "arguments" || p = "...arguments") parameters) then
                    pushStmts body
            | EAsyncArrowFunction(parameters, body) when query = ArgumentsQuery ->
                if not (List.exists (fun p -> p = "arguments" || p = "...arguments") parameters) then
                    pushStmts body
            | _ -> ()
        | QueryStmt stmt ->
            match stmt with
            | SVar(name, value) | SLet(name, value) ->
                if query = AwaitQuery || name <> "arguments" then Option.iter pushExpr value
            | SConst(name, value) | SSyntheticDecl(name, value) ->
                if query = AwaitQuery || name <> "arguments" then pushExpr value
            | SExpr e | SThrow e | SExportDefault e -> pushExpr e
            | SReturn value -> Option.iter pushExpr value
            | SBlock stmts | SSeq stmts -> pushStmts stmts
            | SWith(e, stmts) -> pushStmts stmts; pushExpr e
            | SIf(cond, yes, no) -> Option.iter pushStmt no; pushStmt yes; pushExpr cond
            | SWhile(cond, body) -> pushStmt body; pushExpr cond
            | SDoWhile(body, cond) -> pushExpr cond; pushStmt body
            | SFor(init, cond, step, body) ->
                pushStmt body; Option.iter pushExpr step; Option.iter pushExpr cond; Option.iter pushStmt init
            | SForIn(decl, source, body) | SForOf(decl, source, body) ->
                if query = AwaitQuery
                    || (match decl with ForVar n | ForLet n | ForConst n | ForExisting n -> n <> "arguments") then
                    pushStmt body
                pushExpr source
            | SLabel(_, inner) -> pushStmt inner
            | STry(body, exnVar, handler, cleanup) ->
                Option.iter pushStmts cleanup
                if query = AwaitQuery || exnVar <> "arguments" then pushStmts handler
                pushStmts body
            | SSwitch(expr, cases) ->
                pending.Push(QueryCases cases)
                pushExpr expr
            | SExport(ExportDecl decl) -> pushStmt decl
            | _ -> ()
    found

type private RewriteFrame =
    | VisitAst of AstNode
    | RebuildAst of AstNode * int

/// Bottom-up parser desugaring with explicit postorder frames. The rewritten
/// children stay in source order and replacement nodes are not visited again.
let private rewriteAst (rewrite: AstNode -> AstNode -> AstNode) includeAsyncArrow root =
    let children node =
        let e x = ExprNode x
        let s x = StmtNode x
        let es xs = List.map e xs
        let ss xs = List.map s xs
        let oe = function Some x -> [e x] | None -> []
        let os = function Some x -> [s x] | None -> []
        match node with
        | ExprNode expr ->
            match expr with
            | EBinary(_, a, b) | EIndex(a, b) | EAssign(a, b) | ECompoundAssign(_, a, b) -> [e a; e b]
            | EUnary(_, x) | EProperty(x, _) | EAwait x | EYield x | EYieldStar x | ESpread x -> [e x]
            | ECall(fn, args) | ENew(fn, args) -> e fn :: es args
            | EObject props ->
                [ for key, value in props do
                    match key with PropExpr x -> yield e x | _ -> ()
                    yield e value ]
            | EArray xs | EComma xs | EBuiltinCall(_, xs) | ETemplateLiteral(_, xs) -> es xs
            | ETernary(a, b, c) -> [e a; e b; e c]
            | EArrowFunction(_, body) -> ss body
            | EAsyncArrowFunction(_, body) when includeAsyncArrow -> ss body
            | _ -> []
        | StmtNode stmt ->
            match stmt with
            | SVar(_, x) | SLet(_, x) | SReturn x -> oe x
            | SConst(_, x) | SSyntheticDecl(_, x) | SExpr x | SThrow x | SExportDefault x -> [e x]
            | SBlock body | SSeq body -> ss body
            | SWith(x, body) -> e x :: ss body
            | SIf(x, yes, no) -> [e x; s yes] @ os no
            | SWhile(x, body) -> [e x; s body]
            | SDoWhile(body, x) -> [s body; e x]
            | SFor(init, cond, step, body) -> os init @ oe cond @ oe step @ [s body]
            | SForIn(_, x, body) | SForOf(_, x, body) -> [e x; s body]
            | SLabel(_, body) -> [s body]
            | STry(body, _, handler, cleanup) -> ss body @ ss handler @ (match cleanup with Some x -> ss x | None -> [])
            | SSwitch(x, cases) ->
                e x :: [ for c in cases do
                            match c.Test with Some test -> yield e test | None -> ()
                            yield! ss c.Body ]
            | SExport(ExportDecl decl) -> [s decl]
            | _ -> []
    let rebuild original (values: AstNode array) =
        let mutable index = 0
        let next () =
            let value = values.[index]
            index <- index + 1
            value
        let ex () = match next() with ExprNode x -> x | _ -> failwith "Expected expression"
        let st () = match next() with StmtNode x -> x | _ -> failwith "Expected statement"
        let es xs = List.map (fun _ -> ex()) xs
        let ss xs = List.map (fun _ -> st()) xs
        let oe = function Some _ -> Some(ex()) | None -> None
        let os = function Some _ -> Some(st()) | None -> None
        match original with
        | ExprNode expr ->
            let result =
                match expr with
                | EBinary(op, _, _) -> EBinary(op, ex(), ex())
                | EIndex _ -> EIndex(ex(), ex())
                | EAssign _ -> EAssign(ex(), ex())
                | ECompoundAssign(op, _, _) -> ECompoundAssign(op, ex(), ex())
                | EUnary(op, _) -> EUnary(op, ex())
                | EProperty(_, prop) -> EProperty(ex(), prop)
                | EAwait _ -> EAwait(ex())
                | EYield _ -> EYield(ex())
                | EYieldStar _ -> EYieldStar(ex())
                | ESpread _ -> ESpread(ex())
                | ECall(_, args) -> let fn = ex() in ECall(fn, es args)
                | ENew(_, args) -> let ctor = ex() in ENew(ctor, es args)
                | EObject props ->
                    EObject [ for key, _ in props do
                                let key' = match key with PropExpr _ -> PropExpr(ex()) | _ -> key
                                yield key', ex() ]
                | EArray xs -> EArray(es xs)
                | EComma xs -> EComma(es xs)
                | EBuiltinCall(name, xs) -> EBuiltinCall(name, es xs)
                | ETemplateLiteral(parts, xs) -> ETemplateLiteral(parts, es xs)
                | ETernary _ -> ETernary(ex(), ex(), ex())
                | EArrowFunction(parms, body) -> EArrowFunction(parms, ss body)
                | EAsyncArrowFunction(parms, body) when includeAsyncArrow -> EAsyncArrowFunction(parms, ss body)
                | _ -> expr
            ExprNode result
        | StmtNode stmt ->
            let result =
                match stmt with
                | SVar(name, value) -> SVar(name, oe value)
                | SLet(name, value) -> SLet(name, oe value)
                | SReturn value -> SReturn(oe value)
                | SConst(name, _) -> SConst(name, ex())
                | SSyntheticDecl(name, _) -> SSyntheticDecl(name, ex())
                | SExpr _ -> SExpr(ex())
                | SThrow _ -> SThrow(ex())
                | SExportDefault _ -> SExportDefault(ex())
                | SBlock body -> SBlock(ss body)
                | SSeq body -> SSeq(ss body)
                | SWith(_, body) -> let x = ex() in SWith(x, ss body)
                | SIf(_, _, no) -> let x = ex() in let yes = st() in SIf(x, yes, os no)
                | SWhile _ -> SWhile(ex(), st())
                | SDoWhile _ -> let body = st() in SDoWhile(body, ex())
                | SFor(init, cond, step, _) ->
                    let init' = os init
                    let cond' = oe cond
                    let step' = oe step
                    SFor(init', cond', step', st())
                | SForIn(decl, _, _) -> SForIn(decl, ex(), st())
                | SForOf(decl, _, _) -> SForOf(decl, ex(), st())
                | SLabel(label, _) -> SLabel(label, st())
                | STry(body, binding, handler, cleanup) ->
                    let body' = ss body
                    let handler' = ss handler
                    STry(body', binding, handler', Option.map ss cleanup)
                | SSwitch(_, cases) ->
                    let x = ex()
                    let cases' = [ for c in cases do yield { c with Test = oe c.Test; Body = ss c.Body } ]
                    SSwitch(x, cases')
                | SExport(ExportDecl _) -> SExport(ExportDecl(st()))
                | _ -> stmt
            StmtNode result
    let work = System.Collections.Generic.Stack<RewriteFrame>()
    let results = System.Collections.Generic.Stack<AstNode>()
    work.Push(VisitAst root)
    while work.Count > 0 do
        match work.Pop() with
        | VisitAst node ->
            let kids = children node
            work.Push(RebuildAst(node, kids.Length))
            for child in List.rev kids do work.Push(VisitAst child)
        | RebuildAst(original, count) ->
            let values = Array.zeroCreate<AstNode> count
            for i = count - 1 downto 0 do values.[i] <- results.Pop()
            results.Push(rewrite original (rebuild original values))
    results.Pop()

let private rewriteExpr rewrite includeAsyncArrow expr =
    match rewriteAst rewrite includeAsyncArrow (ExprNode expr) with
    | ExprNode result -> result
    | _ -> failwith "Expected expression"

let private rewriteStmts rewrite includeAsyncArrow body =
    match rewriteAst rewrite includeAsyncArrow (StmtNode(SBlock body)) with
    | StmtNode(SBlock result) -> result
    | _ -> failwith "Expected statement body"

let rec private parsePrimary state =
    match peek state with
    | TNumber n -> advance state |> ignore; Completed(ENumber n)
    | TBigInt digits ->
        advance state |> ignore
        Completed(EBuiltinCall("js_bigint_from_string", [EString digits]))
    | TString s -> advance state |> ignore; Completed(EString s)
    | TTrue -> advance state |> ignore; Completed(EBool true)
    | TFalse -> advance state |> ignore; Completed(EBool false)
    | TNull -> advance state |> ignore; Completed ENull
    | TUndefined -> advance state |> ignore; Completed EUndefined
    | TThis -> advance state |> ignore; Completed EThis
    | TSuper -> advance state |> ignore; Completed(EVar "super")
    | TIdent name when not (checkAt state 1 TArrow) ->
        advance state |> ignore
        Completed(EVar name)
    | TFrom -> advance state |> ignore; Completed(EVar "from")
    | TAs -> advance state |> ignore; Completed(EVar "as")
    | TOf -> advance state |> ignore; Completed(EVar "of")
    | TStatic -> advance state |> ignore; Completed(EVar "static")
    | TTemplateNoSub(s, _) -> advance state |> ignore; Completed(EString s)
    | TRegex(pattern, flags) -> advance state |> ignore; Completed(ERegex(pattern, flags))
    | _ -> parsePrimaryNested state
and private parsePrimaryNested state = parseProduction {
    match! tryParseArrowFunction state with
    | Some arrowFn -> return arrowFn
    | None ->
        match peek state with
        | TTemplateHead _ -> return! parseTemplateLiteral state
        | TLParen -> return! bracketedParse state TLParen TRParen parseExpr
        | TLBrace -> return! parseObjectLiteral state
        | TLBracket -> return! parseArrayLiteral state
        | TFunction -> return! parseFunctionExpr state
        | TImport when checkAt state 1 TDot && checkAt state 2 (TIdent "meta") ->
            if state.ModuleUrl.IsNone then failwith "SyntaxError: import.meta outside a module"
            state.Pos <- state.Pos + 3
            state.UsesImportMeta <- true
            return EComma [EVar "%importMeta"]
        | TImport ->
            advance state |> ignore
            expect state TLParen
            let! specifier = parseExpr state
            expect state TRParen
            return ECall(EVar "dynamicImportImpl", [specifier])
        | TNew when checkAt state 1 TDot && checkAt state 2 (TIdent "target") ->
            advance state |> ignore
            advance state |> ignore
            advance state |> ignore
            return EProperty(EThis, "constructor")
        | TNew -> return! parseNewExpr state
        | TAsync -> return! parseAsyncFunctionExpr state
        | TClass -> return! parseClassExpr state
        | TSlash | TSlashAssign -> return! parseRegexLiteral state
        | _ ->
            let pos = if state.Pos < state.Tokens.Length then state.Tokens.[state.Pos].Line else -1
            let col = if state.Pos < state.Tokens.Length then state.Tokens.[state.Pos].Column else -1
            return failwithf "Unexpected token %A at line %d col %d" (peek state) pos col
}

and private parseRegexLiteral state =
    // We've peeked TSlash or TSlashAssign in expression-start position.
    // Re-lex from the token's source position as a regex.
    let tokInfo = state.Tokens.[state.Pos]
    advance state |> ignore  // consume TSlash/TSlashAssign
    // Find position in original input: scan for the '/' at (line, column)
    // The '/' was at tokInfo.Line, tokInfo.Column. We need to find it in the original input.
    let input = state.OriginalInput
    if input.Length = 0 then failwith "Cannot parse regex without original input"
    // Find the character position in the input corresponding to this token
    let mutable pos = 0
    let mutable line = 1
    let mutable col = 1
    while pos < input.Length && (line < tokInfo.Line || (line = tokInfo.Line && col < tokInfo.Column)) do
        if input.[pos] = '\n' then
            line <- line + 1
            col <- 1
        else
            col <- col + 1
        pos <- pos + 1
    // pos now points at the '/' character. Skip past it to get to the pattern.
    if pos < input.Length && input.[pos] = '/' then
        pos <- pos + 1
    else
        failwithf "Expected '/' at position %d for regex literal" pos
    // If the original token was TSlashAssign (/=), 'pos' is past '/', skip '=' too
    // Actually TSlashAssign consumed both '/' and '=', but regex /=pattern/  starts with '='
    // So for TSlashAssign, the '=' is part of the pattern
    let startPos = if tokInfo.Token = TSlashAssign then pos - 1 else pos
    // Create a lexer state starting at startPos (after the '/')
    let lexerState = { Input = input; Pos = startPos; Line = tokInfo.Line; Column = tokInfo.Column + 1
                       TemplateBraceDepth = System.Collections.Generic.Stack<int>() }
    let regexToken = Lexer.readRegexBody lexerState
    match regexToken with
    | TRegex(pattern, flags) ->
        // Skip any tokens that overlap with the regex in the source.
        // The lexer state position is now past the closing / and flags.
        let endPos = lexerState.Pos
        let mutable skipping = true
        while skipping && state.Pos < state.Tokens.Length &&
              state.Tokens.[state.Pos].Token <> TEof do
            let curTok = state.Tokens.[state.Pos]
            // Find source position of current token
            let mutable cPos = 0
            let mutable cLine = 1
            let mutable cCol = 1
            while cPos < input.Length && (cLine < curTok.Line || (cLine = curTok.Line && cCol < curTok.Column)) do
                if input.[cPos] = '\n' then
                    cLine <- cLine + 1
                    cCol <- 1
                else
                    cCol <- cCol + 1
                cPos <- cPos + 1
            if cPos < endPos then
                state.Pos <- state.Pos + 1  // skip tokens within the regex span
            else
                skipping <- false  // past regex, stop
        parseTask.Return(ERegex(pattern, flags))
    | _ -> failwith "Expected TRegex from readRegexBody"

and private parseTemplateLiteral state = parseTask {
    let headText = match advance state with TTemplateHead(s, _) -> s | _ -> failwith "Expected template head"
    let parts = ResizeArray<string>()
    let exprs = ResizeArray<Expr>()
    parts.Add(headText)
    let mutable cont = true
    while cont do
        let! expr = parseExpr state
        exprs.Add(expr)
        match peek state with
        | TTemplateMiddle(s, _) ->
            advance state |> ignore
            parts.Add(s)
        | TTemplateTail(s, _) ->
            advance state |> ignore
            parts.Add(s)
            cont <- false
        | _ -> failwith "Expected template continuation"
    return ETemplateLiteral(List.ofSeq parts, List.ofSeq exprs)
}

and private parseObjectLiteral state = parseProduction {
    expect state TLBrace
    let! props = sepByUntilParse state TRBrace TComma (fun state -> parseTask {
        let propStart = state.Pos
        if matchTok state TDotDotDot then
            let! value = parseAssignment state
            return PropSpread, value
        elif peek state = TLBracket then
            advance state |> ignore
            let! keyExpr = parseAssignment state
            expect state TRBracket
            if peek state = TLParen then
                let! (parameters, defaultStmts) = parseParametersWithDefaults state
                let! body = parseBlock state
                let body = withFunctionSpan state propStart body
                let parameters', body' = injectArguments state propStart parameters (defaultStmts @ body)
                return PropExpr keyExpr, EFunction(None, parameters', body')
            else
                expect state TColon
                let! value = parseAssignment state
                return PropExpr keyExpr, value
        elif peek state = TStar then
            advance state |> ignore
            let name =
                match advance state with
                | TIdent n | TString n -> n
                | TNumber n -> Js.Runtime.NumberFormat.toJsString n
                | tok ->
                    let pos = if state.Pos < state.Tokens.Length then state.Tokens.[state.Pos].Line else -1
                    failwithf "Expected generator method name, got %A at line %d" tok pos
            let! (parameters, defaultStmts) = parseParametersWithDefaults state
            let! body = parseBlock state
            let body = withFunctionSpan state propStart body
            return PropName name, EGeneratorFunction(None, parameters, defaultStmts @ body)
        else
                let name =
                    match peek state with
                    | TIdent n | TString n -> advance state |> ignore; n
                    | TNumber n -> advance state |> ignore; Js.Runtime.NumberFormat.toJsString n
                    // ES5+: reserved words are valid property names
                    | TFrom -> advance state |> ignore; "from"
                    | TAs -> advance state |> ignore; "as"
                    | TImport -> advance state |> ignore; "import"
                    | TExport -> advance state |> ignore; "export"
                    | TOf -> advance state |> ignore; "of"
                    | TCatch -> advance state |> ignore; "catch"
                    | TDelete -> advance state |> ignore; "delete"
                    | TNew -> advance state |> ignore; "new"
                    | TReturn -> advance state |> ignore; "return"
                    | TThrow -> advance state |> ignore; "throw"
                    | TBreak -> advance state |> ignore; "break"
                    | TContinue -> advance state |> ignore; "continue"
                    | TClass -> advance state |> ignore; "class"
                    | TIf -> advance state |> ignore; "if"
                    | TElse -> advance state |> ignore; "else"
                    | TFor -> advance state |> ignore; "for"
                    | TWhile -> advance state |> ignore; "while"
                    | TDo -> advance state |> ignore; "do"
                    | TSwitch -> advance state |> ignore; "switch"
                    | TCase -> advance state |> ignore; "case"
                    | TDefault -> advance state |> ignore; "default"
                    | TTry -> advance state |> ignore; "try"
                    | TFinally -> advance state |> ignore; "finally"
                    | TTypeOf -> advance state |> ignore; "typeof"
                    | TInstanceOf -> advance state |> ignore; "instanceof"
                    | TVoid -> advance state |> ignore; "void"
                    | TIn -> advance state |> ignore; "in"
                    | TVar -> advance state |> ignore; "var"
                    | TConst -> advance state |> ignore; "const"
                    | TLet -> advance state |> ignore; "let"
                    | TFunction -> advance state |> ignore; "function"
                    | TThis -> advance state |> ignore; "this"
                    | TAsync -> advance state |> ignore; "async"
                    | TAwait -> advance state |> ignore; "await"
                    | TYield -> advance state |> ignore; "yield"
                    | TSuper -> advance state |> ignore; "super"
                    | TStatic -> advance state |> ignore; "static"
                    | TExtends -> advance state |> ignore; "extends"
                    | tok ->
                        let pos = if state.Pos < state.Tokens.Length then state.Tokens.[state.Pos].Line else -1
                        let col = if state.Pos < state.Tokens.Length then state.Tokens.[state.Pos].Column else -1
                        failwithf "Expected property name, got %A at line %d col %d" tok pos col
                // `async` followed by anything but `:` `,` `(` `}` starts an async method; its
                // name may be any property name, reserved words included ({ async delete() {} }).
                if name = "async" && (match peek state with TColon | TComma | TLParen | TRBrace | TAssign -> false | _ -> true) then
                    // Async method shorthand: { async m() { ... } } or { async [expr]() { ... } }.
                    // Anonymous like the ordinary method shorthand; the property key names it.
                    let! key =
                        match peek state with
                        | TLBracket -> parseTask {
                            advance state |> ignore
                            let! keyExpr = parseAssignment state
                            expect state TRBracket
                            return PropExpr keyExpr
                          }
                        | _ ->
                            parseTask.Return(
                                match peek state with
                                | TIdent n | TString n -> advance state |> ignore; PropName n
                                | TNumber n -> advance state |> ignore; PropName (Js.Runtime.NumberFormat.toJsString n)
                                | _ -> PropName (consumeSpecifierName state))
                    let! (parameters, defaultStmts) = parseParametersWithDefaults state
                    let! body = parseBlock state
                    let body = withFunctionSpan state propStart body
                    let parameters', body' = injectArguments state propStart parameters (defaultStmts @ body)
                    return key, EAsyncFunction(None, parameters', body')
                elif (name = "get" || name = "set") && (match peek state with TIdent _ -> true | _ -> false) then
                    let propName = match advance state with TIdent n -> n | _ -> ""
                    let propKey = if name = "get" then PropGetter propName else PropSetter propName
                    let! (parameters, defaultStmts) = parseParametersWithDefaults state
                    let! body = parseBlock state
                    let body = withFunctionSpan state propStart body
                    let parameters', body' = injectArguments state propStart parameters (defaultStmts @ body)
                    return propKey, EFunction(None, parameters', body')
                elif peek state = TColon then
                    advance state |> ignore
                    let! value = parseAssignment state
                    return PropName name, value
                elif peek state = TLParen then
                    let! (parameters, defaultStmts) = parseParametersWithDefaults state
                    let! body = parseBlock state
                    let body = withFunctionSpan state propStart body
                    let parameters', body' = injectArguments state propStart parameters (defaultStmts @ body)
                    return PropName name, EFunction(None, parameters', body')
                else
                    return PropName name, EVar name
    })
    expect state TRBrace
    return EObject props
}

and private parseArrayLiteral state = parseProduction {
    expect state TLBracket
    let items = ResizeArray<Expr>()
    while not (check state TRBracket) && not (atEnd state) do
        if check state TComma then
            items.Add Elision.expr
            advance state |> ignore
        else
            let spread = matchTok state TDotDotDot
            let! item = parseAssignment state
            items.Add(if spread then ESpread item else item)
            if not (check state TRBracket) then expect state TComma
    expect state TRBracket
    return EArray(List.ofSeq items)
}

and private parseFunctionExpr state = parseProduction {
    let fnStart = state.Pos
    expect state TFunction
    if matchTok state TStar then
        let name = tryConsumeIdent state
        let! (parameters, defaults) = parseParametersWithDefaults state
        let! body = parseBlock state
        return EGeneratorFunction(name, parameters, defaults @ withFunctionSpan state fnStart body)
    else
        let name = tryConsumeIdent state
        let! (parameters, defaults) = parseParametersWithDefaults state
        let! body = parseBlock state
        let body = withFunctionSpan state fnStart body
        let parameters', body' = injectArguments state fnStart parameters (defaults @ body)
        return EFunction(name, parameters', body')
}

and private parseAsyncFunctionExpr state = parseProduction {
    let fnStart = state.Pos
    expect state TAsync
    if peek state <> TFunction then
        match! tryParseArrowFunction state with
        | Some(EArrowFunction(parms, body)) ->
            return EAsyncArrowFunction(parms, FunctionInfo.withoutSpan body |> withFunctionSpan state fnStart)
        | _ -> return failwith "Expected function or arrow after async"
    else
        expect state TFunction
        let name = tryConsumeIdent state
        let! (parameters, defaults) = parseParametersWithDefaults state
        let! body = parseBlock state
        let body = withFunctionSpan state fnStart body
        let parameters', body' = injectArguments state fnStart parameters (defaults @ body)
        return EAsyncFunction(name, parameters', body')
}

and private tryParseArrowFunction state = parseTask {
    let startPos = state.Pos
    match peek state with
    | TIdent name ->
        advance state |> ignore
        if peek state = TArrow then
            advance state |> ignore
            let! body = parseArrowBody state
            let body = withFunctionSpan state startPos body
            return Some(EArrowFunction([name], FunctionInfo.lengthStmt 1 :: body))
        else
            state.Pos <- startPos
            return None
    | TLParen ->
        let closing = matchingParen state startPos
        let isArrow =
            closing >= 0
            && closing + 1 < state.Tokens.Length
            && state.Tokens.[closing + 1].Token = TArrow
        if isArrow then
            let! (paramNames, defaults) = parseParametersWithDefaults state
            if peek state = TArrow then
                advance state |> ignore
                let! body = parseArrowBody state
                let body = withFunctionSpan state startPos body
                return Some(EArrowFunction(paramNames, defaults @ body))
            else
                state.Pos <- startPos
                return None
        else return None
    | _ -> return None
}

and private parseArrowBody state = parseTask {
    if peek state = TLBrace then return! parseBlock state
    else
        let! expr = parseAssignment state
        return [SReturn(Some expr)]
}

and private parseNewExpr state = parseTask {
    expect state TNew
    let mutable count = 1
    while matchTok state TNew do count <- count + 1
    let! baseCtor = parsePrimary state
    let mutable ctor = baseCtor
    for _ = 1 to count do
        let! next = parseNewAfterCtor state ctor
        ctor <- next
    return ctor
}

and private parseNewAfterCtor state initialCtor = parseTask {
    // Parse member access on the constructor, but not call chains.
    let mutable ctor = initialCtor
    // Handle member access postfix (dot, bracket) on the constructor
    let mutable keepGoing = true
    while keepGoing do
        match peek state with
        | TDot ->
            advance state |> ignore
            match advance state with
            | TPrivateIdent name ->
                ctor <- EIndex(ctor, resolvePrivateIdent name)
            | tok ->
                let propName =
                    match tok with
                    | TIdent p -> p
                    | TFrom -> "from" | TAs -> "as" | TImport -> "import" | TExport -> "export"
                    | TOf -> "of" | TCatch -> "catch" | TDelete -> "delete" | TNew -> "new"
                    | TReturn -> "return" | TThrow -> "throw" | TClass -> "class"
                    | TIf -> "if" | TElse -> "else" | TFor -> "for" | TWhile -> "while"
                    | TDo -> "do" | TSwitch -> "switch" | TCase -> "case" | TDefault -> "default"
                    | TTry -> "try" | TFinally -> "finally" | TTypeOf -> "typeof"
                    | TInstanceOf -> "instanceof" | TVoid -> "void" | TIn -> "in"
                    | TVar -> "var" | TConst -> "const" | TLet -> "let" | TFunction -> "function"
                    | TThis -> "this"
                    | _ -> failwithf "Expected property name after '.', got %A" tok
                ctor <- EProperty(ctor, propName)
        | TLBracket ->
            advance state |> ignore
            let! idx = parseExpr state
            expect state TRBracket
            ctor <- EIndex(ctor, idx)
        | _ -> keepGoing <- false
    // Consume one argument list for the new expression
    if check state TLParen then
        expect state TLParen
        let! args = parseCallArguments state
        expect state TRParen
        return ENew(ctor, args)
    else return ENew(ctor, [])
}

and private parseCallArgument state =
    if matchTok state TDotDotDot then
        match parseAssignment state with
        | Completed value -> Completed(ESpread value)
        | _ as pending ->
            parseTask.Bind(pending, fun value -> Completed(ESpread value))
    else parseAssignment state

// Calls can nest without another production boundary, so they share the same
// depth budget before descending into their argument expressions.
and private parseCallArguments state =
    if check state TRParen || atEnd state then Completed []
    elif ProductionDepth.Depth >= maxProductionDepth then
        parseTask.Delay(fun () -> parseCallArgumentsFlat state)
    else
        ProductionDepth.Depth <- ProductionDepth.Depth + 1
        try parseCallArgumentsFlat state
        finally ProductionDepth.Depth <- ProductionDepth.Depth - 1

and private parseCallArgumentsFlat state =
        match parseCallArgument state with
        | Completed first ->
            if check state TRParen || atEnd state then Completed [first]
            else parseCallArgumentsTail state first
        | _ as pending ->
            parseTask.Bind(pending, fun first ->
                if check state TRParen || atEnd state then Completed [first]
                else parseCallArgumentsTail state first)

and private parseCallArgumentsTail state first =
    let items = ResizeArray<Expr>()
    items.Add first
    parseCallArgumentsContinue state items

and private parseCallArgumentsContinue state (items: ResizeArray<Expr>) =
    let mutable pending: Parse<Expr list> voption = ValueNone
    while pending.IsNone && not (check state TRParen) && not (atEnd state) do
        expect state TComma
        if not (check state TRParen) && not (atEnd state) then
            match parseCallArgument state with
            | Completed arg -> items.Add arg
            | _ as task ->
                pending <- ValueSome(
                    parseTask.Bind(task, fun arg ->
                        items.Add arg
                        parseCallArgumentsContinue state items))
    match pending with
    | ValueSome task -> task
    | ValueNone -> Completed(List.ofSeq items)

and private parseDotSuffix state expr =
    advance state |> ignore
    let tok = advance state
    match tok with
    | TPrivateIdent name -> EIndex(expr, resolvePrivateIdent name)
    | _ ->
        let propOpt =
            match tok with
            | TIdent p -> Some p
            | TReturn -> Some "return"
            | TDelete -> Some "delete"
            | TNew -> Some "new"
            | TThis -> Some "this"
            | TTypeOf -> Some "typeof"
            | TVoid -> Some "void"
            | TVar -> Some "var"
            | TLet -> Some "let"
            | TConst -> Some "const"
            | TFunction -> Some "function"
            | TIf -> Some "if"
            | TElse -> Some "else"
            | TWhile -> Some "while"
            | TFor -> Some "for"
            | TDo -> Some "do"
            | TIn -> Some "in"
            | TOf -> Some "of"
            | TTrue -> Some "true"
            | TFalse -> Some "false"
            | TNull -> Some "null"
            | TUndefined -> Some "undefined"
            | TThrow -> Some "throw"
            | TTry -> Some "try"
            | TCatch -> Some "catch"
            | TFinally -> Some "finally"
            | TBreak -> Some "break"
            | TContinue -> Some "continue"
            | TSwitch -> Some "switch"
            | TCase -> Some "case"
            | TDefault -> Some "default"
            | TClass -> Some "class"
            | TExtends -> Some "extends"
            | TSuper -> Some "super"
            | TStatic -> Some "static"
            | TInstanceOf -> Some "instanceof"
            | TYield -> Some "yield"
            | TAsync -> Some "async"
            | TAwait -> Some "await"
            | TFrom -> Some "from"
            | TAs -> Some "as"
            | TImport -> Some "import"
            | TExport -> Some "export"
            // NOTE: "get" and "set" lex as TIdent, handled above by TIdent n
            | _ -> None
        match propOpt with
        | Some prop -> EProperty(expr, prop)
        | None -> failwith "Expected property name after '.'"

and private hasCallSuffix = function
    | TLParen | TDot | TQuestionDot | TLBracket | TTemplateHead _ | TTemplateNoSub _ -> true
    | _ -> false

and private finishCall state baseExpr =
    let mutable expr = baseExpr
    let mutable pending: Parse<Expr> voption = ValueNone
    let mutable scanning = true
    while scanning do
        match peek state with
        | TDot -> expr <- parseDotSuffix state expr
        | TLParen ->
            advance state |> ignore
            match parseCallArguments state with
            | Completed args ->
                expect state TRParen
                expr <- ECall(expr, args)
            | _ as arguments ->
                let receiver = expr
                pending <- ValueSome(
                    parseTask.Bind(arguments, fun args ->
                        expect state TRParen
                        finishCall state (ECall(receiver, args))))
                scanning <- false
        | _ -> scanning <- false
    match pending with
    | ValueSome task -> task
    | ValueNone ->
        if hasCallSuffix (peek state) then parseCallSuffix state expr
        else Completed expr

and private parseCall state =
    match parsePrimary state with
    | Completed baseExpr -> finishCall state baseExpr
    | _ as pending ->
        parseTask.Bind(pending, fun baseExpr -> finishCall state baseExpr)

and private parseCallSuffix state baseExpr = parseProduction {
    let mutable expr = baseExpr
    let mutable cont = true
    while cont do
        match peek state with
        | TLParen ->
            advance state |> ignore
            let! args = parseCallArguments state
            expect state TRParen
            expr <- ECall(expr, args)
        | TDot -> expr <- parseDotSuffix state expr
        | TQuestionDot ->
            advance state |> ignore
            // Use temp var to avoid exponential expression duplication in chains:
            // optChainTmpN = expr; optChainTmpN == null ? undefined : optChainTmpN.prop
            ParserThreadState.OptionalChainCounter <- ParserThreadState.OptionalChainCounter + 1
            let tmpName = syntheticName "optChainTmp" ParserThreadState.OptionalChainCounter
            let tmpVar = EVar tmpName
            // Use == (loose eq) so null==undefined catches both
            let isNullish = EBinary(Eq, tmpVar, ENull)
            let parseCallArgs () = parseTask {
                advance state |> ignore
                let! args = parseCallArguments state
                expect state TRParen
                return args
            }
            let replaceExprVar name replacement expr =
                rewriteExpr
                    (fun original rebuilt ->
                        match original with
                        | ExprNode(EVar n) when n = name -> ExprNode replacement
                        | _ -> rebuilt)
                    false expr
            let consumePlainPostfixTail initial = parseTask {
                let mutable current = initial
                let mutable more = true
                while more do
                    match peek state with
                    | TLParen ->
                        let! args = parseCallArgs()
                        current <- ECall(current, args)
                    | TDot ->
                        advance state |> ignore
                        let tok = advance state
                        let next =
                            match tok with
                            | TPrivateIdent name -> EIndex(current, resolvePrivateIdent name)
                            | _ ->
                                let prop =
                                    match tok with
                                    | TIdent p -> Some p
                                    | TReturn -> Some "return"
                                    | TDelete -> Some "delete"
                                    | TNew -> Some "new"
                                    | TThis -> Some "this"
                                    | TTypeOf -> Some "typeof"
                                    | TVoid -> Some "void"
                                    | TVar -> Some "var"
                                    | TLet -> Some "let"
                                    | TConst -> Some "const"
                                    | TFunction -> Some "function"
                                    | TIf -> Some "if"
                                    | TElse -> Some "else"
                                    | TWhile -> Some "while"
                                    | TFor -> Some "for"
                                    | TDo -> Some "do"
                                    | TIn -> Some "in"
                                    | TOf -> Some "of"
                                    | TTrue -> Some "true"
                                    | TFalse -> Some "false"
                                    | TNull -> Some "null"
                                    | TUndefined -> Some "undefined"
                                    | TThrow -> Some "throw"
                                    | TTry -> Some "try"
                                    | TCatch -> Some "catch"
                                    | TFinally -> Some "finally"
                                    | TBreak -> Some "break"
                                    | TContinue -> Some "continue"
                                    | TSwitch -> Some "switch"
                                    | TCase -> Some "case"
                                    | TDefault -> Some "default"
                                    | TClass -> Some "class"
                                    | TExtends -> Some "extends"
                                    | TSuper -> Some "super"
                                    | TStatic -> Some "static"
                                    | TInstanceOf -> Some "instanceof"
                                    | TYield -> Some "yield"
                                    | TAsync -> Some "async"
                                    | TAwait -> Some "await"
                                    | TFrom -> Some "from"
                                    | TAs -> Some "as"
                                    | TImport -> Some "import"
                                    | TExport -> Some "export"
                                    | _ -> None
                                match prop with
                                | Some name -> EProperty(current, name)
                                | None -> failwithf "Expected property name after '.', got %A" tok
                        current <- next
                    | TLBracket ->
                        advance state |> ignore
                        let! index = parseExpr state
                        expect state TRBracket
                        current <- EIndex(current, index)
                    | _ -> more <- false
                return current
            }

            let optionalChainResult body = parseTask {
                let! body = consumePlainPostfixTail body
                if astContains AwaitQuery (QueryExpr body) then
                    let directBody = replaceExprVar tmpName expr body
                    return ETernary(EBinary(Eq, expr, ENull), EUndefined, directBody)
                else
                    return ECall(EFunction(None, [tmpName], [SReturn(Some(ETernary(isNullish, EUndefined, body)))]), [expr])
            }
            let optionalMemberCallResult obj memberExpr args = parseTask {
                ParserThreadState.OptionalChainCounter <- ParserThreadState.OptionalChainCounter + 1
                let fnName = syntheticName "optChainTmp" ParserThreadState.OptionalChainCounter
                let fnVar = EVar fnName
                let fnNullish = EBinary(Eq, fnVar, ENull)
                let! tail = consumePlainPostfixTail (callWithThis fnVar tmpVar args)
                return ECall(
                    EFunction(None, [tmpName], [
                        SVar(fnName, Some memberExpr)
                        SReturn(Some(ETernary(fnNullish, EUndefined, tail)))
                    ]), [obj])
            }
            let keywordPropertyName () =
                match peek state with
                | TIdent _ -> let p = match advance state with TIdent p -> p | _ -> "" in Some p
                | TDelete -> advance state |> ignore; Some "delete"
                | TNew -> advance state |> ignore; Some "new"
                | TReturn -> advance state |> ignore; Some "return"
                | TThrow -> advance state |> ignore; Some "throw"
                | TClass -> advance state |> ignore; Some "class"
                | TIf -> advance state |> ignore; Some "if"
                | TElse -> advance state |> ignore; Some "else"
                | TFor -> advance state |> ignore; Some "for"
                | TWhile -> advance state |> ignore; Some "while"
                | TDo -> advance state |> ignore; Some "do"
                | TSwitch -> advance state |> ignore; Some "switch"
                | TCase -> advance state |> ignore; Some "case"
                | TDefault -> advance state |> ignore; Some "default"
                | TTry -> advance state |> ignore; Some "try"
                | TFinally -> advance state |> ignore; Some "finally"
                | TTypeOf -> advance state |> ignore; Some "typeof"
                | TInstanceOf -> advance state |> ignore; Some "instanceof"
                | TVoid -> advance state |> ignore; Some "void"
                | TIn -> advance state |> ignore; Some "in"
                | TVar -> advance state |> ignore; Some "var"
                | TConst -> advance state |> ignore; Some "const"
                | TLet -> advance state |> ignore; Some "let"
                | TFunction -> advance state |> ignore; Some "function"
                | TThis -> advance state |> ignore; Some "this"
                | TCatch -> advance state |> ignore; Some "catch"
                | TExtends -> advance state |> ignore; Some "extends"
                | TSuper -> advance state |> ignore; Some "super"
                | TStatic -> advance state |> ignore; Some "static"
                | TYield -> advance state |> ignore; Some "yield"
                | TAsync -> advance state |> ignore; Some "async"
                | TAwait -> advance state |> ignore; Some "await"
                | TFrom -> advance state |> ignore; Some "from"
                | TAs -> advance state |> ignore; Some "as"
                | TImport -> advance state |> ignore; Some "import"
                | TExport -> advance state |> ignore; Some "export"
                | TOf -> advance state |> ignore; Some "of"
                | _ -> None
            match peek state with
            | TPrivateIdent _ ->
                let pn = match advance state with TPrivateIdent n -> n | _ -> ""
                let sym = resolvePrivateIdent pn
                let access = EIndex(tmpVar, sym)
                let! body =
                    if check state TLParen then parseTask {
                        let! args = parseCallArgs()
                        return ECall(access, args)
                    } else parseTask.Return access
                let! result = optionalChainResult body
                expr <- result
            | TLParen ->
                // Optional call: expr?.(...args).  If the callee is a member
                // expression, preserve its receiver: obj.method?.() must call
                // method with this === obj, not as a detached function.
                let! args = parseCallArgs()
                match expr with
                | EProperty(obj, prop) ->
                    let! result = optionalMemberCallResult obj (EProperty(tmpVar, prop)) args
                    expr <- result
                | EIndex(obj, key) ->
                    ParserThreadState.OptionalChainCounter <- ParserThreadState.OptionalChainCounter + 1
                    let keyName = syntheticName "optChainTmp" ParserThreadState.OptionalChainCounter
                    let keyVar = EVar keyName
                    let fnName = syntheticName "optChainTmp" (ParserThreadState.OptionalChainCounter + 1)
                    ParserThreadState.OptionalChainCounter <- ParserThreadState.OptionalChainCounter + 1
                    let fnVar = EVar fnName
                    let fnNullish = EBinary(Eq, fnVar, ENull)
                    let! tail = consumePlainPostfixTail (callWithThis fnVar tmpVar args)
                    expr <-
                        ECall(
                            EFunction(None, [tmpName; keyName], [
                                SVar(fnName, Some(EIndex(tmpVar, keyVar)))
                                SReturn(Some(ETernary(fnNullish, EUndefined, tail)))
                            ]), [obj; key])
                | _ ->
                    let! result = optionalChainResult (ECall(tmpVar, args))
                    expr <- result
            | TLBracket ->
                // Optional computed: expr?.[key], with receiver preserved for
                // the immediate method-call form expr?.[key]().
                advance state |> ignore
                let! index = parseExpr state
                expect state TRBracket
                let access = EIndex(tmpVar, index)
                let! body =
                    if check state TLParen then parseTask {
                        let! args = parseCallArgs()
                        return ECall(access, args)
                    } else parseTask.Return access
                let! result = optionalChainResult body
                expr <- result
            | _ ->
                match keywordPropertyName () with
                | Some prop ->
                    let access = EProperty(tmpVar, prop)
                    let! body =
                        if check state TLParen then parseTask {
                            let! args = parseCallArgs()
                            return ECall(access, args)
                        } else parseTask.Return access
                    let! result = optionalChainResult body
                    expr <- result
                | None -> failwith "Expected property name, '(' or '[' after '?.'"
        | TLBracket ->
            advance state |> ignore
            let! index = parseExpr state
            expect state TRBracket
            expr <- EIndex(expr, index)
        | TTemplateHead _ ->
            // Tagged template: tag`hello ${x} world` -> tag(templateObject(["hello"," world"], ["hello"," world"]), x)
            let headCooked, headRaw = match advance state with TTemplateHead(c, r) -> c, r | _ -> "", ""
            let cooked = ResizeArray<string>()
            let raws = ResizeArray<string>()
            let exprs = ResizeArray<Expr>()
            cooked.Add(headCooked)
            raws.Add(headRaw)
            let mutable finished = false
            while not finished do
                let! e = parseExpr state
                exprs.Add(e)
                match advance state with
                | TTemplateMiddle(c, r) -> cooked.Add(c); raws.Add(r)
                | TTemplateTail(c, r) -> cooked.Add(c); raws.Add(r); finished <- true
                | _ -> failwith "Expected template middle or tail"
            let cookedExprs = cooked |> Seq.map (fun s -> EString s) |> Seq.toList
            let rawExprs = raws |> Seq.map (fun s -> EString s) |> Seq.toList
            let stringsWithRaw = intrinsicCall TemplateObject [EArray cookedExprs; EArray rawExprs]
            expr <- ECall(expr, stringsWithRaw :: (Seq.toList exprs))
        | TTemplateNoSub _ ->
            // Tagged template with no substitutions: tag`hello` -> tag(templateObject(["hello"], ["hello"]))
            let text, rawText = match advance state with TTemplateNoSub(c, r) -> c, r | _ -> "", ""
            let stringsWithRaw = intrinsicCall TemplateObject [EArray [EString text]; EArray [EString rawText]]
            expr <- ECall(expr, [stringsWithRaw])
        | _ -> cont <- false
    return expr
}

and private parseUnary state =
    match peek state with
    | TPlus | TMinus | TNot | TTypeOf | TVoid | TBitNot
    | TPlusPlus | TMinusMinus | TAwait | TDelete | TYield ->
        parseUnaryPrefixed state
    | _ -> parsePostfix state

and private parseUnaryPrefixed state = parseProduction {
    let mutable prefixes: ResizeArray<UnaryPrefix> = null
    let add prefix =
        if isNull prefixes then prefixes <- ResizeArray()
        prefixes.Add prefix
    let mutable more = true
    while more do
        let unary op = advance state |> ignore; add (PrefixOp op)
        match peek state with
        | TPlus -> unary Pos
        | TMinus -> unary Neg
        | TNot -> unary Not
        | TTypeOf -> unary TypeOf
        | TVoid -> unary Void
        | TBitNot -> unary BitNot
        | TPlusPlus -> unary PreInc
        | TMinusMinus -> unary PreDec
        | TAwait -> advance state |> ignore; add PrefixAwait
        | TDelete -> unary Delete
        | _ -> more <- false
    let! baseExpr =
        if matchTok state TYield then
            match peek state with
            | TStar -> parseTask {
                advance state |> ignore
                let! expr = parseAssignment state
                return EYieldStar expr
              }
            | TSemi | TRBrace | TRParen | TEof -> parseTask.Return(EYield EUndefined)
            | _ -> parseTask {
                let! expr = parseAssignment state
                return EYield expr
              }
        else parsePostfix state
    let mutable result = baseExpr
    if not (isNull prefixes) then
        for i = prefixes.Count - 1 downto 0 do
            result <- match prefixes.[i] with PrefixOp op -> EUnary(op, result) | PrefixAwait -> EAwait result
    return result
}

and private finishPostfix state expr =
    match peek state with
    | TPlusPlus -> advance state |> ignore; EUnary(PostInc, expr)
    | TMinusMinus -> advance state |> ignore; EUnary(PostDec, expr)
    | _ -> expr

and private parsePostfix state =
    match parseCall state with
    | Completed expr -> Completed(finishPostfix state expr)
    | _ as pending ->
        parseTask.Bind(pending, fun expr -> Completed(finishPostfix state expr))

// ** is right-associative and binds tighter than every binary operator.
and private parseExp state =
    match parseUnary state with
    | Completed first ->
        if matchTok state TStarStar then parseExpTail state first
        else Completed first
    | _ as pending ->
        parseTask.Bind(pending, fun first ->
            if matchTok state TStarStar then parseExpTail state first
            else Completed first)

and private parseExpTail state first = parseTask {
        let operands = ResizeArray<Expr>()
        operands.Add first
        let! second = parseUnary state
        operands.Add second
        while matchTok state TStarStar do
            let! next = parseUnary state
            operands.Add next
        let mutable result = operands.[operands.Count - 1]
        for i = operands.Count - 2 downto 0 do
            result <- EBinary(Exp, operands.[i], result)
        return result
}
and private parseBinary state =
    match parseExp state with
    | Completed first ->
        match tryBinaryOp (peek state) with
        | None -> Completed first
        | Some _ -> parseBinaryTail state first
    | _ as pending ->
        parseTask.Bind(pending, fun first ->
            match tryBinaryOp (peek state) with
            | None -> Completed first
            | Some _ -> parseBinaryTail state first)

and private parseBinaryTail state first =
    let firstOp, firstPrecedence =
        match tryBinaryOp (peek state) with
        | Some item -> item
        | None -> failwith "Expected binary operator"
    advance state |> ignore
    match parseExp state with
    | Completed second ->
        if (tryBinaryOp (peek state)).IsNone then
            Completed(EBinary(firstOp, first, second))
        else parseBinaryRest state first firstOp firstPrecedence second
    | _ as pending ->
        parseTask.Bind(pending, fun second ->
            if (tryBinaryOp (peek state)).IsNone then
                Completed(EBinary(firstOp, first, second))
            else parseBinaryRest state first firstOp firstPrecedence second)

and private parseBinaryRest state first firstOp firstPrecedence second = parseProduction {
        let mutable next = tryBinaryOp (peek state)
        let operands = ResizeArray<Expr>()
        let operators = ResizeArray<BinOp * int>()
        operands.Add first
        operands.Add second
        operators.Add(firstOp, firstPrecedence)
        let reduce () =
            let rightIndex = operands.Count - 1
            let right = operands.[rightIndex]
            operands.RemoveAt(rightIndex)
            let operatorIndex = operators.Count - 1
            let op, _ = operators.[operatorIndex]
            operators.RemoveAt(operatorIndex)
            let leftIndex = operands.Count - 1
            operands.[leftIndex] <- EBinary(op, operands.[leftIndex], right)
        while next.IsSome do
            let op, precedence = next.Value
            advance state |> ignore
            while operators.Count > 0 && snd operators.[operators.Count - 1] >= precedence do reduce()
            operators.Add(op, precedence)
            let! right = parseExp state
            operands.Add right
            next <- tryBinaryOp (peek state)
        while operators.Count > 0 do reduce()
        return operands.[0]
}

and private parseTernary state =
    match parseBinary state with
    | Completed cond ->
        if matchTok state TQuestion then parseTernaryTail state cond
        else Completed cond
    | _ as pending ->
        parseTask.Bind(pending, fun cond ->
            if matchTok state TQuestion then parseTernaryTail state cond
            else Completed cond)

and private parseTernaryTail state cond = parseProduction {
    let! thenExpr = parseAssignment state
    expect state TColon
    let! elseExpr = parseAssignment state
    return ETernary(cond, thenExpr, elseExpr)
}

and private desugarDestructuringAssignment state pattern rhs =
        ParserThreadState.DestructTmpCounter <- ParserThreadState.DestructTmpCounter + 1
        let sourceTmp = syntheticName "destructAssignTmp" ParserThreadState.DestructTmpCounter
        let stmts = ResizeArray<Stmt>()

        stmts.Add(SVar(sourceTmp, Some rhs))
        let pending = System.Collections.Generic.Stack<DestructAssignTask>()
        pending.Push(AssignTarget(pattern, EVar sourceTmp))
        while pending.Count > 0 do
            match pending.Pop() with
            | AssignTarget(target, value) ->
                match target with
                | EAssign(inner, defaultExpr) ->
                    ParserThreadState.DestructTmpCounter <- ParserThreadState.DestructTmpCounter + 1
                    let valueTmp = syntheticName "destructAssignValueTmp" ParserThreadState.DestructTmpCounter
                    stmts.Add(SVar(valueTmp, Some value))
                    pending.Push(AssignTarget(
                        inner,
                        ETernary(EBinary(StrictEq, EVar valueTmp, EUndefined), defaultExpr, EVar valueTmp)))
                | EArray items ->
                    ParserThreadState.DestructTmpCounter <- ParserThreadState.DestructTmpCounter + 1
                    let nestedTmp = syntheticName "destructAssignTmp" ParserThreadState.DestructTmpCounter
                    let hasRest = List.exists (function ESpread _ -> true | _ -> false) items
                    stmts.Add(SVar(nestedTmp, Some(iterTakeExpr value (if hasRest then -1 else items.Length))))
                    for index, item in List.rev (List.mapi (fun i item -> i, item) items) do
                        match item with
                        | EUndefined -> ()
                        | elided when Elision.isElision elided -> ()
                        | ESpread restTarget ->
                            pending.Push(AssignTarget(restTarget, intrinsicCall ArrayRest [EVar nestedTmp; ENumber(float index)]))
                        | _ ->
                            pending.Push(AssignTarget(item, EIndex(EVar nestedTmp, ENumber(float index))))
                | EObject props ->
                    ParserThreadState.DestructTmpCounter <- ParserThreadState.DestructTmpCounter + 1
                    let nestedTmp = syntheticName "destructAssignTmp" ParserThreadState.DestructTmpCounter
                    stmts.Add(SVar(nestedTmp, Some value))
                    pending.Push(AssignObject(EVar nestedTmp, props, []))
                | _ ->
                    if not (Expr.isLValue target) then failAt state "Invalid assignment target"
                    stmts.Add(SExpr(EAssign(target, value)))
            | AssignObject(sourceExpr, props, keys) ->
                match props with
                | [] -> ()
                | (propKey, target) :: rest ->
                    match propKey with
                    | PropName name ->
                        pending.Push(AssignObject(sourceExpr, rest, name :: keys))
                        pending.Push(AssignTarget(target, EProperty(sourceExpr, name)))
                    | PropExpr keyExpr ->
                        pending.Push(AssignObject(sourceExpr, rest, keys))
                        pending.Push(AssignTarget(target, EIndex(sourceExpr, keyExpr)))
                    | PropSpread ->
                        pending.Push(AssignObject(sourceExpr, rest, keys))
                        match target with
                        | EVar restName ->
                            for key in keys do pending.Push(DeleteExtracted(restName, key))
                        | _ -> ()
                        pending.Push(AssignTarget(target, copyPropertiesExpr (EObject []) sourceExpr))
                    | PropGetter _ | PropSetter _ -> failAt state "Invalid assignment target"
            | DeleteExtracted(restName, key) ->
                stmts.Add(SExpr(EUnary(Delete, EProperty(EVar restName, key))))
        stmts.Add(SReturn(Some (EVar sourceTmp)))
        ECall(EArrowFunction([], List.ofSeq stmts), [])

and private hasAssignmentToken state =
    let token = peek state
    token = TAssign || (tryCompoundOp token).IsSome

and private consumeAssignmentOperator state expr =
    if matchTok state TAssign then
        match expr with
        | EArray _ | EObject _ -> ()
        | _ when not (Expr.isLValue expr) -> failAt state "Invalid assignment target"
        | _ -> ()
        ValueSome None
    else
        match tryCompoundOp (peek state) with
        | Some op ->
            advance state |> ignore
            if not (Expr.isLValue expr) then failAt state "Invalid assignment target"
            ValueSome(Some op)
        | None -> ValueNone

and private assignmentResult state lhs op rhs =
    match op, lhs with
    | None, (EArray _ | EObject _) -> desugarDestructuringAssignment state lhs rhs
    | None, _ -> EAssign(lhs, rhs)
    | Some compound, _ -> ECompoundAssign(compound, lhs, rhs)

and private parseAssignment state =
    match parseTernary state with
    | Completed expr ->
        if hasAssignmentToken state then parseAssignmentTail state expr
        else Completed expr
    | _ as pending ->
        parseTask.Bind(pending, fun expr ->
            if hasAssignmentToken state then parseAssignmentTail state expr
            else Completed expr)

and private parseAssignmentTail state lhs =
    let op =
        match consumeAssignmentOperator state lhs with
        | ValueSome op -> op
        | ValueNone -> failwith "Expected assignment operator"
    match parseTernary state with
    | Completed rhs ->
        if hasAssignmentToken state then parseAssignmentRest state lhs op rhs
        else Completed(assignmentResult state lhs op rhs)
    | _ as pending ->
        parseTask.Bind(pending, fun rhs ->
            if hasAssignmentToken state then parseAssignmentRest state lhs op rhs
            else Completed(assignmentResult state lhs op rhs))

and private parseAssignmentRest state first firstOp second = parseTask {
    let pending = ResizeArray<Expr * CompoundOp option>()
    pending.Add(first, firstOp)
    let mutable expr = second
    while hasAssignmentToken state do
        let op =
            match consumeAssignmentOperator state expr with
            | ValueSome op -> op
            | ValueNone -> failwith "Expected assignment operator"
        pending.Add(expr, op)
        let! nextExpr = parseTernary state
        expr <- nextExpr
    let mutable result = expr
    for i = pending.Count - 1 downto 0 do
        let lhs, op = pending.[i]
        result <- assignmentResult state lhs op result
    return result
}

and private parseExpr state =
    match parseAssignment state with
    | Completed first ->
        if peek state = TComma then parseExprTail state first
        else Completed first
    | _ as pending ->
        parseTask.Bind(pending, fun first ->
            if peek state = TComma then parseExprTail state first
            else Completed first)

and private parseExprTail state first = parseProduction {
    let exprs = ResizeArray<Expr>()
    exprs.Add first
    while peek state = TComma do
        advance state |> ignore
        let! next = parseAssignment state
        exprs.Add next
    return EComma(List.ofSeq exprs)
}

/// Parse parameter list, returning (names, defaultStmts)
/// Default params are desugared: function f(x = 10) -> f(x) with body prefix: if (x === undefined) x = 10;
/// Rest params are marked with "..." prefix: function f(a, ...rest) -> params = ["a"; "...rest"]
and private parseParametersWithDefaults state : Parse<string list * Stmt list> = parseProduction {
    let mutable paramCounter = 0
    let mutable formalLength = 0
    let mutable formalLengthFixed = false
    expect state TLParen
    if check state TRParen then
        expect state TRParen
        return [], [FunctionInfo.lengthStmt 0]
    else
        let items = ResizeArray<string>()
        let defaults = ResizeArray<Stmt>()
        while not (check state TRParen) && not (atEnd state) do
            let! item =
                if peek state = TDotDotDot then parseTask {
                    formalLengthFixed <- true
                    advance state |> ignore
                    if peek state = TLBrace || peek state = TLBracket then
                        paramCounter <- paramCounter + 1
                        let syntheticName = syntheticName "restPatternTmp" paramCounter
                        let restName = "..." + syntheticName
                        let makeDecl name expr = SVar(name, Some expr)
                        let stmts = ResizeArray<Stmt>()
                        let! arity = desugarDestructRecursive state makeDecl (EVar syntheticName) stmts
                        arity |> Option.iter (fun count ->
                            defaults.Add(SExpr(EAssign(EVar syntheticName, iterTakeExpr (EVar syntheticName) count))))
                        for stmt in stmts do defaults.Add stmt
                        return restName
                    else
                        match advance state with
                        | TIdent p -> return "..." + p
                        | _ -> return failwith "Expected parameter name after ..."
                } elif peek state = TLBrace || peek state = TLBracket then parseTask {
                    paramCounter <- paramCounter + 1
                    let isArray = peek state = TLBracket
                    let syntheticName = syntheticName (if isArray then "arrayParamTmp" else "objectParamTmp") paramCounter
                    let makeDecl name expr = SVar(name, Some expr)
                    let stmts = ResizeArray<Stmt>()
                    let ownStart = defaults.Count
                    let! arity = desugarDestructRecursive state makeDecl (EVar syntheticName) stmts
                    arity |> Option.iter (fun count ->
                        defaults.Add(SExpr(EAssign(EVar syntheticName, iterTakeExpr (EVar syntheticName) count))))
                    for stmt in stmts do defaults.Add stmt
                    if matchTok state TAssign then
                        formalLengthFixed <- true
                        let! defaultExpr = parseAssignment state
                        defaults.Insert(ownStart, SIf(
                            EBinary(StrictEq, EVar syntheticName, EUndefined),
                            SExpr(EAssign(EVar syntheticName, defaultExpr)), None))
                    elif not formalLengthFixed then formalLength <- formalLength + 1
                    return syntheticName
                } else parseTask {
                    match tryConsumeIdent state with
                    | Some p ->
                        if matchTok state TAssign then
                            formalLengthFixed <- true
                            let! defaultExpr = parseAssignment state
                            defaults.Add(SIf(
                                EBinary(StrictEq, EVar p, EUndefined),
                                SExpr(EAssign(EVar p, defaultExpr)), None))
                        elif not formalLengthFixed then formalLength <- formalLength + 1
                        return p
                    | None -> return failwith "Expected parameter name"
                }
            items.Add item
            if not (check state TRParen) then expect state TComma
        let bindings = List.ofSeq defaults
        let result =
            List.ofSeq items,
            FunctionInfo.lengthStmt formalLength ::
                (if List.isEmpty bindings then [] else bindings @ [FunctionInfo.paramsEndStmt])
        expect state TRParen
        return result
}

// ============================================================================
// Import/Export parsing
// ============================================================================

/// Expect 'from' keyword (TFrom) and a string literal, return the module path
and private expectFromPath state =
    expect state TFrom
    match advance state with
    | TString path -> matchTok state TSemi |> ignore; path
    | _ -> failwith "Expected module path string after 'from'"

/// Parse: import { foo, bar as baz } from "..."
///        import foo from "..."
///        import * as ns from "..."
///        import "..."
and private parseImport state : Parse<Stmt> =
    expect state TImport
    match peek state with
    | TString path ->
        // import "module" (side-effect only)
        advance state |> ignore
        matchTok state TSemi |> ignore
        parseTask.Return(SImport(ImportSideEffect, path))
    | TStar ->
        // import * as ns from "..."
        advance state |> ignore
        expect state TAs
        let ns = match advance state with TIdent n -> n | _ -> failwith "Expected namespace name"
        let path = expectFromPath state
        parseTask.Return(SImport(ImportNamespace ns, path))
    | TLBrace ->
        // import { foo, bar as baz } from "..."
        advance state |> ignore
        let specs = ResizeArray<string * string>()
        while not (check state TRBrace) && not (atEnd state) do
            let imported = consumeSpecifierName state
            let local =
                if matchTok state TAs then consumeSpecifierName state
                else imported
            specs.Add((imported, local))
            if not (check state TRBrace) then expect state TComma
        expect state TRBrace
        let path = expectFromPath state
        parseTask.Return(SImport(ImportNamed(List.ofSeq specs), path))
    | TIdent _ ->
        // import foo from "..."
        // import foo, { bar } from "..."
        // import foo, * as ns from "..."
        let name = match advance state with TIdent n -> n | _ -> failwith "unreachable"
        if matchTok state TComma then
            match peek state with
            | TLBrace ->
                // import foo, { bar, baz } from "..."
                advance state |> ignore
                let specs = ResizeArray<string * string>()
                specs.Add(("default", name))
                while not (check state TRBrace) && not (atEnd state) do
                    let imported = consumeSpecifierName state
                    let local =
                        if matchTok state TAs then consumeSpecifierName state
                        else imported
                    specs.Add((imported, local))
                    if not (check state TRBrace) then expect state TComma
                expect state TRBrace
                let path = expectFromPath state
                parseTask.Return(SImport(ImportNamed(List.ofSeq specs), path))
            | TStar ->
                // import foo, * as ns from "..."
                advance state |> ignore
                expect state TAs
                let ns = match advance state with TIdent n -> n | _ -> failwith "Expected namespace name"
                let path = expectFromPath state
                // Emit both default + namespace as a named import with default binding
                let specs = [("default", name)]
                parseTask.Return(SBlock [SImport(ImportNamed specs, path); SImport(ImportNamespace ns, path)])
            | _ -> failwith "Expected '{' or '*' after comma in import"
        else
            let path = expectFromPath state
            parseTask.Return(SImport(ImportDefault name, path))
    | _ -> failwith "Unexpected token after 'import'"

/// Parse: export function foo() { ... }
///        export const x = 5
///        export { foo, bar as baz }
///        export default expr
///        export * from "..."
///        export { foo } from "..."
and private parseExport state = parseTask {
    expect state TExport
    match peek state with
    | TDefault ->
        advance state |> ignore
        let! expr =
            match peek state with
            | TFunction -> parseFunctionExprOrDecl state
            | TClass -> parseTask {
                let! classStmt = parseClassDecl state
                match classStmt with
                | SFunction(name, ps, body) -> return EFunction(Some name, ps, body)
                | SBlock(SFunction(name, ps, body) :: _) -> return EFunction(Some name, ps, body)
                | _ -> return failwith "Expected class to desugar to function"
              }
            | _ -> parseTask {
                let! expr = parseAssignment state
                matchTok state TSemi |> ignore
                return expr
              }
        return SExportDefault expr
    | TStar ->
        advance state |> ignore
        let path = expectFromPath state
        return SExport(ExportAllFrom path)
    | TLBrace ->
        advance state |> ignore
        let specs = ResizeArray<string * string>()
        while not (check state TRBrace) && not (atEnd state) do
            let local = consumeSpecifierName state
            let exported = if matchTok state TAs then consumeSpecifierName state else local
            specs.Add((local, exported))
            if not (check state TRBrace) then expect state TComma
        expect state TRBrace
        let specList = List.ofSeq specs
        if peek state = TFrom then
            let path = expectFromPath state
            return SExport(ExportFrom(specList, path))
        else
            matchTok state TSemi |> ignore
            return SExport(ExportNames specList)
    | TFunction ->
        let! decl = parseFunctionDecl state
        return SExport(ExportDecl decl)
    | TAsync ->
        let! decl = parseAsyncFunctionDecl state
        return SExport(ExportDecl decl)
    | TClass ->
        let! decl = parseClassDecl state
        return SExport(ExportDecl decl)
    | TVar ->
        let! decl = parseVarDecl state
        return SExport(ExportDecl decl)
    | TLet ->
        let! decl = parseLetDecl state
        return SExport(ExportDecl decl)
    | TConst ->
        let! decl = parseConstDecl state
        return SExport(ExportDecl decl)
    | _ -> return failwith "Unexpected token after 'export'"
}

and private parseFunctionExprOrDecl state = parseTask {
    let fnStart = state.Pos
    expect state TFunction
    if matchTok state TStar then
        let name = tryConsumeIdent state
        let! (parameters, defaults) = parseParametersWithDefaults state
        let! body = parseBlock state
        return EGeneratorFunction(name, parameters, defaults @ withFunctionSpan state fnStart body)
    else
        let name = tryConsumeIdent state
        let! (parameters, defaults) = parseParametersWithDefaults state
        let! body = parseBlock state
        return EFunction(name, parameters, defaults @ withFunctionSpan state fnStart body)
}

// ============================================================================
// Statement parsing
// ============================================================================

and private parseBlock state =
    expect state TLBrace
    parseBlockContinue state (ResizeArray<Stmt>())

and private parseBlockContinue state (stmts: ResizeArray<Stmt>) =
    let mutable pending: Parse<Stmt list> voption = ValueNone
    while pending.IsNone && not (check state TRBrace) && not (atEnd state) do
        match parseStmt state with
        | Completed stmt -> stmts.Add stmt
        | _ as task ->
            pending <- ValueSome(
                parseTask.Bind(task, fun stmt ->
                    stmts.Add stmt
                    parseBlockContinue state stmts))
    match pending with
    | ValueSome task -> task
    | ValueNone ->
        expect state TRBrace
        Completed(List.ofSeq stmts)

and private parseStmt state : Parse<Stmt> =
    match peek state with
    | TVar -> parseVarDecl state
    | TLet -> parseLetDecl state
    | TConst -> parseConstDecl state
    | TFunction -> parseFunctionDecl state
    | TAsync -> parseAsyncFunctionDecl state
    | TImport when not (checkAt state 1 TLParen || checkAt state 1 TDot) -> parseImport state
    | TExport -> parseExport state
    | TIf -> parseIf state
    | TWhile -> parseWhile state
    | TDo -> parseDoWhile state
    | TFor -> parseFor state
    | TSwitch -> parseSwitch state
    | TReturn -> parseReturn state
    | TThrow -> parseThrow state
    | TTry -> parseTryCatch state
    | TClass -> parseClassDecl state
    | TBreak ->
        advance state |> ignore
        let label = match peek state with TIdent n -> advance state |> ignore; Some n | _ -> None
        matchTok state TSemi |> ignore
        Completed(SBreak label)
    | TContinue ->
        advance state |> ignore
        let label = match peek state with TIdent n -> advance state |> ignore; Some n | _ -> None
        matchTok state TSemi |> ignore
        Completed(SContinue label)
    | TSemi -> advance state |> ignore; Completed SEmpty
    | TLBrace -> parseStmtNested state
    | TIdent "with" when checkAt state 1 TLParen -> parseStmtNested state
    | TIdent _ when checkAt state 1 TColon -> parseStmtNested state
    | _ ->
        match parseExpr state with
        | Completed expr ->
            matchTok state TSemi |> ignore
            Completed(SExpr expr)
        | _ as task ->
            parseTask.Bind(task, fun expr ->
                matchTok state TSemi |> ignore
                Completed(SExpr expr))

and private parseStmtNested state : Parse<Stmt> = parseProduction {
    match peek state with
    | TLBrace ->
        let! body = parseBlock state
        return SBlock body
    | TIdent "with" when state.Pos + 1 < state.Tokens.Length && state.Tokens.[state.Pos + 1].Token = TLParen ->
        advance state |> ignore  // consume 'with'
        expect state TLParen
        let! expr = parseExpr state
        expect state TRParen
        let! body = parseBlock state
        return SWith(expr, body)
    | TIdent _ when state.Pos + 1 < state.Tokens.Length && state.Tokens.[state.Pos + 1].Token = TColon ->
        // Gather contiguous labels before parsing their shared statement.
        let labels = ResizeArray<string>()
        while (match peek state with
               | TIdent _ when checkAt state 1 TColon -> true
               | _ -> false) do
            let label = match advance state with TIdent n -> n | _ -> failwith "unreachable"
            expect state TColon
            labels.Add label
        let! innerStmt = parseStmt state
        let mutable inner = innerStmt
        for i = labels.Count - 1 downto 0 do
            inner <- SLabel(labels.[i], inner)
        return inner
    | _ -> return failwith "Unexpected nested statement"
}

/// Emit conditional default: if (val === undefined) val = defaultExpr
/// Uses a temp to avoid double-evaluating the access expression
and private emitDefault (makeDecl: string -> Expr -> Stmt) name accessExpr defaultExpr =
    ParserThreadState.DestructTmpCounter <- ParserThreadState.DestructTmpCounter + 1
    let valTmp = syntheticName "destructValueTmp" ParserThreadState.DestructTmpCounter
    // var valTmp = accessExpr; var name = valTmp === undefined ? defaultExpr : valTmp
    [ makeDecl valTmp accessExpr
      makeDecl name (ETernary(EBinary(StrictEq, EVar valTmp, EUndefined), defaultExpr, EVar valTmp)) ]

/// Recursively desugar a destructuring pattern, emitting decls into `stmts`.
/// `tmpExpr` is the expression holding the current value being destructured.
///
/// Returns `Some n` for an array pattern - n element positions, or -1 when it ends
/// in a rest element - and `None` for an object pattern. The caller initialises the
/// temp that `tmpExpr` names with `iterTakeExpr source n` for an array pattern, so
/// the elements come from the source's iterator (see `iter_take`).
and private desugarDestructRecursive state (makeDecl: string -> Expr -> Stmt) (tmpExpr: Expr) (stmts: ResizeArray<Stmt>) : Parse<int option> = parseTask {
    let frames = System.Collections.Generic.Stack<DestructPatternFrame>()
    let pushPattern source =
        let isArray =
            match peek state with
            | TLBracket -> expect state TLBracket; true
            | TLBrace -> expect state TLBrace; false
            | _ -> failwith "Expected destructuring pattern"
        frames.Push {
            Source = source; IsArray = isArray; Index = 0; HasRest = false
            Keys = ResizeArray<string>(); Nested = None
        }
    pushPattern tmpExpr
    let mutable result = None
    while frames.Count > 0 do
        let frame = frames.Peek()
        let tmpExpr = frame.Source
        let closing = if frame.IsArray then TRBracket else TRBrace
        if check state closing || atEnd state then
            expect state closing
            let arity = if frame.IsArray then Some(if frame.HasRest then -1 else frame.Index) else None
            frames.Pop() |> ignore
            if frames.Count = 0 then result <- arity
            else
                let parent = frames.Peek()
                let nestedTmp, accessExpr, insertIdx =
                    match parent.Nested with
                    | Some details -> details
                    | None -> failwith "Expected nested destructuring pattern"
                let! initExpr =
                    if check state TAssign then parseTask {
                        advance state |> ignore
                        let! defaultExpr = parseAssignment state
                        return ETernary(EBinary(StrictNe, accessExpr, EUndefined), accessExpr, defaultExpr)
                    } else parseTask { return accessExpr }
                let initExpr =
                    match arity with
                    | Some count -> iterTakeExpr initExpr count
                    | None -> initExpr
                stmts.Insert(insertIdx, SSyntheticDecl(nestedTmp, initExpr))
                if parent.IsArray then parent.Index <- parent.Index + 1
                parent.Nested <- None
                if not (check state (if parent.IsArray then TRBracket else TRBrace)) then
                    expect state TComma
        elif frame.IsArray then
            if check state TDotDotDot then
                advance state |> ignore
                match advance state with
                | TIdent restName ->
                    stmts.Add(makeDecl restName (intrinsicCall ArrayRest [tmpExpr; ENumber(float frame.Index)]))
                    frame.HasRest <- true
                | _ -> failwith "Expected identifier after '...' in destructuring"
                if not (check state TRBracket) then failwith "Rest element must be last"
            elif check state TComma then
                frame.Index <- frame.Index + 1
            elif check state TLBracket || check state TLBrace then
                ParserThreadState.DestructTmpCounter <- ParserThreadState.DestructTmpCounter + 1
                let nestedTmp = syntheticName "destructTmp" ParserThreadState.DestructTmpCounter
                let accessExpr = EIndex(tmpExpr, ENumber(float frame.Index))
                frame.Nested <- Some(nestedTmp, accessExpr, stmts.Count)
                pushPattern (EVar nestedTmp)
            else
                match advance state with
                | TIdent name ->
                    let accessExpr = EIndex(tmpExpr, ENumber(float frame.Index))
                    if check state TAssign then
                        advance state |> ignore
                        let! defaultExpr = parseAssignment state
                        for s in emitDefault makeDecl name accessExpr defaultExpr do stmts.Add(s)
                    else stmts.Add(makeDecl name accessExpr)
                    frame.Index <- frame.Index + 1
                | _ -> failwith "Expected identifier in destructuring pattern"
            if frame.Nested.IsNone && not (check state TRBracket) then expect state TComma
        else
            let extractedKeys = frame.Keys
            if check state TDotDotDot then
                advance state |> ignore
                match advance state with
                | TIdent restName ->
                    stmts.Add(makeDecl restName (copyPropertiesExpr (EObject []) tmpExpr))
                    for key in extractedKeys do
                        stmts.Add(SExpr(EUnary(Delete, EProperty(EVar restName, key))))
                | _ -> failwith "Expected identifier after '...' in destructuring"
                if not (check state TRBrace) then failwith "Rest element must be last"
            else
                // Try to get a property name (identifiers + all keywords valid as property names)
                // NOTE: "get" and "set" lex as TIdent, not separate token types, so TIdent n handles them
                let nameOpt =
                    match peek state with
                    | TIdent n | TString n -> advance state |> ignore; Some n
                    | TNumber n -> advance state |> ignore; Some (Js.Runtime.NumberFormat.toJsString n)
                    | TFrom -> advance state |> ignore; Some "from"
                    | TAs -> advance state |> ignore; Some "as"
                    | TImport -> advance state |> ignore; Some "import"
                    | TExport -> advance state |> ignore; Some "export"
                    | TOf -> advance state |> ignore; Some "of"
                    | TCatch -> advance state |> ignore; Some "catch"
                    | TDelete -> advance state |> ignore; Some "delete"
                    | TNew -> advance state |> ignore; Some "new"
                    | TReturn -> advance state |> ignore; Some "return"
                    | TThrow -> advance state |> ignore; Some "throw"
                    | TBreak -> advance state |> ignore; Some "break"
                    | TContinue -> advance state |> ignore; Some "continue"
                    | TClass -> advance state |> ignore; Some "class"
                    | TIf -> advance state |> ignore; Some "if"
                    | TElse -> advance state |> ignore; Some "else"
                    | TFor -> advance state |> ignore; Some "for"
                    | TWhile -> advance state |> ignore; Some "while"
                    | TDo -> advance state |> ignore; Some "do"
                    | TSwitch -> advance state |> ignore; Some "switch"
                    | TCase -> advance state |> ignore; Some "case"
                    | TDefault -> advance state |> ignore; Some "default"
                    | TTry -> advance state |> ignore; Some "try"
                    | TFinally -> advance state |> ignore; Some "finally"
                    | TTypeOf -> advance state |> ignore; Some "typeof"
                    | TInstanceOf -> advance state |> ignore; Some "instanceof"
                    | TVoid -> advance state |> ignore; Some "void"
                    | TIn -> advance state |> ignore; Some "in"
                    | TVar -> advance state |> ignore; Some "var"
                    | TConst -> advance state |> ignore; Some "const"
                    | TLet -> advance state |> ignore; Some "let"
                    | TFunction -> advance state |> ignore; Some "function"
                    | TThis -> advance state |> ignore; Some "this"
                    | TAsync -> advance state |> ignore; Some "async"
                    | TAwait -> advance state |> ignore; Some "await"
                    | TYield -> advance state |> ignore; Some "yield"
                    | TSuper -> advance state |> ignore; Some "super"
                    | TStatic -> advance state |> ignore; Some "static"
                    | TExtends -> advance state |> ignore; Some "extends"
                    | _ -> None
                match nameOpt with
                | Some name ->
                    extractedKeys.Add(name)
                    if matchTok state TColon then
                        // { prop: target } where target may be nested pattern or identifier
                        if check state TLBracket || check state TLBrace then
                            ParserThreadState.DestructTmpCounter <- ParserThreadState.DestructTmpCounter + 1
                            let nestedTmp = syntheticName "destructTmp" ParserThreadState.DestructTmpCounter
                            let accessExpr = EProperty(tmpExpr, name)
                            frame.Nested <- Some(nestedTmp, accessExpr, stmts.Count)
                            pushPattern (EVar nestedTmp)
                        else
                            match tryConsumeIdent state with
                            | Some varName ->
                                let accessExpr = EProperty(tmpExpr, name)
                                if check state TAssign then
                                    advance state |> ignore
                                    let! defaultExpr = parseAssignment state
                                    for s in emitDefault makeDecl varName accessExpr defaultExpr do
                                        stmts.Add(s)
                                else
                                    stmts.Add(makeDecl varName accessExpr)
                            | None -> failwithf "Expected identifier after ':' in destructuring, got %A" (peek state)
                    elif check state TAssign then
                        // { prop = defaultExpr } shorthand with default
                        advance state |> ignore
                        let! defaultExpr = parseAssignment state
                        let accessExpr = EProperty(tmpExpr, name)
                        for s in emitDefault makeDecl name accessExpr defaultExpr do
                            stmts.Add(s)
                    else
                        // { prop } shorthand
                        stmts.Add(makeDecl name (EProperty(tmpExpr, name)))
                | None when peek state = TLBracket ->
                    // Computed key: { [expr]: varName }
                    advance state |> ignore  // consume [
                    let! keyExpr = parseAssignment state
                    expect state TRBracket
                    expect state TColon
                    match advance state with
                    | TIdent varName ->
                        let accessExpr = EIndex(tmpExpr, keyExpr)
                        if check state TAssign then
                            advance state |> ignore
                            let! defaultExpr = parseAssignment state
                            for s in emitDefault makeDecl varName accessExpr defaultExpr do
                                stmts.Add(s)
                        else
                            stmts.Add(makeDecl varName accessExpr)
                    | _ -> failwith "Expected identifier after ':' in computed destructuring"
                | None -> failwithf "Expected property name in destructuring pattern, got %A" (peek state)
            if frame.Nested.IsNone && not (check state TRBrace) then expect state TComma
    return result
}

/// Desugar destructuring into multiple var/let/const declarations
/// makeDecl: function to create a declaration statement from (name, initExpr)
and private desugarDestructuring state (makeDecl: string -> Expr -> Stmt) : Parse<Stmt> = parseTask {
    ParserThreadState.DestructTmpCounter <- ParserThreadState.DestructTmpCounter + 1
    let tmpName = syntheticName "destructTmp" ParserThreadState.DestructTmpCounter
    let stmts = ResizeArray<Stmt>()
    // Parse the pattern (consumes [ ] or { })
    let! arity = desugarDestructRecursive state makeDecl (EVar tmpName) stmts
    expect state TAssign
    let! initExpr = parseAssignment state
    let initExpr =
        match arity with
        | Some count -> iterTakeExpr initExpr count
        | None -> initExpr
    let tmpDecl = SSyntheticDecl(tmpName, initExpr)
    return SSeq(tmpDecl :: List.ofSeq stmts)
}

and private parseOptionalAssignment state : Parse<Expr option> =
    if matchTok state TAssign then
        match parseAssignment state with
        | Completed expr -> Completed(Some expr)
        | _ as pending ->
            parseTask.Bind(pending, fun expr -> Completed(Some expr))
    else Completed None

and private parseVarItem state =
    if peek state = TLBracket || peek state = TLBrace then
        desugarDestructuring state (fun name expr -> SVar(name, Some expr))
    else
        match tryConsumeIdent state with
        | Some name ->
            match parseOptionalAssignment state with
            | Completed init -> Completed(SVar(name, init))
            | _ as task -> parseTask.Bind(task, fun init -> Completed(SVar(name, init)))
        | None ->
            let info = state.Tokens.[state.Pos]
            failwithf "parseVarDecl: expected variable name, got %A at line %d col %d" info.Token info.Line info.Column

and private parseVarDecl state =
    expect state TVar
    match parseVarItem state with
    | Completed first -> parseVarAfterFirst state first
    | _ as task -> parseTask.Bind(task, fun first -> parseVarAfterFirst state first)

and private parseVarAfterFirst state first =
    if matchTok state TComma then
        let decls = ResizeArray<Stmt>()
        decls.Add first
        parseVarMore state decls
    else
        matchTok state TSemi |> ignore
        Completed first

and private parseVarMore state (decls: ResizeArray<Stmt>) =
    let mutable pending: Parse<Stmt> voption = ValueNone
    let mutable more = true
    while more && pending.IsNone do
        match parseVarItem state with
        | Completed item ->
            decls.Add item
            more <- matchTok state TComma
        | _ as task ->
            pending <- ValueSome(parseTask.Bind(task, fun item ->
                decls.Add item
                if matchTok state TComma then parseVarMore state decls
                else
                    matchTok state TSemi |> ignore
                    Completed(SBlock(List.ofSeq decls))))
    match pending with
    | ValueSome task -> task
    | ValueNone ->
        matchTok state TSemi |> ignore
        Completed(SBlock(List.ofSeq decls))

and private parseLetDecl state = parseProduction {
    expect state TLet
    let decls = ResizeArray<Stmt>()
    let parseOneLetDeclarator () = parseTask {
        if peek state = TLBracket || peek state = TLBrace then
            let! destruct = desugarDestructuring state (fun name expr -> SLet(name, Some expr))
            decls.Add destruct
        else
            match tryConsumeIdent state with
            | Some name ->
                let! init = parseOptionalAssignment state
                decls.Add(SLet(name, init))
            | None ->
                let info = state.Tokens.[state.Pos]
                failwithf "parseLetDecl: expected variable name, got %A at line %d col %d" info.Token info.Line info.Column
    }
    do! parseOneLetDeclarator ()
    while matchTok state TComma do
        do! parseOneLetDeclarator ()
    matchTok state TSemi |> ignore
    return match List.ofSeq decls with
           | [single] -> single
           | many -> SSeq(many)
}

and private parseConstDecl state = parseProduction {
    expect state TConst
    let decls = ResizeArray<Stmt>()
    let parseOneConstDeclarator () = parseTask {
        if peek state = TLBracket || peek state = TLBrace then
            let! destruct = desugarDestructuring state (fun name expr -> SConst(name, expr))
            decls.Add destruct
        else
            match tryConsumeIdent state with
            | Some name ->
                expect state TAssign  // const must have initializer
                let! init = parseAssignment state
                decls.Add(SConst(name, init))
            | _ ->
                let info = state.Tokens.[state.Pos]
                failwithf "parseConstDecl: expected variable name, got %A at line %d col %d" info.Token info.Line info.Column
    }
    do! parseOneConstDeclarator ()
    while matchTok state TComma do
        do! parseOneConstDeclarator ()
    matchTok state TSemi |> ignore
    return match List.ofSeq decls with
           | [single] -> single
           | many -> SSeq(many)
}

/// Rewrite function when `arguments` is used: replace named params with rest param,
/// alias named params from the rest array. Returns (newParams, newBody).
and private injectArguments state start (parameters: string list) (body: Stmt list) : string list * Stmt list =
    let usesArguments =
        not (List.exists (fun p -> p = "arguments" || p = "...arguments") parameters)
        && mayUseArguments state start
        && astContains ArgumentsQuery (QueryStmts body)
    if usesArguments then
        let cleanParams = parameters |> List.map (fun p -> if p.StartsWith("...") then p.Substring(3) else p)
        // Alias named params: var a = arguments[0]; var b = arguments[1]; ...
        let aliases =
            cleanParams |> List.mapi (fun i p ->
                SVar(p, Some (EIndex(EVar "arguments", ENumber(float i)))))
        (["...arguments"], afterDirectives aliases body)
    else (parameters, body)

and private parseFunctionDecl state = parseProduction {
    let fnStart = state.Pos
    expect state TFunction
    // Check for generator: function* name() { ... }
    if matchTok state TStar then
        match tryConsumeIdent state with
        | Some name ->
            let! (parameters, defaultStmts) = parseParametersWithDefaults state
            let! body = parseBlock state
            let body = withFunctionSpan state fnStart body
            return SGeneratorFunction(name, parameters, defaultStmts @ body)
        | None -> return failwith "Expected generator function name"
    else
        match tryConsumeIdent state with
        | Some name ->
            let! (parameters, defaultStmts) = parseParametersWithDefaults state
            let! body = parseBlock state
            let body = withFunctionSpan state fnStart body
            let (parameters', body') = injectArguments state fnStart parameters (defaultStmts @ body)
            return SFunction(name, parameters', body')
        | None ->
            let info = state.Tokens.[state.Pos]
            return failwithf "Expected function name but got %A at line %d col %d" info.Token info.Line info.Column
}

and private parseAsyncFunctionDecl state = parseProduction {
    let fnStart = state.Pos
    expect state TAsync
    expect state TFunction
    match tryConsumeIdent state with
    | Some name ->
        let! (parameters, defaultStmts) = parseParametersWithDefaults state
        let! body = parseBlock state
        let body = withFunctionSpan state fnStart body
        let (parameters', body') = injectArguments state fnStart parameters (defaultStmts @ body)
        return SAsyncFunction(name, parameters', body')
    | None -> return failwith "Expected function name"
}

and private parseIf state = parseProduction {
    expect state TIf
    expect state TLParen
    let! cond = parseExpr state
    expect state TRParen
    let! thenBranch = parseStmt state
    let! elseBranch =
        if matchTok state TElse then parseTask {
            let! branch = parseStmt state
            return Some branch
        } else parseTask { return None }
    return SIf(cond, thenBranch, elseBranch)
}

and private parseWhile state = parseTask {
    expect state TWhile
    expect state TLParen
    let! cond = parseExpr state
    expect state TRParen
    let! body = parseStmt state
    return SWhile(cond, body)
}

and private parseDoWhile state = parseTask {
    expect state TDo
    let! body = parseStmt state
    expect state TWhile
    expect state TLParen
    let! cond = parseExpr state
    expect state TRParen
    matchTok state TSemi |> ignore
    return SDoWhile(body, cond)
}

and private parseSwitch state = parseProduction {
    expect state TSwitch
    expect state TLParen
    let! expr = parseExpr state
    expect state TRParen
    expect state TLBrace
    let! cases = parseSwitchCases state
    expect state TRBrace
    return SSwitch(expr, cases)
}

and private parseSwitchCases state = parseProduction {
    let cases = ResizeArray<SwitchCase>()
    let mutable keepGoing = true
    while keepGoing do
        match peek state with
        | TRBrace -> keepGoing <- false
        | TCase ->
            advance state |> ignore
            let! test = parseExpr state
            expect state TColon
            let! body = parseCaseBody state
            cases.Add({ Test = Some test; Body = body })
        | TDefault ->
            advance state |> ignore
            expect state TColon
            let! body = parseCaseBody state
            cases.Add({ Test = None; Body = body })
        | _ -> failwith "Expected case or default in switch"
    return Seq.toList cases
}

and private parseCaseBody state =
    parseCaseBodyContinue state (ResizeArray<Stmt>())

and private parseCaseBodyContinue state (stmts: ResizeArray<Stmt>) =
    let mutable pending: Parse<Stmt list> voption = ValueNone
    let mutable keepGoing = true
    while keepGoing && pending.IsNone do
        match peek state with
        | TCase | TDefault | TRBrace -> keepGoing <- false
        | _ ->
            match parseStmt state with
            | Completed stmt -> stmts.Add stmt
            | _ as task ->
                pending <- ValueSome(parseTask.Bind(task, fun stmt ->
                    stmts.Add stmt
                    parseCaseBodyContinue state stmts))
    match pending with
    | ValueSome task -> task
    | ValueNone -> Completed(List.ofSeq stmts)

and private parseForTail state init = parseTask {
    let mutable cond = None
    if not (check state TSemi) then
        let! expr = parseExpr state
        cond <- Some expr
    expect state TSemi
    let mutable incr = None
    if not (check state TRParen) then
        let! expr = parseExpr state
        incr <- Some expr
    expect state TRParen
    let! body = parseStmt state
    return SFor(init, cond, incr, body)
}

and private parseFor state = parseProduction {
    expect state TFor
    expect state TLParen

    // Check for for-in or for-of: for (var/let/const x in/of ...)
    match peek state with
    | TVar | TLet | TConst ->
        let declKind = advance state
        // A pattern followed by `=` is the first declarator of a classic for
        // (`for (var [a, b] = pair, i = 0; ...; ...)`), not a for-of binding.
        let patternHasInitializer =
            match peek state with
            | TLBracket | TLBrace ->
                let mutable i = state.Pos
                let mutable depth = 0
                let mutable scanning = true
                while scanning && i < state.Tokens.Length do
                    match state.Tokens.[i].Token with
                    | TLBracket | TLBrace | TLParen -> depth <- depth + 1
                    | TRBracket | TRBrace | TRParen -> depth <- depth - 1
                    | _ -> ()
                    i <- i + 1
                    if depth = 0 then scanning <- false
                i < state.Tokens.Length && state.Tokens.[i].Token = TAssign
            | _ -> false
        let makeDecl n initE =
            match declKind with
            | TVar -> SVar(n, initE)
            | TLet -> SLet(n, initE)
            | TConst ->
                match initE with
                | Some e -> SConst(n, e)
                | None -> failwith "const requires initializer"
            | _ -> failwith "unreachable"
        let makeDestructDecl n expr =
            match declKind with
            | TVar -> SVar(n, Some expr)
            | TLet -> SLet(n, Some expr)
            | TConst -> SConst(n, expr)
            | _ -> failwith "unreachable"
        /// The rest of a classic for after its first declarator: more declarators, then
        /// `; cond; incr) body`.
        let finishClassicFor (firstDecl: Stmt) = parseTask {
            let decls = ResizeArray<Stmt>()
            decls.Add firstDecl
            while matchTok state TComma do
                match peek state with
                | TLBracket | TLBrace ->
                    // Support mixed declaration lists like:
                    // for (var a = 0, {b} = obj; ...; ...)
                    let! destruct = desugarDestructuring state makeDestructDecl
                    decls.Add destruct
                | _ ->
                    match tryConsumeIdent state with
                    | Some n2 ->
                        let! init2 = parseOptionalAssignment state
                        decls.Add(makeDecl n2 init2)
                    | _ ->
                        let info = state.Tokens.[state.Pos]
                        failwithf "parseFor(decl-list): expected variable name, got %A at line %d col %d" info.Token info.Line info.Column
            let init = if decls.Count = 1 then firstDecl else SSeq(List.ofSeq decls)
            expect state TSemi
            return! parseForTail state (Some init)
        }
        match peek state with
        | (TLBracket | TLBrace) when patternHasInitializer ->
            let! firstDecl = desugarDestructuring state makeDestructDecl
            return! finishClassicFor firstDecl
        | TLBracket | TLBrace ->
            // Destructuring in for-of: for (const [a, b] of arr) or for (const {x, y} of arr)
            ParserThreadState.ForOfTmpCounter <- ParserThreadState.ForOfTmpCounter + 1
            let n = ParserThreadState.ForOfTmpCounter
            let valueTmp = syntheticName "forOfValueTmp" n
            // Always use SVar for loop-internal destructuring temps (re-declared each iteration)
            let makeDecl nm expr = SVar(nm, Some expr)
            let stmts = ResizeArray<Stmt>()
            let! arity = desugarDestructRecursive state makeDecl (EVar valueTmp) stmts
            // An array pattern takes its elements through the iteration protocol.
            arity |> Option.iter (fun count -> stmts.Insert(0, SVar(valueTmp, Some (iterTakeExpr (EVar valueTmp) count))))
            expect state TOf
            let! iterable = parseExpr state
            expect state TRParen
            let! body = parseStmt state
            // A for-of over the iterable itself (lazy, closing); each value is bound
            // to the temp and destructured at the top of the body.
            return SForOf(ForVar valueTmp, iterable, SBlock (List.ofSeq stmts @ [body]))
        | _ ->
            match tryConsumeIdent state with
            | Some name ->
                // Now check: is this for-in, for-of, or regular for?
                match peek state with
                | TIn ->
                    // for-in: for (var x in obj)
                    advance state |> ignore
                    let varDecl =
                        match declKind with
                        | TVar -> ForVar name
                        | TLet -> ForLet name
                        | TConst -> ForConst name
                        | _ -> failwith "unreachable"
                    let! obj = parseExpr state
                    expect state TRParen
                    let! body = parseStmt state
                    return SForIn(varDecl, obj, body)
                | TOf ->
                    advance state |> ignore
                    let! iterable = parseExpr state
                    expect state TRParen
                    let! body = parseStmt state
                    let varDeclOf =
                        match declKind with
                        | TVar -> ForVar name
                        | TLet -> ForLet name
                        | TConst -> ForConst name
                        | _ -> failwith "unreachable"
                    return SForOf(varDeclOf, iterable, body)
                | _ ->
                    // Regular for: for (var x = ...; ...; ...) or multi-var for (var i=0, j=10; ...)
                    let! initExpr = parseOptionalAssignment state
                    return! finishClassicFor (makeDecl name initExpr)
            | None ->
                let info = state.Tokens.[state.Pos]
                return failwithf "parseFor(first-decl): expected variable name, got %A at line %d col %d" info.Token info.Line info.Column
    | TSemi ->
        // for (; cond; incr)
        advance state |> ignore
        return! parseForTail state None
    | TIdent _ ->
        // Could be: for (x in obj), for (x of iterable), or for (expr; cond; incr)
        // Peek ahead: if ident followed by 'in' or 'of', treat as for-in/for-of
        let savedPos = state.Pos
        match advance state with
        | TIdent name when peek state = TIn ->
            // for (x in obj) — existing variable, no declaration
            advance state |> ignore  // consume 'in'
            let! obj = parseExpr state
            expect state TRParen
            let! body = parseStmt state
            return SForIn(ForExisting name, obj, body)
        | TIdent name when peek state = TOf ->
            // for (x of iterable) — existing variable, no declaration
            advance state |> ignore  // consume 'of'
            let! iterable = parseExpr state
            expect state TRParen
            let! body = parseStmt state
            return SForOf(ForExisting name, iterable, body)
        | _ ->
            // Not for-in/for-of — restore position and parse as regular for loop
            state.Pos <- savedPos
            let! initExpr = parseExpr state
            expect state TSemi
            return! parseForTail state (Some (SExpr initExpr))
    | _ ->
        // for (expr; cond; incr) — expression doesn't start with an identifier
        let! initExpr = parseExpr state
        expect state TSemi
        return! parseForTail state (Some (SExpr initExpr))
}

and private parseReturn state =
    expect state TReturn
    if check state TSemi || check state TRBrace || atEnd state then
        matchTok state TSemi |> ignore
        Completed(SReturn None)
    else
        match parseExpr state with
        | Completed expr ->
            matchTok state TSemi |> ignore
            Completed(SReturn(Some expr))
        | _ as task ->
            parseTask.Bind(task, fun expr ->
                matchTok state TSemi |> ignore
                Completed(SReturn(Some expr)))

and private parseThrow state = parseTask {
    expect state TThrow
    let! value = parseExpr state
    matchTok state TSemi |> ignore
    return SThrow value
}

and private parseTryCatch state = parseTask {
    expect state TTry
    let! tryBody = parseBlock state
    let mutable exnVar = ""
    let mutable catchBody = []
    if peek state = TCatch then
        advance state |> ignore
        // Optional catch binding: catch { ... } without (e)
        // A destructured catch parameter - catch ({message}) / catch ([a, b]) - binds
        // the exception to a synthetic name and destructures it at the top of the block.
        let patternStmts = ResizeArray<Stmt>()
        if peek state = TLBrace then
            exnVar <- "unusedErrTmp"
        else
            expect state TLParen
            if peek state = TLBrace || peek state = TLBracket then
                ParserThreadState.DestructTmpCounter <- ParserThreadState.DestructTmpCounter + 1
                let syntheticName = syntheticName "catchParamTmp" ParserThreadState.DestructTmpCounter
                let makeDecl name expr = SLet(name, Some expr)
                let stmts = ResizeArray<Stmt>()
                let! arity = desugarDestructRecursive state makeDecl (EVar syntheticName) stmts
                arity |> Option.iter (fun count ->
                    patternStmts.Add(SExpr(EAssign(EVar syntheticName, iterTakeExpr (EVar syntheticName) count))))
                for s in stmts do patternStmts.Add(s)
                exnVar <- syntheticName
            else
                match advance state with
                | TIdent name -> exnVar <- name
                | _ -> failwith "Expected exception variable name"
            expect state TRParen
        let! body = parseBlock state
        catchBody <- List.ofSeq patternStmts @ body
    let mutable finallyBody = None
    if matchTok state TFinally then
        let! body = parseBlock state
        finallyBody <- Some body
    return STry(tryBody, exnVar, catchBody, finallyBody)
}

/// Parse class declaration and desugar to constructor function + method assignments
/// class Foo { constructor(x) { this.x = x; } getX() { return this.x; } }
/// becomes:
/// function Foo(x) { this.x = x; this.getX = function() { return this.x; }; }
and private parseClassExpr state = parseTask {
    // class expression: class [Name] { ... } → (function() { class [Name] { ... }; return [Name]; })()
    expect state TClass
    let className =
        match peek state with
        | TIdent _ -> match advance state with TIdent n -> n | _ -> ""
        | _ ->
            ParserThreadState.DestructTmpCounter <- ParserThreadState.DestructTmpCounter + 1
            "classExprTmp" + string ParserThreadState.DestructTmpCounter
    let! body = parseClassBody state className
    // Wrap in IIFE that declares the class and returns the constructor
    let stmts =
        match body with
        | SBlock ss
        | SSeq ss -> ss
        | s -> [s]
    return ECall(EFunction(None, [], stmts @ [SReturn(Some (EVar className))]), [])
}

and private parseClassDecl state = parseTask {
    expect state TClass
    let className =
        match advance state with
        | TIdent name -> name
        | _ -> failwith "Expected class name"
    return! parseClassBody state className
}

and private parseClassBody state className = parseTask {
    // The class text starts at the `class` keyword, consumed just before (optionally
    // followed by the name).
    let classStart =
        if state.Pos >= 1 && state.Tokens.[state.Pos - 1].Token = TClass then state.Pos - 1
        elif state.Pos >= 2 && state.Tokens.[state.Pos - 2].Token = TClass then state.Pos - 2
        else -1
    // Optional: extends ParentClass
    let mutable parentClass = None
    if matchTok state TExtends then
        let! parent = parseAssignment state
        parentClass <- Some parent
    let parentClassName =
        match parentClass with
        | Some (EVar name) -> Some name
        | _ -> None

    // Push private scope for this class
    ParserThreadState.PrivateSymbolStack <- ParserThreadState.PrivateSymbolMap :: ParserThreadState.PrivateSymbolStack
    ParserThreadState.PrivateSymbolMap <- Map.empty

    // Parse class body { ... }
    expect state TLBrace
    // Every private name the body declares is in scope in the whole body, before its
    // declaration too (a field initializer #i = this.#c.bind(this) ahead of a method #c(); MDN's
    // script failed with "Private field #c used outside of class body"). Declare them first: a
    // private name at member start at the body's own depth (after `{`, `;`, `}`, static, async, *,
    // an accessor keyword, or first on its line).
    do
        let mutable depth = 0
        let mutable i = state.Pos
        let mutable prev: TokenInfo option = None
        while i < state.Tokens.Length && depth >= 0 do
            let info = state.Tokens.[i]
            match info.Token with
            | TLBrace | TLParen | TLBracket -> depth <- depth + 1
            | TRBrace | TRParen | TRBracket -> depth <- depth - 1
            | TPrivateIdent name when depth = 0 ->
                let atMemberStart =
                    match prev with
                    | None -> true
                    | Some p ->
                        p.Line < info.Line
                        || (match p.Token with
                            | TLBrace | TSemi | TRBrace | TStatic | TAsync | TStar | TIdent _ -> true
                            | _ -> false)
                if atMemberStart then getOrCreatePrivateSymbol name |> ignore
            | TEof -> depth <- -1
            | _ -> ()
            prev <- Some info
            i <- i + 1
    let mutable constructorParams = []
    let mutable constructorBody = []
    let mutable methods: (string * bool * bool * bool * string list * Stmt list) list = []
    let mutable staticMethods: (string * bool * bool * bool * string list * Stmt list) list = []

    let mutable staticFields: (string * Expr) list = []
    let mutable instanceFields: (string * Expr) list = []
    let mutable computedMethods: (Expr * string list * Stmt list) list = []
    // Generator methods (`*name() {}`, `static *name() {}`, `*[expr]() {}`): which of
    // the entries above are generators.
    let mutable generatorMethods: Set<string> = Set.empty
    let mutable generatorStaticMethods: Set<string> = Set.empty
    let mutable generatorComputedMethods: Set<int> = Set.empty
    // Which computed members are `static [expr]() {}`.
    let mutable staticComputedMethods: Set<int> = Set.empty
    // `constructor() {}` was written (an empty body is still an explicit constructor).
    let mutable hasExplicitConstructor = false
    // Private fields/methods: (privateSymbolId, initExpr)
    let mutable privateInstanceFields: (int * Expr) list = []
    // Private methods: installed before any field initializer runs (a field may use one that is
    // declared after it: #i = this.#c.bind(this) ahead of #c() in MDN's script).
    let mutable privateInstanceMethods: (int * Expr) list = []

    while not (check state TRBrace) && not (atEnd state) do
        // Skip semicolons (empty statements in class body)
        if matchTok state TSemi then () else
        let isStatic = matchTok state TStatic
        // A member's own text does not include `static`.
        let memberStart = state.Pos
        let isAsync = matchTok state TAsync
        let isGenerator = matchTok state TStar
        // Async generator methods are stage S6; private generator methods are not
        // wired up. Reject both rather than silently compiling something else.
        if isGenerator && isAsync then failwith "async generator methods are not supported in class bodies"
        if isGenerator && (match peek state with TPrivateIdent _ -> true | _ -> false) then
            failwith "private generator methods are not supported in class bodies"
        // Handle computed method names: [expr]() { ... }
        if peek state = TLBracket then
            advance state |> ignore  // consume [
            let! keyExpr = parseAssignment state
            expect state TRBracket
            let! (parameters, defaultStmts) = parseParametersWithDefaults state
            let! parsedBody = parseBlock state
            let body = parsedBody |> withFunctionSpan state memberStart
            if isGenerator then generatorComputedMethods <- Set.add computedMethods.Length generatorComputedMethods
            if isStatic then staticComputedMethods <- Set.add computedMethods.Length staticComputedMethods
            computedMethods <- computedMethods @ [(keyExpr, parameters, defaultStmts @ body)]
        else
        // Check for private field/method
        let isPrivate = match peek state with TPrivateIdent _ -> true | _ -> false
        let privateSymId: int option = if isPrivate then match advance state with TPrivateIdent pn -> Some (getOrCreatePrivateSymbol pn) | _ -> None else None
        let methodName =
            if isPrivate then "privateDummy"  // dummy, not used
            else
            match advance state with
            | TIdent name -> name
            | TString name -> name
            // Keywords that can be used as method names in class bodies
            | TAsync -> "async" | TOf -> "of" | TIn -> "in"
            | TNew -> "new" | TDelete -> "delete" | TTypeOf -> "typeof"
            | TReturn -> "return" | TThis -> "this" | TInstanceOf -> "instanceof"
            | TLet -> "let" | TConst -> "const"
            | TFrom -> "from" | TAs -> "as" | TImport -> "import" | TExport -> "export"
            | TSuper -> "super" | TExtends -> "extends" | TStatic -> "static"
            | TFunction -> "function" | TVar -> "var"
            | TFor -> "for" | TWhile -> "while" | TDo -> "do"
            | TIf -> "if" | TElse -> "else" | TSwitch -> "switch"
            | TCase -> "case" | TDefault -> "default"
            | TTry -> "try" | TCatch -> "catch" | TFinally -> "finally"
            | TBreak -> "break" | TContinue -> "continue"
            | TThrow -> "throw" | TVoid -> "void"
            | TYield -> "yield" | TAwait -> "await"
            | _ -> failwith "Expected method name in class body"
        // Check for getter/setter: get propName() { ... } / set propName(x) { ... }
        let (actualName, isGetter, isSetter) =
            if not isPrivate && (methodName = "get" || methodName = "set") && (match peek state with TIdent _ | TLParen -> false | _ -> false) then
                (methodName, false, false)
            elif not isPrivate && (methodName = "get" || methodName = "set") && (match peek state with TIdent _ -> true | _ -> false) then
                let propName = match advance state with TIdent n -> n | _ -> ""
                (propName, methodName = "get", methodName = "set")
            else
                (methodName, false, false)
        // Check for class field (= expr or ; or } after name, not method with parentheses)
        if check state TAssign || check state TSemi || check state TRBrace then
            // Class field declaration
            let mutable value = EUndefined
            if matchTok state TAssign then
                let! expr = parseExpr state
                ignore (matchTok state TSemi) // optional semicolon
                value <- expr
            else
                ignore (matchTok state TSemi) // optional semicolon
            match privateSymId with
            | Some id ->
                privateInstanceFields <- privateInstanceFields @ [(id, value)]
            | None ->
                if isStatic then
                    staticFields <- staticFields @ [(actualName, value)]
                else
                    instanceFields <- instanceFields @ [(actualName, value)]
        else
            let! (parameters, defaultStmts) = parseParametersWithDefaults state
            let! parsedBody = parseBlock state
            let body = parsedBody |> withFunctionSpan state memberStart
            let (parameters', body') = injectArguments state memberStart parameters (defaultStmts @ body)
            // Class code is strict: a method called without a receiver sees `this`
            // undefined, not the global object.
            let body' = if actualName = "constructor" then body' else SExpr(EString "use strict") :: body'
            if actualName = "constructor" then
                constructorParams <- parameters'
                constructorBody <- body'
                hasExplicitConstructor <- true
            elif isStatic then
                if isGenerator then generatorStaticMethods <- Set.add actualName generatorStaticMethods
                staticMethods <- staticMethods @ [(actualName, isGetter, isSetter, isAsync, parameters', body')]
            else
                if isGenerator && privateSymId.IsNone then generatorMethods <- Set.add actualName generatorMethods
                match privateSymId with
                | Some id ->
                    // Private method: emit as computed-key field initialized to function
                    let funcExpr = if isAsync then EAsyncFunction(None, parameters', body') else EFunction(None, parameters', body')
                    privateInstanceMethods <- privateInstanceMethods @ [(id, funcExpr)]
                | None ->
                    methods <- methods @ [(actualName, isGetter, isSetter, isAsync, parameters', body')]

    expect state TRBrace
    // The constructor function's text is the whole class.
    constructorBody <- FunctionInfo.withoutSpan constructorBody |> withFunctionSpan state classStart

    // `super`. The parent is never named: the heritage expression is evaluated once, by
    // `classInherit`, and from then on the parent is whatever the class's (or its
    // prototype object's) [[Prototype]] is - which is also what the spec says
    // (GetSuperConstructor, HomeObject.[[GetPrototypeOf]]()).
    //   super(args)        the parent constructor called with this `this`
    //   super.m(args)      the parent's `m` called with this `this`
    //   super.x            a read from the parent
    // The calls are calls with an explicit `this` (Intrinsic.CallWithThis), not
    // `.call` / `.apply` lookups on a function the page handed us.
    let superConstructor = prototypeOfExpr (EVar className)
    let superCalledFlag = "%superCalled"
    let rewriteSuperInBodyWith (inStatic: bool) body =
        match parentClass with
        | Some _ ->
            let superHome =
                if inStatic then superConstructor
                else prototypeOfExpr (EProperty(EVar className, "prototype"))
            let rewrite original rebuilt =
                match original, rebuilt with
                | ExprNode(ECall(EVar "super", _)), ExprNode(ECall(_, args)) ->
                    // A constructor super-call evaluates to `this` after recording the call.
                    ExprNode(EComma
                        [ callWithThis superConstructor EThis args
                          EAssign(EVar superCalledFlag, EBool true)
                          EThis ])
                | ExprNode(ECall(EProperty(EVar "super", method), _)), ExprNode(ECall(_, args)) ->
                    ExprNode(callWithThis (EProperty(superHome, method)) EThis args)
                | ExprNode(ECall(EIndex(EVar "super", _), _)), ExprNode(ECall(EIndex(_, key), args)) ->
                    ExprNode(callWithThis (EIndex(superHome, key)) EThis args)
                | ExprNode(EProperty(EVar "super", prop)), _ ->
                    ExprNode(EProperty(superHome, prop))
                | ExprNode(EIndex(EVar "super", _)), ExprNode(EIndex(_, key)) ->
                    ExprNode(EIndex(superHome, key))
                | _ -> rebuilt
            rewriteStmts rewrite true body
        | None -> body
    let rewriteSuperInBody body = rewriteSuperInBodyWith false body

    // Prepend instance field initializers to constructor body: this.field = value
    let instanceFieldInits =
        instanceFields |> List.map (fun (name, value) ->
            SExpr(EAssign(EProperty(EThis, name), value)))
    // Private field initializers: this[EPrivateSymbol(id)] = value (symbol-keyed)
    let privateFieldInits =
        privateInstanceFields |> List.map (fun (id, value) ->
            SExpr(EAssign(EIndex(EThis, EPrivateSymbol id), value)))
    let privateMethodInits =
        privateInstanceMethods |> List.map (fun (id, value) ->
            SExpr(EAssign(EIndex(EThis, EPrivateSymbol id), value)))
    let fieldInits = privateMethodInits @ instanceFieldInits @ privateFieldInits

    let fullBody =
        match parentClass with
        | Some _ when not hasExplicitConstructor ->
            // The implicit constructor of a derived class, `constructor(...args) {
            // super(...args) }`: every argument is forwarded, as the array the rest
            // parameter already is (no iterator is consulted, as in the spec).
            let restName = ImplicitConstructorArguments
            constructorParams <- ["..." + restName]
            // (`constructorBody` holds nothing but the class's source span here.)
            constructorBody @ fieldInits @ [ SExpr(EBuiltinCall("fn_apply", [superConstructor; EThis; EVar restName])) ]
        | Some _ ->
            // A derived constructor must have called `super(...)` by the time it
            // finishes. (Reading `this` before the call is not detected.)
            [ SVar(superCalledFlag, Some(EBool false)) ]
            @ fieldInits
            @ rewriteSuperInBody constructorBody
            @ [ SIf(
                    EUnary(Not, EVar superCalledFlag),
                    SExpr(intrinsicCall DerivedConstructorCheck [EVar superCalledFlag]),
                    None) ]
        | None ->
            // A class constructor cannot be called without `new`. A derived class
            // gets the same check from the base class its `super(...)` reaches.
            SExpr(intrinsicCall ClassCallCheck [EThis; EVar className])
            :: (fieldInits @ constructorBody)

    // Constructor bodies, including field initializers and generated guards,
    // are class code and therefore strict even without a source directive.
    let fullBody = SExpr(EString "use strict") :: fullBody

    // Members are DEFINED, not assigned: methods are non-enumerable data properties and
    // accessors are accessor properties, on the prototype (instance members) or on the
    // constructor itself (static members). One `classDefineMembers` call defines them
    // all; its argument is a flat array of (kind, key, a, b) groups
    // (LangIntrinsicsRuntime.MemberKind: bit 0 = static, bit 1 = accessor).
    let memberGroup (isStaticMember: bool) (isAccessor: bool) (key: Expr) (first: Expr) (second: Expr) =
        let kind = (if isStaticMember then 1 else 0) ||| (if isAccessor then 2 else 0)
        [ ENumber(float kind); key; first; second ]
    let methodGroups (inStatic: bool) (members: (string * bool * bool * bool * string list * Stmt list) list) (generators: Set<string>) =
        [ for (name, isGetter, isSetter, isAsyncMethod, parameters, body) in members do
            if not isGetter && not isSetter then
                let body' = rewriteSuperInBodyWith inStatic body
                let funcExpr =
                    if generators.Contains name then EGeneratorFunction(None, parameters, body')
                    elif isAsyncMethod then EAsyncFunction(None, parameters, body')
                    else EFunction(None, parameters, body')
                yield! memberGroup inStatic false (EString name) funcExpr EUndefined ]
    /// One group per accessor name, carrying the getter and/or the setter.
    let accessorGroups (inStatic: bool) (members: (string * bool * bool * bool * string list * Stmt list) list) =
        let accessorMap = System.Collections.Generic.Dictionary<string, Stmt list option * (string list * Stmt list) option>()
        let order = System.Collections.Generic.List<string>()
        for (name, isGetter, isSetter, _, parameters, body) in members do
            if isGetter || isSetter then
                let body' = rewriteSuperInBodyWith inStatic body
                let prev =
                    if accessorMap.ContainsKey(name) then accessorMap.[name]
                    else
                        order.Add name
                        (None, None)
                if isGetter then accessorMap.[name] <- (Some body', snd prev)
                else accessorMap.[name] <- (fst prev, Some(parameters, body'))
        [ for name in order do
            let (getterBody, setterData) = accessorMap.[name]
            let getter =
                match getterBody with
                | Some gb -> EFunction(None, [], gb)
                | None -> EUndefined
            let setter =
                match setterData with
                | Some(sp, sb) -> EFunction(None, sp, sb)
                | None -> EUndefined
            yield! memberGroup inStatic true (EString name) getter setter ]
    let computedGroups =
        computedMethods
        |> List.mapi (fun index (keyExpr, parameters, body) ->
            let inStatic = staticComputedMethods.Contains index
            let body' = rewriteSuperInBodyWith inStatic body
            let funcExpr =
                if generatorComputedMethods.Contains index then EGeneratorFunction(None, parameters, body')
                else EFunction(None, parameters, body')
            memberGroup inStatic false keyExpr funcExpr EUndefined)
        |> List.concat

    // Static members live on the constructor. `this` inside one is the constructor it
    // was called on, and a subclass finds them through its [[Prototype]] (set by
    // `classInherit`).
    let memberGroups =
        methodGroups false methods generatorMethods
        @ accessorGroups false methods
        @ computedGroups
        @ methodGroups true staticMethods generatorStaticMethods
        @ accessorGroups true staticMethods
    let memberStmts =
        if memberGroups.IsEmpty then []
        else [ SExpr(intrinsicCall ClassDefineMembers [EVar className; EArray memberGroups]) ]

    // The heritage: evaluated here, once. `classInherit` links the prototype objects
    // (so `new B() instanceof A`) and the constructors (static members are inherited,
    // and `super` finds the parent).
    let inheritStmts =
        match parentClass with
        | Some parent -> [ SExpr(intrinsicCall ClassInherit [EVar className; parent]) ]
        | None -> []

    // Static field initializers: ClassName.field = value
    let staticFieldStmts =
        staticFields |> List.map (fun (name, value) ->
            SExpr(EAssign(EProperty(EVar className, name), value)))

    // Private names are represented directly by their ids in expressions; the
    // corresponding parser-generated declarations are local temporaries.
    let privateSymbolDecls =
        ParserThreadState.PrivateSymbolMap |> Map.toList |> List.map (fun (_name, id) ->
            SSyntheticDecl(sprintf "%%%%private_%d" id, ENumber(float id)))

    // Pop private scope
    match ParserThreadState.PrivateSymbolStack with
    | outer :: rest ->
        ParserThreadState.PrivateSymbolMap <- outer
        ParserThreadState.PrivateSymbolStack <- rest
    | [] ->
        ParserThreadState.PrivateSymbolMap <- Map.empty

    let allStmts =
        privateSymbolDecls
        @ [SFunction(className, constructorParams, fullBody)]
        @ inheritStmts
        @ memberStmts
        @ staticFieldStmts

    match allStmts with
    | [single] -> return single
    | _ -> return SSeq(allStmts)
}

let private parseSource moduleUrl (input: string) : Program =
    resetParserState ()
    let profile = System.Environment.GetEnvironmentVariable("JS_PARSER_PROFILE") = "1"
    let start = if profile then Stopwatch.GetTimestamp() else 0L
    let tokens = Lexer.tokenizeArray input
    let tokenizeDone = if profile then Stopwatch.GetTimestamp() else 0L
    let state = createWithInputArray tokens input
    state.ModuleUrl <- moduleUrl
    let program = parseRun (manyUntilParse state TEof parseStmt)
    if profile then
        let parseDone = Stopwatch.GetTimestamp()
        let toUs ticks = ticks * 1000000L / Stopwatch.Frequency
        eprintfn
            "[parser-profile] len=%d tokens=%d tokenize=%dus ast=%dus total=%dus stmts=%d"
            input.Length
            tokens.Length
            (toUs (tokenizeDone - start))
            (toUs (parseDone - tokenizeDone))
            (toUs (parseDone - start))
            program.Length
    if not state.UsesImportMeta then program
    else
        let metadata = intrinsicCall DefineData [EBuiltinCall("obj_create", [ENull]); EString "url"; EString moduleUrl.Value]
        afterDirectives [SSyntheticDecl("%importMeta", metadata)] program

let parse input = parseSource ValueNone input

/// Import metadata is scoped to the source module, including inside nested functions.
let parseModule url input = parseSource (ValueSome url) input
