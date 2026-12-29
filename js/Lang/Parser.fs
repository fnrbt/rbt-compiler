/// JavaScript parser (recursive descent with factored patterns)
module Js.Lang.Parser

open Js.Lang.Ast
open Js.Lang.Lexer
open System
open System.Collections.Generic
open System.Diagnostics

/// Most scope summaries have zero or one name in each set. Keep the first
/// inline and preserve encounter order when exporting a deferred body.
type internal ScopeNames() =
    let mutable first: string = null
    let mutable others: HashSet<string> = null

    member _.Add(name: string) =
        if isNull first then first <- name
        elif first <> name then
            if isNull others then others <- HashSet<string>(StringComparer.Ordinal)
            others.Add name |> ignore

    member _.Contains(name: string) = first = name || (not (isNull others) && others.Contains name)

    member _.ForwardFree(bound: ScopeNames, target: ScopeNames) =
        if not (isNull first) && not (bound.Contains first) then target.Add first
        if not (isNull others) then
            for name in others do
                if not (bound.Contains name) then target.Add name

    member _.ToList() =
        if isNull first then []
        elif isNull others then [first]
        else first :: List.ofSeq others

    member _.DrainFree(bound: ScopeNames) =
        let tail =
            if isNull others then []
            else
                others.RemoveWhere(fun name -> bound.Contains name) |> ignore
                List.ofSeq others
        if isNull first || bound.Contains first then tail else first :: tail

[<AllowNullLiteral>]
type ParseScope(parent: ParseScope, isFunction: bool) =
    member _.Parent = parent
    member _.IsFunction = isFunction
    member val internal Bound = ScopeNames()
    member val DeclaresArgumentsFunction = false with get, set
    member val internal References = ScopeNames()
    member val internal Assigned = ScopeNames()
    member val HasPatternAssign = false with get, set

/// The directive prologue decides whether an otherwise sloppy signature is
/// legal. Keep bound names (including destructured names), not parameter ASTs.
[<AllowNullLiteral>]
type ParameterHeader(name: string option, unique: bool) =
    let restricted = function
        | "eval" | "arguments" | "implements" | "interface" | "let" | "package"
        | "private" | "protected" | "public" | "static" | "yield" -> true
        | _ -> false
    let mutable first: string = null
    let mutable others: HashSet<string> = null
    let mutable repeated: string = null
    let mutable restrictedName = match name with Some n when restricted n -> n | _ -> null
    member val NonSimple = false with get, set
    member val Unique = unique with get, set
    member _.Bind(n: string) =
        if restricted n then restrictedName <- n
        if isNull first then first <- n
        elif n = first then repeated <- n
        else
            if isNull others then others <- HashSet<string>(StringComparer.Ordinal)
            if not (others.Add n) then repeated <- n
    member _.RestrictedName = restrictedName
    member _.Repeated = repeated
    member _.Contains(n: string) = first = n || (not (isNull others) && others.Contains n)

[<Struct>]
type DeclarationRole = VarBinding | LexicalBinding | SloppyBlockFunction | SimpleCatch

/// One source declaration region, independent of which grammar output is being
/// built. Var declarations cross blocks, never a function boundary. Most blocks
/// have at most one distinct declaration and need no dictionary.
[<AllowNullLiteral>]
type DeclarationRegion(parent: DeclarationRegion, parameters: ParameterHeader, moduleCode: bool) =
    let mutable first: string = null
    let mutable firstRole = VarBinding
    let mutable others: Dictionary<string,DeclarationRole> = null
    member _.Parent = parent
    member _.Parameters = parameters
    member _.ModuleCode = moduleCode
    member _.Record(name: string, role: DeclarationRole) =
        if isNull first then
            first <- name
            firstRole <- role
            ValueNone
        elif name = first then ValueSome firstRole
        else
            if isNull others then others <- Dictionary(StringComparer.Ordinal)
            match others.TryGetValue name with
            | true, previous -> ValueSome previous
            | _ -> others.Add(name,role); ValueNone

type ParserState = {
    Tokens: TokenInfo array
    BaseOffset: int
    Limit: int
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
    LazyPreparse: bool
    mutable Scope: ParseScope
    mutable Header: ParameterHeader
    mutable Declarations: DeclarationRegion
    mutable Children: ResizeArray<DeferredBody>
    mutable SavedChildren: DeferredBody[]
    mutable SavedChildCursor: int
    mutable HasDirectEval: bool
    mutable UsesThis: bool
    mutable HasAwait: bool
    /// Functions (of any kind) being parsed around the current token: 0 at the top level.
    mutable FunctionDepth: int
    /// Module code has an `await` (or `for await`) outside every function: the module is
    /// evaluated as an async function (ModuleLoader, top-level await).
    mutable TopLevelAwait: bool
    mutable ProbablyIife: bool
    mutable DeferredBodies: int
    mutable DeferredBodyUnits: int
    mutable Strict: bool
    /// Shorthand properties with an initializer (`{ a = 1 }`, CoverInitializedName) not
    /// yet taken by an assignment pattern: one left over when an expression that cannot
    /// still become a pattern ends is a SyntaxError.
    mutable CoverPending: int
    /// The next parseAssignment parses an element of an array or object literal, which
    /// may still turn out to be (part of) a pattern.
    mutable CoverAllowed: bool
    /// Iterator records of destructuring assignments in expression position that may
    /// suspend (an `await` or `yield` in the pattern) and must close their iterators on
    /// an abrupt completion: the statement that contains them takes them
    /// (SIteratorGuard around it, `parseStmt`), or a concise arrow body.
    GuardRecords: ResizeArray<string>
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

let private deferParse (body: unit -> Parse<'T>) =
    Deferred(fun continuation -> resumeNext body continuation ())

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

[<Literal>]
let private maxProductionDepth = 64

[<AbstractClass; Sealed>]
type private ProductionDepth =
    [<System.ThreadStatic; DefaultValue>]
    static val mutable private depth: int
    static member Depth
        with get () = ProductionDepth.depth
        and set value = ProductionDepth.depth <- value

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

    // Keep a grammar body as a thunk. Only starting a deferred computation
    // needs a trampoline step; sequencing and loop guards already order it.
    member _.Delay(body: unit -> Parse<'T>) = body
    member _.Run(body: unit -> Parse<'T>) : Parse<'T> =
        if ProductionDepth.Depth >= maxProductionDepth then deferParse body
        else
            ProductionDepth.Depth <- ProductionDepth.Depth + 1
            try
                match body() with
                | Completed _ as c -> c
                | pending -> Completed(parseRun pending)
            finally
                ProductionDepth.Depth <- ProductionDepth.Depth - 1

    member this.Zero() = this.Return()
    member this.Combine(first: Parse<unit>, second: unit -> Parse<'T>) =
        this.Bind(first, second)

    member _.While(guard: unit -> bool, body: unit -> Parse<unit>) : Parse<unit> =
        let syncLoop () =
            let mutable running = true
            let mutable deferred = ValueNone
            while running && guard() do
                match body() with
                | Completed () -> ()
                | Deferred resume | Suspended resume ->
                    running <- false
                    deferred <- ValueSome resume
            deferred
        match syncLoop() with
        | ValueNone -> Completed ()
        | ValueSome firstResume ->
            Deferred(fun continuation ->
                let rec continueLoop () =
                    match syncLoop() with
                    | ValueNone -> continuation ()
                    | ValueSome nextResume -> ResumeParse(fun () -> nextResume continueLoop)
                ResumeParse(fun () -> firstResume continueLoop))

    member _.For(items: seq<'T>, body: 'T -> Parse<unit>) : Parse<unit> =
        let cursor = items.GetEnumerator()
        let syncLoop () =
            let mutable deferred = ValueNone
            try
                let mutable running = true
                while running && cursor.MoveNext() do
                    match body cursor.Current with
                    | Completed () -> ()
                    | Deferred resume | Suspended resume ->
                        running <- false
                        deferred <- ValueSome resume
            with _ ->
                cursor.Dispose()
                reraise()
            if deferred.IsNone then cursor.Dispose()
            deferred
        match syncLoop() with
        | ValueNone -> Completed ()
        | ValueSome firstResume ->
            Deferred(fun continuation ->
                let rec continueLoop () =
                    match syncLoop() with
                    | ValueNone -> continuation ()
                    | ValueSome nextResume -> ResumeParse(fun () -> nextResume continueLoop)
                ResumeParse(fun () -> firstResume continueLoop))

let private parseTask = ParseBuilder()

let private parseProduction = parseTask

let private createState tokens baseOffset limit input lazyPreparse =
    { Tokens = tokens; BaseOffset = baseOffset; Limit = limit; Pos = baseOffset; OriginalInput = input; SourceId = -1
      ModuleUrl = ValueNone; UsesImportMeta = false; MatchingParens = null; ArgumentsTokens = null
      LazyPreparse = lazyPreparse; Scope = null; Header = null; Children = ResizeArray(); SavedChildren = Array.empty; SavedChildCursor = 0
      Declarations = DeclarationRegion(null,null,false)
      Strict = false; HasDirectEval = false; UsesThis = false; HasAwait = false; FunctionDepth = 0; TopLevelAwait = false; ProbablyIife = false; DeferredBodies = 0; DeferredBodyUnits = 0
      CoverPending = 0; CoverAllowed = false; GuardRecords = ResizeArray() }
let create (tokens: TokenInfo list) =
    let arr = Array.ofList tokens
    createState arr 0 arr.Length "" false

let createWithInputArray (tokens: TokenInfo array) (input: string) =
    createState tokens 0 tokens.Length input false

/// The arrow probe only needs the close of its opening parenthesis. Cache all
/// pairs on first use so a run of nested groups never rescans the same prefix.
/// Match the original probe's token-level parentheses (including those inside
/// defaults); parameter grammar still validates brackets, braces, and contents.
let private matchingParen state opening =
    if isNull state.MatchingParens then
        let len = max 0 (state.Limit - state.BaseOffset)
        let matches = Array.create len -1
        let opens = System.Collections.Generic.Stack<int>()
        let children = state.SavedChildren
        let mutable childIdx = 0
        let mutable i = state.BaseOffset
        while i < state.Limit do
            while childIdx < children.Length && children.[childIdx].StartToken < i do
                childIdx <- childIdx + 1
            if childIdx < children.Length && children.[childIdx].StartToken = i then
                i <- children.[childIdx].EndToken
                childIdx <- childIdx + 1
            else
                match state.Tokens.[i].Token with
                | TLParen -> opens.Push i
                | TRParen when opens.Count > 0 ->
                    matches.[opens.Pop() - state.BaseOffset] <- i
                | _ -> ()
                i <- i + 1
        state.MatchingParens <- matches
    let rel = opening - state.BaseOffset
    if rel < 0 || rel >= state.MatchingParens.Length then -1
    else state.MatchingParens.[rel]

/// A negative token witness avoids traversing a function AST. The index is
/// shared by overlapping nested functions and defaults.
let private mayUseArguments state start =
    if isNull state.ArgumentsTokens then
        let positions = ResizeArray<int>()
        let children = state.SavedChildren
        let mutable childIdx = 0
        let mutable i = state.BaseOffset
        while i < state.Limit do
            while childIdx < children.Length && children.[childIdx].StartToken < i do
                childIdx <- childIdx + 1
            if childIdx < children.Length && children.[childIdx].StartToken = i then
                let child = children.[childIdx]
                if child.UsesArguments || child.HasDirectEval then
                    positions.Add i
                i <- child.EndToken
                childIdx <- childIdx + 1
            else
                match state.Tokens.[i].Token with
                | TIdent "arguments" | TIdent "eval" -> positions.Add i
                | _ -> ()
                i <- i + 1
        state.ArgumentsTokens <- positions.ToArray()
    let positions = state.ArgumentsTokens
    let mutable index = System.Array.BinarySearch(positions, start)
    if index < 0 then index <- ~~~index
    index < positions.Length && positions.[index] < state.Pos

[<AbstractClass; Sealed>]
type private ParserThreadState =
    [<System.ThreadStatic; DefaultValue>]
    static val mutable private privateScopeCounter: int
    /// Maps private field name -> unique int ID for the current class being parsed.
    [<System.ThreadStatic; DefaultValue>]
    static val mutable private privateSymbolMap: Map<string, int>
    /// Stack of private symbol maps for nested classes.
    [<System.ThreadStatic; DefaultValue>]
    static val mutable private privateSymbolStack: Map<string, int> list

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

let private resolvePrivateIdent (name: string) =
    match Map.tryFind name ParserThreadState.PrivateSymbolMap with
    | Some id -> id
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
        | Some id -> id
        | None -> failwithf "Private field #%s used outside of class body" name

let private atEnd state =
    state.Pos >= state.Limit || state.Tokens.[state.Pos].Token = TEof

let private peek state =
    if state.Pos >= state.Limit then TEof
    else state.Tokens.[state.Pos].Token

let private currentTokenInfo state =
    if state.Limit <= 0 || state.Tokens.Length = 0 then
        { Token = TEof; Line = 1; Column = 1; Offset = 0; EndOffset = 0 }
    elif state.Pos < state.Limit then
        state.Tokens.[state.Pos]
    elif state.Limit < state.Tokens.Length then
        { state.Tokens.[state.Limit] with Token = TEof }
    else
        let last = state.Tokens.[state.Limit - 1]
        if last.Token = TEof then last
        else { last with Token = TEof; Offset = last.EndOffset; EndOffset = last.EndOffset }

let private failAt state message =
    let info = currentTokenInfo state
    failwithf "%s at line %d, column %d near %A" message info.Line info.Column info.Token

let private advance state =
    let tok = peek state
    state.Pos <- state.Pos + 1
    tok

let private check state tok = peek state = tok

let mutable private anonymousTemplateSites = 0

/// The arguments array of a function whose parameters are mapped to it (injectArguments):
/// a compiler name (`%` cannot appear in an identifier), so a nested function reaches the
/// outer function's array, not its own `arguments`.
let [<Literal>] private MappedArgumentsName = "%mappedArguments"

/// parseDeferredBody, set once it is defined: the mapped-arguments rewrite materializes a
/// deferred body that names a parameter.
let private deferredBodyMaterializer : (DeferredBody -> Stmt list) ref = ref (fun _ -> invalidOp "deferred body materializer not set")

/// The key of a tagged template's site (GetTemplateObject caches one template object per
/// site): the source id and the offset of its first token, the same for every parse of
/// the source (a deferred body is parsed again at each lowering). Each `eval` registers
/// its source anew, so its sites are new ones.
let private templateSiteKey state (tokenIndex: int) =
    if state.OriginalInput.Length = 0 || tokenIndex >= state.Limit then
        EString(sprintf "u%d" (System.Threading.Interlocked.Increment(&anonymousTemplateSites)))
    else
        if state.SourceId < 0 then state.SourceId <- Js.Runtime.FuncTable.registerSource state.OriginalInput
        EString(sprintf "%d:%d" state.SourceId state.Tokens.[tokenIndex].Offset)

/// Function metadata travels from the parser to the lowering as directive-like
/// statements at the top level of the function body (Ast.FunctionInfo): the formal
/// parameter count (`length`) and the source span (Function.prototype.toString).
/// `startTok` is the index of the function's first token; the span ends with the
/// token consumed last.
let private withFunctionSpan state (startTok: int) (body: Stmt list) : Stmt list =
    if state.OriginalInput.Length = 0 || startTok < 0 || startTok >= state.Limit || state.Pos <= startTok then body
    else
        if state.SourceId < 0 then state.SourceId <- Js.Runtime.FuncTable.registerSource state.OriginalInput
        let startOffset = state.Tokens.[startTok].Offset
        let endOffset = state.Tokens.[min (state.Pos - 1) (state.Limit - 1)].EndOffset
        FunctionInfo.spanStmt state.SourceId startOffset endOffset :: body

let private checkAt state offset tok =
    let index = state.Pos + offset
    index < state.Limit && state.Tokens.[index].Token = tok

let private matchTok state tok =
    if check state tok then
        advance state |> ignore
        true
    else false

let private expect state tok =
    if not (matchTok state tok) then
        failAt state (sprintf "Expected %A but got %A" tok (peek state))

// IdentifierReference/BindingIdentifier and IdentifierName are different
// productions: `break` names a property, not a variable in a shorthand.
let private tryIdent = function
    // A name with a leading backslash is a reserved word spelled with an escape (or an
    // escape of no identifier character): no identifier (Lexer.readIdent).
    | TIdent n when n.Length > 0 && n.[0] = '\\' -> ValueNone
    | TIdent n -> ValueSome n
    | TFrom -> ValueSome "from" | TAs -> ValueSome "as" | TOf -> ValueSome "of"
    | TStatic -> ValueSome "static" | TUndefined -> ValueSome "undefined"
    | TAsync -> ValueSome "async" | TAwait -> ValueSome "await"
    | TLet -> ValueSome "let" | TYield -> ValueSome "yield"
    | _ -> ValueNone

let private tryConsumeIdent state =
    match tryIdent (peek state) with
    | ValueSome name -> advance state |> ignore; Some name
    | ValueNone -> None

// Class definitions are strict, including their binding identifier.
let private tryConsumeClassName state =
    match peek state with
    | TStatic | TLet | TYield | TAwait -> None
    | _ -> tryConsumeIdent state

let private tryIdentifierName = function
    | TVar -> ValueSome "var" | TConst -> ValueSome "const" | TFunction -> ValueSome "function"
    | TReturn -> ValueSome "return" | TIf -> ValueSome "if" | TElse -> ValueSome "else"
    | TWhile -> ValueSome "while" | TFor -> ValueSome "for" | TDo -> ValueSome "do"
    | TIn -> ValueSome "in" | TTrue -> ValueSome "true" | TFalse -> ValueSome "false"
    | TNull -> ValueSome "null" | TNew -> ValueSome "new" | TThis -> ValueSome "this"
    | TTypeOf -> ValueSome "typeof" | TVoid -> ValueSome "void" | TBreak -> ValueSome "break"
    | TContinue -> ValueSome "continue" | TThrow -> ValueSome "throw" | TTry -> ValueSome "try"
    | TCatch -> ValueSome "catch" | TSwitch -> ValueSome "switch" | TCase -> ValueSome "case"
    | TDefault -> ValueSome "default" | TFinally -> ValueSome "finally" | TClass -> ValueSome "class"
    | TExtends -> ValueSome "extends" | TSuper -> ValueSome "super" | TInstanceOf -> ValueSome "instanceof"
    | TDelete -> ValueSome "delete" | TImport -> ValueSome "import" | TExport -> ValueSome "export"
    | TIdent n when n.Length > 1 && n.[0] = '\\' -> ValueSome(n.Substring 1)
    | tok -> tryIdent tok

let private consumeIdentifierName state =
    match tryIdentifierName (peek state) with
    | ValueSome name -> advance state |> ignore; name
    | ValueNone -> failAt state "Expected identifier name"

let private isLiteralPropertyName = function
    | TString _ | TNumber _ -> true
    | tok -> (tryIdentifierName tok).IsSome

let private consumeLiteralPropertyName state =
    match peek state with
    | TString name -> advance state |> ignore; name
    | TNumber n -> advance state |> ignore; Js.Runtime.NumberFormat.toJsString n
    | _ -> consumeIdentifierName state

// Escapes are decoded in identifier tokens. They can spell a property name,
// but not the grammar terminals `get`, `set`, `static`, or `async`.
let private isUnescapedWord length (info: TokenInfo) = info.EndOffset - info.Offset = length

let private isAccessorPrefix info =
    match info.Token with
    | TIdent "get" | TIdent "set" -> isUnescapedWord 3 info
    | _ -> false

[<Struct>]
type private PrimaryAtom =
    | NumberAtom of number: float
    | StringAtom of text: string
    | BoolAtom of boolean: bool
    | NullAtom
    | UndefinedAtom
    | IdentifierAtom of name: string

let private tryPrimaryAtom = function
    | TNumber n -> ValueSome(NumberAtom n)
    | TString s -> ValueSome(StringAtom s)
    | TTrue -> ValueSome(BoolAtom true)
    | TFalse -> ValueSome(BoolAtom false)
    | TNull -> ValueSome NullAtom
    | TUndefined -> ValueSome UndefinedAtom
    | TIdent name when name.Length > 0 && name.[0] = '\\' -> ValueNone
    | TIdent name -> ValueSome(IdentifierAtom name)
    | _ -> ValueNone

// ============================================================================
// Combinators
// ============================================================================

/// Precedence is explicit so a single iterative pass handles all binary
/// operators. Higher numbers bind more tightly; each tier associates left.
let private tryBinaryOp = function
    | TStar -> ValueSome(struct(Mul, 10))
    | TSlash -> ValueSome(struct(Div, 10))
    | TPercent -> ValueSome(struct(Mod, 10))
    | TPlus -> ValueSome(struct(Add, 9))
    | TMinus -> ValueSome(struct(Sub, 9))
    | TLeftShift -> ValueSome(struct(Shl, 8))
    | TRightShift -> ValueSome(struct(Shr, 8))
    | TUnsignedRightShift -> ValueSome(struct(UShr, 8))
    | TLt -> ValueSome(struct(Lt, 7))
    | TGt -> ValueSome(struct(Gt, 7))
    | TLe -> ValueSome(struct(Le, 7))
    | TGe -> ValueSome(struct(Ge, 7))
    | TIn -> ValueSome(struct(In, 7))
    | TInstanceOf -> ValueSome(struct(InstanceOf, 7))
    | TEq -> ValueSome(struct(Eq, 6))
    | TNe -> ValueSome(struct(Ne, 6))
    | TStrictEq -> ValueSome(struct(StrictEq, 6))
    | TStrictNe -> ValueSome(struct(StrictNe, 6))
    | TBitAnd -> ValueSome(struct(BitAnd, 5))
    | TBitXor -> ValueSome(struct(BitXor, 4))
    | TBitOr -> ValueSome(struct(BitOr, 3))
    | TAnd -> ValueSome(struct(And, 2))
    | TOr -> ValueSome(struct(Or, 1))
    | TQuestionQuestion -> ValueSome(struct(NullCoalesce, 0))
    | _ -> ValueNone

let private traceDeferredBodies = Environment.GetEnvironmentVariable("JS_LAZY_PREPARSE_TRACE") = "1"

let private traceDeferredBody event (span: DeferredBody) =
    eprintfn "[lazy-preparse-trace] event=%s sourceUtf16=%d start=%d finish=%d"
        event span.Source.Length span.Start span.Finish

let private summarizing state = not (isNull state.Scope)
let private noteReference state name =
    if summarizing state then state.Scope.References.Add name
let private noteAssign state name =
    if summarizing state then state.Scope.Assigned.Add name
let private notePatternAssign state =
    if summarizing state then state.Scope.HasPatternAssign <- true
let private bindName state name =
    if summarizing state then state.Scope.Bound.Add name
let private bindVar state name =
    if summarizing state then
        let mutable scope = state.Scope
        while not scope.IsFunction do scope <- scope.Parent
        scope.Bound.Add name

let private declarationConflict state name =
    failAt state (sprintf "SyntaxError: identifier '%s' has already been declared" name)

let private registerLexical state name role =
    let region = state.Declarations
    if not (isNull region.Parameters) && region.Parameters.Contains name then declarationConflict state name
    match region.Record(name,role) with
    | ValueNone -> ()
    | ValueSome SloppyBlockFunction when role = SloppyBlockFunction -> ()
    | _ -> declarationConflict state name

let private declareLexical state name =
    registerLexical state name LexicalBinding
    bindName state name

let private registerVar state name =
    let mutable region = state.Declarations
    while not (isNull region) do
        match region.Record(name,VarBinding) with
        | ValueSome VarBinding -> region <- null // this var already crossed all ancestors
        | ValueNone | ValueSome SimpleCatch -> region <- region.Parent
        | _ -> declarationConflict state name
let private pushScope state isFunction = state.Scope <- ParseScope(state.Scope, isFunction)
let private finishLexicalScope state =
    let scope = state.Scope
    let parent = scope.Parent
    state.Scope <- parent
    scope.References.ForwardFree(scope.Bound, parent.References)
    scope.Assigned.ForwardFree(scope.Bound, parent.Assigned)
    if scope.HasPatternAssign then parent.HasPatternAssign <- true

let private bindParameter state name =
    state.Header.Bind name
    bindName state name

let private validateParameterHeader state hasStrictDirective =
    let header = state.Header
    if hasStrictDirective && header.NonSimple then
        failAt state "SyntaxError: 'use strict' directive with non-simple parameters"
    if state.Strict && not (isNull header.RestrictedName) then
        failAt state (sprintf "SyntaxError: invalid strict binding '%s'" header.RestrictedName)
    if (state.Strict || header.NonSimple || header.Unique) && not (isNull header.Repeated) then
        failAt state (sprintf "SyntaxError: duplicate parameter '%s'" header.Repeated)

/// Defaults and body share a parameter environment. A nested ordinary function
/// owns its `arguments` and receiver; arrows inherit both from their creator.
/// An `await` of module code outside every function makes the module async.
let private noteAwait state =
    if state.FunctionDepth = 0 && state.ModuleUrl.IsSome then state.TopLevelAwait <- true

/// Whether the module the last parseModule call parsed has top-level await.
let mutable lastModuleHasTopLevelAwait = false

let private parseFunctionHeaderScope state name isArrow parse = parseTask {
    let outerHeader = state.Header
    state.Header <- ParameterHeader(name, isArrow)
    let lightweight = summarizing state
    let outerThis, outerAwait = state.UsesThis, state.HasAwait
    if lightweight then
        pushScope state true
        Option.iter (bindName state) name
        if not isArrow then bindName state "arguments"
        state.UsesThis <- false
        state.HasAwait <- false
    state.FunctionDepth <- state.FunctionDepth + 1
    let! result = parse()
    state.FunctionDepth <- state.FunctionDepth - 1
    state.Header <- outerHeader
    if lightweight then
        finishLexicalScope state
        state.UsesThis <- outerThis || (isArrow && state.UsesThis)
        state.HasAwait <- outerAwait || (isArrow && state.HasAwait)
    return result
}

/// The cover grammar needs only these attributes in a cold body: whether an
/// expression can be assigned to, nested in a destructuring assignment, or
/// used as the callee of a direct eval. No expression tree is retained.
type private TargetShape =
    | ValueShape
    | NameShape of string
    | EvalShape
    | MemberShape
    | PatternShape of valid: bool
    | DefaultShape
    | UndefinedShape

[<Struct>]
type private ParsedExpr = Tree of expr: Expr | Shape of shape: TargetShape
let private tree = function Tree e -> e | Shape _ -> invalidOp "Scope parse has no expression tree"
let private tryTree = function Tree e -> Some e | Shape _ -> None
let inline private buildAs state shape make =
    if summarizing state then Shape shape else Tree(make())
let inline private buildExpr state make = buildAs state ValueShape make
let private refExpr state name =
    if summarizing state then
        noteReference state name
        Shape(if name = "eval" then EvalShape else NameShape name)
    else Tree(EVar name)

let private patternElement = function
    | Shape(NameShape _ | EvalShape | MemberShape | DefaultShape | PatternShape true) -> true
    | Shape _ -> false
    | Tree _ -> true // The eager destructuring expansion checks the actual nodes.
let private assignable = function
    | Tree e -> Expr.isLValue e
    | Shape(NameShape _ | EvalShape | MemberShape) -> true
    | Shape _ -> false

let private checkUnaryTarget state op expr =
    match op, expr with
    | (PreInc | PreDec | PostInc | PostDec), _ when not (assignable expr) -> failAt state "Invalid update target"
    | (PreInc | PreDec | PostInc | PostDec), Shape(NameShape name) -> noteAssign state name
    | (PreInc | PreDec | PostInc | PostDec), Shape EvalShape -> noteAssign state "eval"
    | Delete, (Shape(NameShape _ | EvalShape) | Tree(EVar _)) when state.Strict ->
        failAt state "SyntaxError: deleting an unqualified identifier in strict mode"
    | _ -> ()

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

/// A call of an engine intrinsic (Ast.Intrinsic): reached through a runtime-context
/// slot, not through any binding or property the page can see or replace.
let private intrinsicCall (intrinsic: Intrinsic) (args: Expr list) : Expr =
    ECall(EIntrinsic intrinsic, args)

/// A binary expression; `#x in obj` is the private-name brand check.
let private binaryExpr (op: BinOp) (left: Expr) (right: Expr) : Expr =
    match op, left with
    | In, EPrivateSymbol id -> intrinsicCall PrivateHas [right; EVar(privateNameBinding id)]
    | _ -> EBinary(op, left, right)

/// Only an ordinary call whose reference is the identifier `eval` is a
/// candidate. Member, comma and optional calls retain the normal call form.
/// The runtime checks the callee's identity after evaluating the arguments.
let private sourceCall state callee args =
    match callee with
    | Tree(EVar "eval" as e) -> Tree(intrinsicCall DirectEval [e; EThis; ENull; EArray args])
    | Tree e -> Tree(ECall(e, args))
    | Shape EvalShape ->
        state.HasDirectEval <- true
        state.UsesThis <- true
        noteReference state "arguments"
        Shape ValueShape
    | Shape _ -> Shape ValueShape

// Parser-generated initializers must not hide "use strict" or other directives.
let private afterDirectives initializers body =
    let mutable rest = body
    let directives = ResizeArray<Stmt>()
    let mutable inPrefix = true
    while inPrefix do
        match rest with
        | ((SUseStrict | SExpr(EString _)) as directive) :: tail ->
            directives.Add directive
            rest <- tail
        | _ -> inPrefix <- false
    List.ofSeq directives @ initializers @ rest

/// `fn` called with an explicit `this` - what `fn.call(thisArg, ...args)` means when
/// nobody has touched `Function.prototype.call` or given `fn` a `call` of its own.
let private callWithThis (fn: Expr) (thisArg: Expr) (args: Expr list) : Expr =
    ECall(EIntrinsic CallWithThis, fn :: thisArg :: args)

/// A derived class constructor's `this`: a variable, because `super(...)` binds it to the
/// object the parent constructor returned. `%` cannot start an identifier.
let [<Literal>] private DerivedThis = "%this"
let [<Literal>] private DerivedSuperResult = "%superResult"
/// The derived class's instance field initializer function (or undefined),
/// run by `super(...)` on the bound `this`.
let [<Literal>] private DerivedFieldInit = "%fieldInit"

/// `typeof x === 'object' && x !== null || typeof x === 'function'` (x is evaluated more than once)
let private isObjectExpr (x: Expr) =
    EBinary(Or,
        EBinary(And, EBinary(StrictEq, EUnary(TypeOf, x), EString "object"), EBinary(StrictNe, x, ENull)),
        EBinary(StrictEq, EUnary(TypeOf, x), EString "function"))

/// `super(...)` in a derived constructor, given the parent constructor expression and the
/// call of it with `%this` as receiver: Construct(parent, args, newTarget), then
/// BindThisValue, then the derived class's field initializers. The parent is called with
/// the object `new` made for the derived class (its [[Prototype]] is newTarget.prototype),
/// so an ordinary parent initializes that object; an object the parent returns becomes
/// `this` instead. A built-in parent (not a page function: Error, Array, an HTMLElement)
/// ignores its receiver and returns a new object made from its own prototype; that object
/// gets the [[Prototype]] newTarget would have given it. An object a page function returns
/// is kept as it is (it may be an existing instance). A second `super(...)` throws a
/// ReferenceError after the parent ran, as BindThisValue does.
let private derivedSuperCall (parent: Expr) (call: Expr) =
    let r = EVar DerivedSuperResult
    let t = EVar DerivedThis
    let parentPrototype = EProperty(parent, "prototype")
    let adopted =
        ETernary(
            EBinary(And,
                EUnary(Not, EBuiltinCall("fn_is_page_function", [parent])),
                EBinary(And,
                    EBinary(StrictEq, EBuiltinCall("js_object_get_prototype_static", [r]), parentPrototype),
                    EBinary(StrictNe, EBuiltinCall("js_object_get_prototype_static", [t]), parentPrototype))),
            EComma [ EBuiltinCall("js_object_set_prototype_static", [r; EBuiltinCall("js_object_get_prototype_static", [t])]); r ],
            r)
    EComma [
        EAssign(r, call)
        ECall(EIntrinsic DerivedConstructorCheck, [EUnary(Not, EVar "%superCalled"); EBool true])
        EAssign(EVar "%superCalled", EBool true)
        // An array a built-in parent returns (a subclass of Array) is bound like any
        // object: it gets the subclass prototype (an array's [[Prototype]] is settable).
        ETernary(
            EBinary(And, isObjectExpr r, EBinary(StrictNe, r, t)),
            EAssign(t, adopted),
            EUndefined)
        EBinary(And, EVar DerivedFieldInit, callWithThis (EVar DerivedFieldInit) t [])
        t ]

/// The declarations a derived constructor starts with. `fieldInitExpr` evaluates in the
/// enclosing class body scope so field initializers never see constructor parameters.
let private derivedConstructorPrologue (fieldInitExpr: Expr) =
    [ SVar("%superCalled", Some(EBool false))
      SVar(DerivedThis, Some EThis)
      SVar(DerivedSuperResult, None)
      SVar(DerivedFieldInit, Some fieldInitExpr) ]

/// `return` in a derived constructor: `return;` returns `this` (and needs `super(...)` to
/// have run); `return v` returns v when it is an object, `this` when it is undefined, and
/// throws a TypeError for any other value (DerivedConstructorReturn). Only the
/// constructor's own statements: functions and arrows live in expressions.
let private derivedConstructorReturns (body: Stmt list) : Stmt list =
    let check = ECall(EIntrinsic DerivedConstructorCheck, [EVar "%superCalled"])
    let rec stmt s =
        match s with
        | SReturn None -> SReturn(Some(EComma [check; EVar DerivedThis]))
        | SReturn(Some value) ->
            let r = EVar DerivedSuperResult
            SReturn(Some(EComma [EAssign(r, value)
                                 ETernary(isObjectExpr r, r,
                                          ECall(EIntrinsic DerivedConstructorReturn, [r; EVar DerivedThis; EVar "%superCalled"]))]))
        | SBlock b -> SBlock(List.map stmt b)
        | SSeq b -> SSeq(List.map stmt b)
        | SIteratorGuard(b, records) -> SIteratorGuard(List.map stmt b, records)
        | SIf(c, y, n) -> SIf(c, stmt y, Option.map stmt n)
        | SWhile(c, b) -> SWhile(c, stmt b)
        | SDoWhile(b, c) -> SDoWhile(stmt b, c)
        | SFor(i, c, u, b) -> SFor(i, c, u, stmt b)
        | SForIn(d, e, b) -> SForIn(d, e, stmt b)
        | SForOf(d, e, b) -> SForOf(d, e, stmt b)
        | SLabel(l, b) -> SLabel(l, stmt b)
        | SWith(e, b) -> SWith(e, List.map stmt b)
        | STry(b, binding, h, f) -> STry(List.map stmt b, binding, List.map stmt h, Option.map (List.map stmt) f)
        | SSwitch(e, cases) -> SSwitch(e, [ for c in cases -> { c with Body = List.map stmt c.Body } ])
        | other -> other
    List.map stmt body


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
/// ArgumentsQuery: a use of `arguments` or a direct eval (which may use it); ArgumentsNameQuery:
/// a use of `arguments` itself (the early error of class field initializers and static blocks).
/// SuperQuery: a use of `super` (an arrow's included); SuperThisQuery: of `super` or `this`.
type private AstQuery = ArgumentsQuery | ArgumentsNameQuery | AwaitQuery | SuspendQuery | DirectEvalQuery | SuperQuery | SuperThisQuery
type private AstNode = ExprNode of Expr | StmtNode of Stmt
type private AstQueryFrame =
    | QueryExpr of Expr
    | QueryStmt of Stmt
    | QueryExprs of Expr list
    | QueryStmts of Stmt list
    | QueryProps of (PropKey * Expr) list
    | QueryCases of SwitchCase list
type private UnaryPrefix = PrefixOp of UnaryOp | PrefixAwait

/// The expression form of each destructuring assignment, mapped to its pattern,
/// right-hand side and site: an assignment parsed inside an array or object literal,
/// `[a = 1] = []` in `[[a = 1] = []] = xs`, is expanded before the outer literal turns
/// out to be a pattern, where it is a nested pattern with a default; and an expression
/// statement that is one gets the statement form (with its iterator guard).
let private expandedPatterns = System.Runtime.CompilerServices.ConditionalWeakTable<Expr, Expr * Expr * int * string list>()

/// The work list of a pattern lowering (`lowerPattern`).
type private PatternTask =
    /// Put `value` into `target` (a name or member, a nested pattern, a target with a
    /// default).
    | PutTarget of target: Expr * value: Expr
    /// The remaining properties of an object pattern over `source`; `keys` are the keys
    /// named so far (for a rest element).
    | ObjectProps of source: Expr * props: (PropKey * Expr) list * keys: Expr list
    /// The end of an array pattern: close its iterator when no rest element exhausted it.
    | ArrayEnd of record: string * isRecord: string * hasRest: bool

/// What the targets of a pattern are: assignment targets, or names a declaration binds.
type private PatternTargets =
    | AssignmentTargets
    | BindingTargets of (string -> Expr -> Stmt)

type private PatternLowering = {
    Temps: string list
    Steps: Stmt list
    /// The temporaries that hold iterator records (DestructOpen results).
    Records: string list
    /// Some step between an iterator's open and its close can complete abruptly other than
    /// through the iterator itself (a default, a member target, a nested pattern).
    NeedsGuard: bool
}

/// IsAnonymousFunctionDefinition: a function, arrow or class expression without a name
/// (a class expression without a name is the wrapper `classExpression` makes).
let private isAnonymousFunctionDefinition (expr: Expr) =
    match expr with
    | EFunction(None,_,_) | EAsyncFunction(None,_,_) | EGeneratorFunction(None,_,_) | EAsyncGeneratorFunction(None,_,_)
    | EArrowFunction _ | EAsyncArrowFunction _ -> true
    | ECall(EArrowFunction([p],_),[EString ""]) -> p = ClassExpressionName
    | _ -> false

/// A binding pattern being parsed (`parseBindingPattern`).
type private BindingPatternFrame = {
    IsArray: bool
    Items: ResizeArray<Expr>
    Props: ResizeArray<PropKey * Expr>
    mutable Key: PropKey option
    mutable Rest: bool
}

[<Struct>]
type private AssignmentOperator =
    | SimpleAssignment of site: int
    | CompoundAssignment of op: CompoundOp


let private astContains query (root: AstQueryFrame) =
    let isArgs = query = ArgumentsQuery || query = ArgumentsNameQuery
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
            match key with PropExpr e | PropComputedAccessor(_, e) -> pushExpr e | _ -> ()
        | QueryCases (c :: tail) ->
            if not tail.IsEmpty then pending.Push(QueryCases tail)
            pushStmts c.Body
            Option.iter pushExpr c.Test
        | QueryExprs [] | QueryStmts [] | QueryProps [] | QueryCases [] -> ()
        | QueryExpr expr ->
            match expr with
            | EVar "arguments" when isArgs -> found <- true
            | EVar "super" when query = SuperQuery || query = SuperThisQuery -> found <- true
            | EThis when query = SuperThisQuery -> found <- true
            | EAsyncArrowFunction(_, body) when query = SuperQuery || query = SuperThisQuery -> pushStmts body
            | ECall(EIntrinsic DirectEval, _) when query = ArgumentsQuery || query = DirectEvalQuery -> found <- true
            | EAwait _ when query = AwaitQuery || query = SuspendQuery -> found <- true
            | EYield _ | EYieldStar _ when query = SuspendQuery -> found <- true
            | EBinary(_, a, b) | EIndex(a, b) | EAssign(a, b) | ECompoundAssign(_, a, b) ->
                pushExpr b; pushExpr a
            | EUnary(_, e) | EProperty(e, _) | EAwait e | EYield e | EYieldStar e | ESpread e | ETemps(_, e) ->
                pushExpr e
            | ECall(fn, args) | ENew(fn, args) ->
                pushExprs args; pushExpr fn
            | EObject props -> pending.Push(QueryProps props)
            | EArray items | EComma items | EBuiltinCall(_, items) | ETemplateLiteral(_, items) ->
                pushExprs items
            | ETernary(cond, yes, no) ->
                pushExpr no; pushExpr yes; pushExpr cond
            | EArrowFunction(parameters, body) ->
                if not isArgs || not (List.exists (fun p -> p = "arguments" || p = "...arguments") parameters) then
                    pushStmts body
            | EAsyncArrowFunction(parameters, body) when isArgs ->
                if not (List.exists (fun p -> p = "arguments" || p = "...arguments") parameters) then
                    pushStmts body
            | _ -> ()
        | QueryStmt stmt ->
            match stmt with
            | SVar(_, value) -> Option.iter pushExpr value
            | SLet(name, value) ->
                if not isArgs || name <> "arguments" then Option.iter pushExpr value
            | SConst(name, value) | SSyntheticDecl(name, value) ->
                if not isArgs || name <> "arguments" then pushExpr value
            | SExpr e | SThrow e | SExportDefault e -> pushExpr e
            | SReturn value -> Option.iter pushExpr value
            | SDeferredBody span ->
                found <-
                    match query with
                    | ArgumentsQuery | ArgumentsNameQuery -> span.UsesArguments
                    | DirectEvalQuery -> span.HasDirectEval
                    | SuperQuery -> List.contains "super" span.References
                    | SuperThisQuery -> List.contains "super" span.References || span.UsesThis
                    | _ -> span.HasAwait
            | SBlock stmts | SSeq stmts | SIteratorGuard(stmts, _) -> pushStmts stmts
            | SWith(e, stmts) -> pushStmts stmts; pushExpr e
            | SIf(cond, yes, no) -> Option.iter pushStmt no; pushStmt yes; pushExpr cond
            | SWhile(cond, body) -> pushStmt body; pushExpr cond
            | SDoWhile(body, cond) -> pushExpr cond; pushStmt body
            | SFor(init, cond, step, body) ->
                pushStmt body; Option.iter pushExpr step; Option.iter pushExpr cond; Option.iter pushStmt init
            | SForIn(decl, source, body) | SForOf(decl, source, body) ->
                if not isArgs
                    || (match decl with ForLet n | ForConst n -> n <> "arguments" | _ -> true) then
                    pushStmt body
                pushExpr source
            | SLabel(_, inner) -> pushStmt inner
            | STry(body, exnVar, handler, cleanup) ->
                Option.iter pushStmts cleanup
                if not isArgs || exnVar <> "arguments" then pushStmts handler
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
            | EUnary(_, x) | EProperty(x, _) | EAwait x | EYield x | EYieldStar x | ESpread x | ETemps(_, x) -> [e x]
            | ECall(fn, args) | ENew(fn, args) -> e fn :: es args
            | EObject props ->
                [ for key, value in props do
                    match key with PropExpr x | PropComputedAccessor(_, x) -> yield e x | _ -> ()
                    yield e value ]
            | EArray xs | EComma xs | EBuiltinCall(_, xs) | ETemplateLiteral(_, xs) -> es xs
            | ETernary(a, b, c) -> [e a; e b; e c]
            | EArrowFunction(_, body) -> ss body
            | EAsyncArrowFunction(_, body) when includeAsyncArrow -> ss body
            | _ -> []
        | StmtNode stmt ->
            match stmt with
            | SVar(_, x) | SLet(_, x) | SReturn x -> oe x
            | SDeferredBody _ -> []
            | SConst(_, x) | SSyntheticDecl(_, x) | SExpr x | SThrow x | SExportDefault x -> [e x]
            | SBlock body | SSeq body | SIteratorGuard(body, _) -> ss body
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
                | ETemps(names, _) -> ETemps(names, ex())
                | ECall(_, args) -> let fn = ex() in ECall(fn, es args)
                | ENew(_, args) -> let ctor = ex() in ENew(ctor, es args)
                | EObject props ->
                    EObject [ for key, _ in props do
                                let key' =
                                    match key with
                                    | PropExpr _ -> PropExpr(ex())
                                    | PropComputedAccessor(getter, _) -> PropComputedAccessor(getter, ex())
                                    | _ -> key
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
                | SIteratorGuard(body, records) -> SIteratorGuard(ss body, records)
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
    let tok = peek state
    match tryPrimaryAtom tok with
    | ValueSome(IdentifierAtom _) when checkAt state 1 TArrow -> parsePrimaryNested state
    | ValueSome atom ->
        advance state |> ignore
        Completed(
            match atom with
            | NumberAtom n -> buildExpr state (fun () -> ENumber n)
            | StringAtom s -> buildExpr state (fun () -> EString s)
            | BoolAtom b -> buildExpr state (fun () -> EBool b)
            | NullAtom -> buildExpr state (fun () -> ENull)
            | UndefinedAtom -> buildAs state UndefinedShape (fun () -> EUndefined)
            | IdentifierAtom name -> refExpr state name)
    | ValueNone ->
        match tok with
        | TBigInt digits ->
            advance state |> ignore
            Completed(buildExpr state (fun () -> EBuiltinCall("js_bigint_from_string", [EString digits])))
        | TThis ->
            advance state |> ignore
            if summarizing state then state.UsesThis <- true
            Completed(buildExpr state (fun () -> EThis))
        | TSuper -> advance state |> ignore; Completed(refExpr state "super")
        | TFrom -> advance state |> ignore; Completed(refExpr state "from")
        | TAs -> advance state |> ignore; Completed(refExpr state "as")
        | TOf -> advance state |> ignore; Completed(refExpr state "of")
        | TStatic -> advance state |> ignore; Completed(refExpr state "static")
        | TTemplateNoSub(s, _) -> advance state |> ignore; Completed(buildExpr state (fun () -> EString s))
        | TRegex(pattern, flags) -> advance state |> ignore; Completed(buildExpr state (fun () -> ERegex(pattern, flags)))
        | _ -> parsePrimaryNested state
and private parsePrimaryNested state = parseProduction {
    match! tryParseArrowFunction state false state.Pos with
    | Some arrowFn -> return arrowFn
    | None ->
        match peek state with
        | TTemplateHead _ -> return! parseTemplateLiteral state
        | TLParen ->
            let startsIife =
                if state.LazyPreparse && not (summarizing state) && state.FunctionDepth = 0 then
                    if checkAt state 1 TFunction || (checkAt state 1 TAsync && checkAt state 2 TFunction) then
                        true
                    else
                        let outerClose = matchingParen state state.Pos
                        if outerClose > state.Pos && outerClose + 1 < state.Limit && state.Tokens.[outerClose + 1].Token = TLParen then
                            let isIdent1 = match state.Tokens.[state.Pos + 1].Token with TIdent _ -> true | _ -> false
                            let isIdent2 = state.Pos + 2 < state.Limit && (match state.Tokens.[state.Pos + 2].Token with TIdent _ -> true | _ -> false)
                            (isIdent1 && checkAt state 2 TArrow)
                            || (checkAt state 1 TAsync && isIdent2 && checkAt state 3 TArrow)
                            || (checkAt state 1 TLParen && (let innerClose = matchingParen state (state.Pos + 1) in innerClose > state.Pos + 1 && checkAt state (innerClose - state.Pos + 1) TArrow))
                            || (checkAt state 1 TAsync && checkAt state 2 TLParen && (let innerClose = matchingParen state (state.Pos + 2) in innerClose > state.Pos + 2 && checkAt state (innerClose - state.Pos + 1) TArrow))
                        else false
                else false
            if startsIife then
                let saved = state.ProbablyIife
                state.ProbablyIife <- true
                let! inner = bracketedParse state TLParen TRParen parseExpr
                state.ProbablyIife <- saved
                return inner
            else
                return! bracketedParse state TLParen TRParen parseExpr
        | TLBrace -> return! parseObjectLiteral state
        | TLBracket -> return! parseArrayLiteral state
        | TFunction -> return! parseFunctionExpr state
        | TImport when checkAt state 1 TDot && checkAt state 2 (TIdent "meta") ->
            if state.ModuleUrl.IsNone then failwith "SyntaxError: import.meta outside a module"
            state.Pos <- state.Pos + 3
            state.UsesImportMeta <- true
            noteReference state "%importMeta"
            return buildExpr state (fun () -> EComma [EVar "%importMeta"])
        | TImport ->
            advance state |> ignore
            expect state TLParen
            let! specifier = parseExpr state
            expect state TRParen
            if state.SourceId < 0 then state.SourceId <- Js.Runtime.FuncTable.registerSource state.OriginalInput
            return buildExpr state (fun () -> intrinsicCall DynamicImport [tree specifier; ENumber(float state.SourceId)])
        | TNew when checkAt state 1 TDot && checkAt state 2 (TIdent "target") ->
            advance state |> ignore
            advance state |> ignore
            advance state |> ignore
            if summarizing state then state.UsesThis <- true
            return buildExpr state (fun () -> intrinsicCall NewTarget [EThis])
        | TNew -> return! parseNewExpr state
        | TAsync -> return! parseAsyncFunctionExpr state
        | TClass -> return! parseClassExpr state
        | TSlash | TSlashAssign -> return! parseRegexLiteral state
        | TPrivateIdent name when checkAt state 1 TIn ->
            // `#x in obj`: the left operand of the brand check (binaryExpr).
            advance state |> ignore
            let id = resolvePrivateIdent name
            noteReference state (privateNameBinding id)
            return buildExpr state (fun () -> EPrivateSymbol id)
        | _ ->
            let pos = if state.Pos < state.Limit then state.Tokens.[state.Pos].Line else -1
            let col = if state.Pos < state.Limit then state.Tokens.[state.Pos].Column else -1
            return failwithf "Unexpected token %A at line %d col %d" (peek state) pos col
}

and private parseRegexLiteral state =
    // We've peeked TSlash or TSlashAssign in expression-start position.
    // Re-lex from the token's source position as a regex.
    let tokInfo = state.Tokens.[state.Pos]
    advance state |> ignore  // consume TSlash/TSlashAssign
    let input = state.OriginalInput
    if input.Length = 0 then failwith "Cannot parse regex without original input"
    let lexerState = Lexer.create input
    lexerState.Pos <- tokInfo.Offset + 1 // also for `/=`: '=' belongs to the pattern
    lexerState.Line <- tokInfo.Line
    lexerState.Column <- tokInfo.Column + 1
    let regexToken = Lexer.readRegexBody lexerState
    match regexToken with
    | TRegex(pattern, flags) ->
        // Skip any tokens that overlap with the regex in the source.
        // The lexer state position is now past the closing / and flags.
        let endPos = lexerState.Pos
        let mutable skipping = true
        while skipping && state.Pos < state.Limit &&
              state.Tokens.[state.Pos].Token <> TEof do
            let curTok = state.Tokens.[state.Pos]
            if curTok.Offset < endPos then
                state.Pos <- state.Pos + 1  // skip tokens within the regex span
            else
                skipping <- false  // past regex, stop
        parseTask.Return(buildExpr state (fun () -> ERegex(pattern, flags)))
    | _ -> failwith "Expected TRegex from readRegexBody"

and private parseTemplateLiteral state = parseTask {
    let headText = match advance state with TTemplateHead(s, _) -> s | _ -> failwith "Expected template head"
    let parts = if summarizing state then null else ResizeArray<string>()
    let exprs = if summarizing state then null else ResizeArray<Expr>()
    if not (summarizing state) then parts.Add headText
    let mutable cont = true
    while cont do
        let! expr = parseExpr state
        if not (summarizing state) then exprs.Add(tree expr)
        match peek state with
        | TTemplateMiddle(s, _) ->
            advance state |> ignore
            if not (summarizing state) then parts.Add s
        | TTemplateTail(s, _) ->
            advance state |> ignore
            if not (summarizing state) then parts.Add s
            cont <- false
        | _ -> failwith "Expected template continuation"
    return buildExpr state (fun () -> ETemplateLiteral(List.ofSeq parts, List.ofSeq exprs))
}

and private parseObjectLiteral state = parseProduction {
    let literalStart = state.Pos
    expect state TLBrace
    let properties = if summarizing state then null else ResizeArray<PropKey * Expr>()
    let mutable validPattern = true
    let add key value =
        if isNull properties then validPattern <- validPattern && patternElement value
        else properties.Add(key(), tree value)
    let parseItem () = parseTask {
        let propStart = state.Pos
        if matchTok state TDotDotDot then
            let! value = parseAssignment state
            add (fun () -> PropSpread) value
        elif matchTok state TLBracket then
            let! key = parseAssignment state
            expect state TRBracket
            let! value =
                if check state TLParen then parseMethodValue state propStart EFunction
                else
                    expect state TColon
                    parseLiteralElement state
            add (fun () -> PropExpr(tree key)) value
        elif matchTok state TStar then
            if matchTok state TLBracket then
                let! key = parseAssignment state
                expect state TRBracket
                let! value = parseMethodValue state propStart EGeneratorFunction
                add (fun () -> PropExpr(tree key)) value
            else
                let name = consumeLiteralPropertyName state
                let! value = parseMethodValue state propStart EGeneratorFunction
                add (fun () -> PropName name) value
        else
            let token = peek state
            let name = consumeLiteralPropertyName state
            if token = TAsync && isUnescapedWord 5 state.Tokens.[propStart] &&
               state.Tokens.[propStart].Line = (currentTokenInfo state).Line &&
               (check state TStar || check state TLBracket || isLiteralPropertyName (peek state)) then
                let constructor = if matchTok state TStar then EAsyncGeneratorFunction else EAsyncFunction
                if matchTok state TLBracket then
                    let! key = parseAssignment state
                    expect state TRBracket
                    let! value = parseMethodValue state propStart constructor
                    add (fun () -> PropExpr(tree key)) value
                else
                    let key = consumeLiteralPropertyName state
                    let! value = parseMethodValue state propStart constructor
                    add (fun () -> PropName key) value
            elif isAccessorPrefix state.Tokens.[propStart] && isLiteralPropertyName (peek state) then
                let key = consumeLiteralPropertyName state
                let! value = parseMethodValue state propStart EFunction
                add (fun () -> if name = "get" then PropGetter key else PropSetter key) value
            elif isAccessorPrefix state.Tokens.[propStart] && matchTok state TLBracket then
                let! key = parseAssignment state
                expect state TRBracket
                let! value = parseMethodValue state propStart EFunction
                add (fun () -> PropComputedAccessor((name = "get"), tree key)) value
            elif matchTok state TColon then
                let! value = parseLiteralElement state
                add (fun () -> if name = "__proto__" then PropProto else PropName name) value
            elif check state TLParen then
                let! value = parseMethodValue state propStart EFunction
                add (fun () -> PropName name) value
            elif (tryIdent token).IsSome && check state TAssign then
                // `{ a = 1 }` (CoverInitializedName): only valid as an assignment pattern,
                // where it is the target `a` with a default (state.CoverPending).
                let target = refExpr state name
                advance state |> ignore
                state.CoverPending <- state.CoverPending + 1
                let! fallback = parseAssignment state
                add (fun () -> PropName name) (buildAs state DefaultShape (fun () -> EAssign(tree target, tree fallback)))
            elif (tryIdent token).IsSome then
                add (fun () -> PropName name) (refExpr state name)
            else failAt state "Expected ':' or '(' after property name"
    }
    while not (check state TRBrace) && not (atEnd state) do
        do! parseItem()
        if not (check state TRBrace) then expect state TComma
    expect state TRBrace
    return buildAs state (PatternShape validPattern) (fun () ->
        objectLiteralWithHome (syntheticName "objectHome" state.Tokens.[literalStart].Offset) (List.ofSeq properties))
}

/// An object literal whose methods use `super`: their [[HomeObject]] is the object. The literal
/// becomes `((home) => home = { ... })()`, a binding of its own for each evaluation, and
/// `super.x` in the methods reads from the home's prototype (rewriteClassSuper, as for a static
/// class member). A literal with an `await` or `yield` outside its methods is left as it is (the
/// arrow would take them from the function they belong to).
and private objectLiteralWithHome (home: string) (props: (PropKey * Expr) list) : Expr =
    let methodBody (value: Expr) =
        match value with
        | EFunction(_, _, (marker :: _ as body)) | EAsyncFunction(_, _, (marker :: _ as body))
        | EGeneratorFunction(_, _, (marker :: _ as body)) | EAsyncGeneratorFunction(_, _, (marker :: _ as body))
            when marker = FunctionInfo.methodStmt -> Some body
        | _ -> None
    let usesSuper =
        props |> List.exists (fun (_, value) ->
            match methodBody value with
            | Some body -> astContains SuperQuery (QueryStmts body)
            | None -> false)
    if not usesSuper || astContains SuspendQuery (QueryProps props) then EObject props
    else
        let rewrite value =
            let body () = rewriteClassSuper home true 0 (methodBody value).Value
            match value with
            | EFunction(name, parameters, _) when (methodBody value).IsSome -> EFunction(name, parameters, body ())
            | EAsyncFunction(name, parameters, _) when (methodBody value).IsSome -> EAsyncFunction(name, parameters, body ())
            | EGeneratorFunction(name, parameters, _) when (methodBody value).IsSome -> EGeneratorFunction(name, parameters, body ())
            | EAsyncGeneratorFunction(name, parameters, _) when (methodBody value).IsSome -> EAsyncGeneratorFunction(name, parameters, body ())
            | other -> other
        let props = props |> List.map (fun (key, value) -> key, rewrite value)
        ECall(EArrowFunction([home], [SReturn(Some(EAssign(EVar home, EObject props)))]), [])

and private parseArrayLiteral state = parseProduction {
    expect state TLBracket
    let items = if summarizing state then null else ResizeArray<Expr>()
    let mutable validPattern = true
    while not (check state TRBracket) && not (atEnd state) do
        if check state TComma then
            if not (isNull items) then items.Add Elision.expr
            advance state |> ignore
        else
            let spread = matchTok state TDotDotDot
            let! item = if spread then parseAssignment state else parseLiteralElement state
            if isNull items then
                let skip = match item with Shape UndefinedShape -> not spread | _ -> false
                validPattern <- validPattern && (skip || patternElement item)
            else items.Add(if spread then ESpread(tree item) else tree item)
            if not (check state TRBracket) then expect state TComma
    expect state TRBracket
    return buildAs state (PatternShape validPattern) (fun () -> EArray(List.ofSeq items))
}

and private parseMethodValue state start constructor =
    // A method is no constructor: it has no own `prototype`, `arguments` or `caller`.
    parseFunctionValue state start None true (fun (name, parameters, body) -> constructor(name, parameters, FunctionInfo.methodStmt :: body))

and private parseFunctionValue state start name uniqueParameters constructor =
    parseFunctionHeaderScope state name false (fun () -> parseTask {
        state.Header.Unique <- uniqueParameters
        let! parameters, defaults = parseParametersWithDefaults state
        let! body = parseFunctionBody state false
        return buildExpr state (fun () ->
            let parameters, body = injectArguments state start parameters (defaults @ withFunctionSpan state start body)
            constructor(name, parameters, body))
    })

and private parseFunctionExpr state = parseProduction {
    let start = state.Pos
    expect state TFunction
    let constructor = if matchTok state TStar then EGeneratorFunction else EFunction
    return! parseFunctionValue state start (tryConsumeIdent state) false constructor
}

and private parseAsyncFunctionExpr state = parseProduction {
    let start = state.Pos
    expect state TAsync
    // `async` is contextual: without `function` on the same line or an arrow after it,
    // it is an ordinary identifier (`if (async)`, `async(x)`, `cond ? async : y`).
    let sameLine = state.Pos < state.Limit && state.Tokens.[state.Pos].Line = state.Tokens.[start].Line
    if sameLine && matchTok state TFunction then
        let constructor = if matchTok state TStar then EAsyncGeneratorFunction else EAsyncFunction
        return! parseFunctionValue state start (tryConsumeIdent state) false constructor
    else
        match! tryParseArrowFunction state true start with
        | Some expr -> return expr
        | None -> return refExpr state "async"
}

and private tryParseArrowFunction state isAsync start = parseTask {
    let paramStart = state.Pos
    let isArrow =
        match peek state with
        | TIdent _ -> checkAt state 1 TArrow
        | TLParen ->
            let closing = matchingParen state paramStart
            closing >= 0 && closing + 1 < state.Limit && state.Tokens.[closing + 1].Token = TArrow
        | _ -> false
    if not isArrow then return None
    else
        let outerAwait = state.HasAwait
        let! expr = parseFunctionHeaderScope state None true (fun () -> parseTask {
            let! parameters, defaults =
                match peek state with
                | TIdent name ->
                    advance state |> ignore
                    bindParameter state name
                    Completed(if summarizing state then [], [] else [name], [FunctionInfo.lengthStmt 1])
                | _ -> parseParametersWithDefaults state
            expect state TArrow
            let! body = parseFunctionBody state (not (check state TLBrace))
            return buildExpr state (fun () ->
                let body = defaults @ withFunctionSpan state start body
                if isAsync then EAsyncArrowFunction(parameters, body) else EArrowFunction(parameters, body))
        })
        if isAsync then state.HasAwait <- outerAwait
        return Some expr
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
        | TDot -> ctor <- parseDotSuffix state ctor
        | TLBracket ->
            advance state |> ignore
            let! idx = parseExpr state
            expect state TRBracket
            ctor <- buildAs state MemberShape (fun () -> EIndex(tree ctor, tree idx))
        | _ -> keepGoing <- false
    // Consume one argument list for the new expression
    if check state TLParen then
        expect state TLParen
        let! args = parseCallArguments state
        expect state TRParen
        return buildExpr state (fun () -> ENew(tree ctor, args))
    else return buildExpr state (fun () -> ENew(tree ctor, []))
}

and private parseCallArgument state =
    if matchTok state TDotDotDot then
        match parseAssignment state with
        | Completed value -> Completed(buildExpr state (fun () -> ESpread(tree value)))
        | _ as pending ->
            parseTask.Bind(pending, fun value -> Completed(buildExpr state (fun () -> ESpread(tree value))))
    else parseAssignment state

// Calls can nest without another production boundary, so they share the same
// depth budget before descending into their argument expressions.
and private parseCallArguments state =
    if check state TRParen || atEnd state then Completed []
    elif ProductionDepth.Depth >= maxProductionDepth then
        deferParse (fun () -> parseCallArgumentsFlat state)
    else
        ProductionDepth.Depth <- ProductionDepth.Depth + 1
        try parseCallArgumentsFlat state
        finally ProductionDepth.Depth <- ProductionDepth.Depth - 1

and private parseCallArgumentsFlat state =
        match parseCallArgument state with
        | Completed first ->
            if check state TRParen || atEnd state then Completed(Option.toList (tryTree first))
            else parseCallArgumentsTail state first
        | _ as pending ->
            parseTask.Bind(pending, fun first ->
                if check state TRParen || atEnd state then Completed(Option.toList (tryTree first))
                else parseCallArgumentsTail state first)

and private parseCallArgumentsTail state first =
    let items = if summarizing state then null else ResizeArray<Expr>()
    if not (isNull items) then items.Add(tree first)
    parseCallArgumentsContinue state items

and private parseCallArgumentsContinue state (items: ResizeArray<Expr>) =
    let mutable pending: Parse<Expr list> voption = ValueNone
    while pending.IsNone && not (check state TRParen) && not (atEnd state) do
        expect state TComma
        if not (check state TRParen) && not (atEnd state) then
            match parseCallArgument state with
            | Completed arg -> if not (isNull items) then items.Add(tree arg)
            | _ as task ->
                pending <- ValueSome(
                    parseTask.Bind(task, fun arg ->
                        if not (isNull items) then items.Add(tree arg)
                        parseCallArgumentsContinue state items))
    match pending with
    | ValueSome task -> task
    | ValueNone -> Completed(if isNull items then [] else List.ofSeq items)

and private parseDotSuffix state expr =
    advance state |> ignore
    match peek state with
    | TPrivateIdent name ->
        advance state |> ignore
        let id = resolvePrivateIdent name
        noteReference state (privateNameBinding id)
        buildAs state MemberShape (fun () -> EIndex(tree expr, EPrivateSymbol id))
    | _ ->
        let name = consumeIdentifierName state
        buildAs state MemberShape (fun () -> EProperty(tree expr, name))

and private hasCallSuffix = function
    | TLParen | TDot | TQuestionDot | TLBracket | TTemplateHead _ | TTemplateNoSub _ -> true
    | _ -> false

and private finishCall state baseExpr =
    let mutable expr = baseExpr
    let mutable pending: Parse<ParsedExpr> voption = ValueNone
    let mutable scanning = true
    while scanning do
        match peek state with
        | TDot -> expr <- parseDotSuffix state expr
        | TLParen ->
            advance state |> ignore
            match parseCallArguments state with
            | Completed args ->
                expect state TRParen
                expr <- sourceCall state expr args
            | _ as arguments ->
                let receiver = expr
                pending <- ValueSome(
                    parseTask.Bind(arguments, fun args ->
                        expect state TRParen
                        finishCall state (sourceCall state receiver args)))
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
            expr <- sourceCall state expr args
        | TDot -> expr <- parseDotSuffix state expr
        | TQuestionDot ->
            let site = (currentTokenInfo state).Offset
            advance state |> ignore
            // Use temp var to avoid exponential expression duplication in chains:
            // optChainTmpN = expr; optChainTmpN == null ? undefined : optChainTmpN.prop
            let tmpName = if summarizing state then null else syntheticName "optChainTmp" site
            let tmpVar = buildExpr state (fun () -> EVar tmpName)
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
            let rec consumePlainPostfixTail initial = parseTask {
                let mutable current = initial
                let mutable more = true
                while more do
                    match peek state with
                    | TLParen ->
                        let! args = parseCallArgs()
                        current <- buildExpr state (fun () -> ECall(tree current, args))
                    | TQuestionDot when not (summarizing state)
                                        && state.Pos + 1 < state.Limit
                                        && state.Tokens.[state.Pos + 1].Token = TLParen
                                        && (match current with Tree(EProperty _ | EIndex _) -> true | _ -> false) ->
                        // `a?.b?.()` (the member read inside a chain): the optional call keeps
                        // the member's object as `this`, read once.
                        let callSite = (currentTokenInfo state).Offset
                        advance state |> ignore
                        let! args = parseCallArgs()
                        let objName = syntheticName "optChainObj" callSite
                        let fnName = syntheticName "optChainFn" callSite
                        let objExpr, memberOf =
                            match current with
                            | Tree(EProperty(obj, prop)) -> obj, EProperty(EVar objName, prop)
                            | Tree(EIndex(obj, key)) -> obj, EIndex(EVar objName, key)
                            | _ -> failwith "unreachable"
                        let suspends =
                            args |> List.exists (fun a -> astContains SuspendQuery (QueryExpr a))
                            || (match current with Tree(EIndex(_, key)) -> astContains SuspendQuery (QueryExpr key) | _ -> false)
                        if suspends then
                            // An await or yield can not move into an arrow: the object is read twice.
                            let! tail = consumePlainPostfixTail (Tree(ECall(tree current, args)))
                            current <- Tree(ETernary(EBinary(Eq, tree current, ENull), EUndefined, tree tail))
                        else
                            let! tail = consumePlainPostfixTail (Tree(callWithThis (EVar fnName) (EVar objName) args))
                            current <-
                                Tree(ECall(
                                    EArrowFunction([objName], [
                                        SVar(fnName, Some memberOf)
                                        SReturn(Some(ETernary(EBinary(Eq, EVar fnName, ENull), EUndefined, tree tail)))
                                    ]), [objExpr]))
                    | TDot -> current <- parseDotSuffix state current
                    | TLBracket ->
                        advance state |> ignore
                        let! index = parseExpr state
                        expect state TRBracket
                        current <- buildAs state MemberShape (fun () -> EIndex(tree current, tree index))
                    | _ -> more <- false
                return current
            }

            let optionalChainResult body = parseTask {
                let! body = consumePlainPostfixTail body
                return buildExpr state (fun () ->
                    let body, expr, tmp = tree body, tree expr, tree tmpVar
                    if astContains AwaitQuery (QueryExpr body) then
                        let direct = replaceExprVar tmpName expr body
                        ETernary(EBinary(Eq, expr, ENull), EUndefined, direct)
                    else
                        let result = ETernary(EBinary(Eq, tmp, ENull), EUndefined, body)
                        ECall(EArrowFunction([tmpName], [SReturn(Some result)]), [expr]))
            }
            let optionalMemberCallResult obj memberExpr args = parseTask {
                let fnName = syntheticName "optChainFn" site
                let fnVar = EVar fnName
                let! tail = consumePlainPostfixTail (Tree(callWithThis fnVar (tree tmpVar) args))
                let result = ETernary(EBinary(Eq, fnVar, ENull), EUndefined, tree tail)
                return Tree(ECall(EArrowFunction([tmpName], [SVar(fnName, Some memberExpr); SReturn(Some result)]), [obj]))
            }
            match peek state with
            | TPrivateIdent _ ->
                let pn = match advance state with TPrivateIdent n -> n | _ -> ""
                let sym = resolvePrivateIdent pn
                noteReference state (privateNameBinding sym)
                let access = buildAs state MemberShape (fun () -> EIndex(tree tmpVar, EPrivateSymbol sym))
                let! body =
                    if check state TLParen then parseTask {
                        let! args = parseCallArgs()
                        return buildExpr state (fun () -> ECall(tree access, args))
                    } else parseTask.Return access
                let! result = optionalChainResult body
                expr <- result
            | TLParen ->
                // Optional call: expr?.(...args).  If the callee is a member
                // expression, preserve its receiver: obj.method?.() must call
                // method with this === obj, not as a detached function.
                let! args = parseCallArgs()
                match expr with
                | Tree((EProperty(EVar "super", _) | EIndex(EVar "super", _)) as superMember) ->
                    // super.m?.(): the member is read through `super` where the chain is (the
                    // class or object rewrite turns it into a read from the home's prototype) and
                    // called with this `this`; `super` is no value to pass along.
                    let fnName = syntheticName "optChainFn" site
                    let fnVar = EVar fnName
                    let! tail = consumePlainPostfixTail (Tree(callWithThis fnVar EThis args))
                    expr <-
                        Tree(ECall(
                            EArrowFunction([fnName], [ SReturn(Some(ETernary(EBinary(Eq, fnVar, ENull), EUndefined, tree tail))) ]),
                            [superMember]))
                | Tree(EProperty(obj, prop)) ->
                    let! result = optionalMemberCallResult obj (EProperty(tree tmpVar, prop)) args
                    expr <- result
                | Tree(EIndex(obj, key)) ->
                    let keyName = syntheticName "optChainKey" site
                    let keyVar = EVar keyName
                    let fnName = syntheticName "optChainFn" site
                    let fnVar = EVar fnName
                    let fnNullish = EBinary(Eq, fnVar, ENull)
                    let! tail = consumePlainPostfixTail (Tree(callWithThis fnVar (tree tmpVar) args))
                    expr <-
                        Tree(ECall(
                            EArrowFunction([tmpName; keyName], [
                                SVar(fnName, Some(EIndex(tree tmpVar, keyVar)))
                                SReturn(Some(ETernary(fnNullish, EUndefined, tree tail)))
                            ]), [obj; key]))
                | _ ->
                    let! result = optionalChainResult (buildExpr state (fun () -> ECall(tree tmpVar, args)))
                    expr <- result
            | TLBracket ->
                // Optional computed: expr?.[key], with receiver preserved for
                // the immediate method-call form expr?.[key]().
                advance state |> ignore
                let! index = parseExpr state
                expect state TRBracket
                let access = buildAs state MemberShape (fun () -> EIndex(tree tmpVar, tree index))
                let! body =
                    if check state TLParen then parseTask {
                        let! args = parseCallArgs()
                        return buildExpr state (fun () -> ECall(tree access, args))
                    } else parseTask.Return access
                let! result = optionalChainResult body
                expr <- result
            | _ ->
                let name = consumeIdentifierName state
                let access = buildAs state MemberShape (fun () -> EProperty(tree tmpVar, name))
                let! body =
                    if check state TLParen then parseTask {
                        let! args = parseCallArgs()
                        return buildExpr state (fun () -> ECall(tree access, args))
                    } else parseTask.Return access
                let! result = optionalChainResult body
                expr <- result
        | TLBracket ->
            advance state |> ignore
            let! index = parseExpr state
            expect state TRBracket
            expr <- buildAs state MemberShape (fun () -> EIndex(tree expr, tree index))
        | TTemplateHead _ ->
            // Tagged template: tag`hello ${x} world` -> tag(templateObject(["hello"," world"], ["hello"," world"], site), x)
            let siteToken = state.Pos
            let headCooked, headRaw = match advance state with TTemplateHead(c, r) -> c, r | _ -> "", ""
            let cooked = if summarizing state then null else ResizeArray<string>()
            let raws = if summarizing state then null else ResizeArray<string>()
            let exprs = if summarizing state then null else ResizeArray<Expr>()
            let add c r = if not (isNull cooked) then cooked.Add c; raws.Add r
            add headCooked headRaw
            let mutable finished = false
            while not finished do
                let! e = parseExpr state
                if not (isNull exprs) then exprs.Add(tree e)
                match advance state with
                | TTemplateMiddle(c, r) -> add c r
                | TTemplateTail(c, r) -> add c r; finished <- true
                | _ -> failwith "Expected template middle or tail"
            expr <- buildExpr state (fun () ->
                let strings xs = EArray(List.ofSeq (Seq.map EString xs))
                let template = intrinsicCall TemplateObject [strings cooked; strings raws; templateSiteKey state siteToken]
                ECall(tree expr, template :: List.ofSeq exprs))
        | TTemplateNoSub _ ->
            // Tagged template with no substitutions: tag`hello` -> tag(templateObject(["hello"], ["hello"], site))
            let siteToken = state.Pos
            let text, rawText = match advance state with TTemplateNoSub(c, r) -> c, r | _ -> "", ""
            expr <- buildExpr state (fun () ->
                let template = intrinsicCall TemplateObject [EArray [EString text]; EArray [EString rawText]; templateSiteKey state siteToken]
                ECall(tree expr, [template]))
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
        | TVoid -> unary UnaryOp.Void
        | TBitNot -> unary BitNot
        | TPlusPlus -> unary PreInc
        | TMinusMinus -> unary PreDec
        | TAwait -> advance state |> ignore; noteAwait state; add PrefixAwait
        | TDelete -> unary Delete
        | _ -> more <- false
    let! baseExpr =
        if matchTok state TYield then
            if lineBreakAfterKeyword state then
                parseTask.Return(buildExpr state (fun () -> EYield EUndefined))
            else
                match peek state with
                | TStar -> parseTask {
                    advance state |> ignore
                    let! expr = parseAssignment state
                    return buildExpr state (fun () -> EYieldStar(tree expr))
                  }
                | TSemi | TRBrace | TRParen | TEof | TComma | TRBracket | TColon | TQuestion ->
                    parseTask.Return(buildExpr state (fun () -> EYield EUndefined))
                | _ -> parseTask {
                    let! expr = parseAssignment state
                    return buildExpr state (fun () -> EYield(tree expr))
                  }
        else
            let startsIife =
                state.LazyPreparse && not (summarizing state) && state.FunctionDepth = 0
                && not (isNull prefixes)
                && (match prefixes.[0] with PrefixOp (Not | Pos | Neg | BitNot | UnaryOp.Void) -> true | _ -> false)
                && (check state TFunction || (check state TAsync && checkAt state 1 TFunction))
            if startsIife then
                parseTask {
                    let saved = state.ProbablyIife
                    state.ProbablyIife <- true
                    let! inner = parsePostfix state
                    state.ProbablyIife <- saved
                    return inner
                }
            else parsePostfix state
    let mutable result = baseExpr
    if not (isNull prefixes) then
        for i = prefixes.Count - 1 downto 0 do
            match prefixes.[i] with
            | PrefixOp op ->
                checkUnaryTarget state op result
                result <- buildExpr state (fun () -> EUnary(op, tree result))
            | PrefixAwait ->
                if summarizing state then state.HasAwait <- true
                result <- buildExpr state (fun () -> EAwait(tree result))
    return result
}

and private finishPostfix state expr =
    let update op =
        checkUnaryTarget state op expr
        advance state |> ignore
        buildExpr state (fun () -> EUnary(op, tree expr))
    // No line terminator between the operand and a postfix `++` / `--` (a restricted
    // production): `x <newline> ++y` is `x; ++y`.
    match peek state with
    | TPlusPlus | TMinusMinus when lineBreakAfterKeyword state -> expr
    | TPlusPlus -> update PostInc
    | TMinusMinus -> update PostDec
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
        let operands = ResizeArray<ParsedExpr>()
        operands.Add first
        let! second = parseUnary state
        operands.Add second
        while matchTok state TStarStar do
            let! next = parseUnary state
            operands.Add next
        let mutable result = operands.[operands.Count - 1]
        for i = operands.Count - 2 downto 0 do
            result <- buildExpr state (fun () -> EBinary(Exp, tree operands.[i], tree result))
        return result
}
and private parseBinary state =
    match parseExp state with
    | Completed first ->
        match tryBinaryOp (peek state) with
        | ValueNone -> Completed first
        | ValueSome _ -> parseBinaryTail state first
    | _ as pending ->
        parseTask.Bind(pending, fun first ->
            match tryBinaryOp (peek state) with
            | ValueNone -> Completed first
            | ValueSome _ -> parseBinaryTail state first)

and private parseBinaryTail state first =
    let struct(firstOp, firstPrecedence) =
        match tryBinaryOp (peek state) with
        | ValueSome item -> item
        | ValueNone -> failwith "Expected binary operator"
    advance state |> ignore
    match parseExp state with
    | Completed second ->
        if (tryBinaryOp (peek state)).IsNone then
            Completed(buildExpr state (fun () -> binaryExpr firstOp (tree first) (tree second)))
        else parseBinaryRest state first firstOp firstPrecedence second
    | _ as pending ->
        parseTask.Bind(pending, fun second ->
            if (tryBinaryOp (peek state)).IsNone then
                Completed(buildExpr state (fun () -> binaryExpr firstOp (tree first) (tree second)))
            else parseBinaryRest state first firstOp firstPrecedence second)

and private parseBinaryRest state first firstOp firstPrecedence second = parseProduction {
        let mutable next = tryBinaryOp (peek state)
        let operands = ResizeArray<ParsedExpr>()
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
            operands.[leftIndex] <- buildExpr state (fun () -> binaryExpr op (tree operands.[leftIndex]) (tree right))
        while next.IsSome do
            let struct(op, precedence) = next.Value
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
    return buildExpr state (fun () -> ETernary(tree cond, tree thenExpr, tree elseExpr))
}

/// Lowers a destructuring pattern over `source` to steps over temporaries (named after
/// `site`), in the order of DestructuringAssignmentEvaluation / BindingInitialization: a
/// computed key, then the target's reference, then the read of the value, then its
/// default. An array pattern steps its source's iterator once per element position
/// (DestructOpen / DestructStep; a plain array whose iteration cannot be observed is
/// indexed instead) and closes it when the pattern ends first; `NeedsGuard` says whether
/// the steps also need closing on an abrupt completion (SIteratorGuard). Assignment
/// targets become `SExpr(EAssign(target, value))`, binding targets what `BindingTargets`
/// makes of a name and its value.
and private lowerPattern state (site: int) (targets: PatternTargets) (pattern: Expr) (source: Expr) =
        let prefix = syntheticName "destructTmp" site
        let temps = ResizeArray<string>()
        let fresh () =
            let name = prefix + "_" + string temps.Count
            temps.Add name
            name
        let steps = ResizeArray<Stmt>()
        let records = ResizeArray<string>()
        let mutable needsGuard = false
        let mutable arrayDepth = 0
        let step e = steps.Add(SExpr e)
        let pending = System.Collections.Generic.Stack<PatternTask>()
        pending.Push(PutTarget(pattern, source))
        while pending.Count > 0 do
            match pending.Pop() with
            | PutTarget(target, value) ->
                let target =
                    match target with
                    | ETemps _ ->
                        match expandedPatterns.TryGetValue target with
                        | true, (nested, defaultExpr, _, nestedRecords) ->
                            // Part of this pattern now: its own records are not left to a statement.
                            for record in nestedRecords do state.GuardRecords.Remove record |> ignore
                            EAssign(nested, defaultExpr)
                        | _ -> target
                    | _ -> target
                match target with
                | EAssign(inner, defaultExpr) ->
                    // The read happens inside the target's assignment, after its reference.
                    if arrayDepth > 0 then needsGuard <- true
                    // An anonymous function or class default of a name takes the name
                    // (NamedEvaluation).
                    let defaultExpr =
                        match inner with
                        | EVar name when isAnonymousFunctionDefinition defaultExpr ->
                            intrinsicCall NamedEvaluation [EString name; defaultExpr]
                        | _ -> defaultExpr
                    let valueTmp = fresh ()
                    pending.Push(PutTarget(
                        inner,
                        ETernary(EBinary(StrictEq, EAssign(EVar valueTmp, value), EUndefined),
                                 defaultExpr, EVar valueTmp)))
                | EArray items ->
                    if arrayDepth > 0 then needsGuard <- true
                    let sourceTmp = fresh ()
                    let record = fresh ()
                    let isRecord = fresh ()
                    records.Add record
                    step (EAssign(EVar sourceTmp, value))
                    step (EAssign(EVar record, intrinsicCall DestructOpen [EVar sourceTmp]))
                    step (EAssign(EVar isRecord, EBinary(StrictNe, EVar record, EVar sourceTmp)))
                    let hasRest = List.exists (function ESpread _ -> true | _ -> false) items
                    pending.Push(ArrayEnd(record, isRecord, hasRest))
                    arrayDepth <- arrayDepth + 1
                    for index, item in List.rev (List.mapi (fun i item -> i, item) items) do
                        let position = ENumber(float index)
                        match item with
                        | EUndefined -> pending.Push(PutTarget(Elision.expr, EUndefined))
                        | elided when Elision.isElision elided ->
                            pending.Push(PutTarget(
                                Elision.expr,
                                ETernary(EVar isRecord, intrinsicCall DestructStep [EVar record; position], EUndefined)))
                        | ESpread restTarget ->
                            pending.Push(PutTarget(restTarget, intrinsicCall DestructRest [EVar record; position]))
                        | _ ->
                            pending.Push(PutTarget(
                                item,
                                ETernary(EVar isRecord,
                                         intrinsicCall DestructStep [EVar record; position],
                                         EIndex(EVar record, position))))
                | EObject props ->
                    if arrayDepth > 0 then needsGuard <- true
                    let sourceTmp = fresh ()
                    step (EAssign(EVar sourceTmp, value))
                    if List.isEmpty props then
                        // RequireObjectCoercible
                        step (intrinsicCall CopyDataExcluding [EUndefined; EVar sourceTmp; EArray []])
                    else pending.Push(ObjectProps(EVar sourceTmp, props, []))
                | elided when Elision.isElision elided ->
                    match value with
                    | EUndefined -> ()
                    | _ -> step value
                | _ ->
                    match targets, target with
                    | BindingTargets bind, EVar name -> steps.Add(bind name value)
                    | BindingTargets _, _ -> failAt state "Invalid destructuring target"
                    | AssignmentTargets, _ ->
                        if not (Expr.isLValue target) then failAt state "Invalid assignment target"
                        match target with
                        | EVar _ -> ()
                        | _ -> if arrayDepth > 0 then needsGuard <- true
                        step (EAssign(target, value))
            | ObjectProps(sourceExpr, props, keys) ->
                match props with
                | [] -> ()
                | (propKey, target) :: rest ->
                    match propKey with
                    | PropName name ->
                        pending.Push(ObjectProps(sourceExpr, rest, EString name :: keys))
                        let ok, idx =
                            System.UInt32.TryParse(
                                name,
                                System.Globalization.NumberStyles.None,
                                System.Globalization.CultureInfo.InvariantCulture)
                        let lookup =
                            if ok && idx < System.UInt32.MaxValue
                               && idx.ToString(System.Globalization.CultureInfo.InvariantCulture) = name then
                                EIndex(sourceExpr, ENumber(float idx))
                            else
                                EProperty(sourceExpr, name)
                        pending.Push(PutTarget(target, lookup))
                    | PropProto ->
                        pending.Push(ObjectProps(sourceExpr, rest, EString "__proto__" :: keys))
                        pending.Push(PutTarget(target, EProperty(sourceExpr, "__proto__")))
                    | PropExpr keyExpr ->
                        // The key is evaluated before the target's reference.
                        let keyTmp = fresh ()
                        step (EAssign(EVar keyTmp, keyExpr))
                        pending.Push(ObjectProps(sourceExpr, rest, EVar keyTmp :: keys))
                        pending.Push(PutTarget(target, EIndex(sourceExpr, EVar keyTmp)))
                    | PropSpread ->
                        // CopyDataProperties without the keys named before it: the target's
                        // reference first, then the copy.
                        pending.Push(ObjectProps(sourceExpr, rest, keys))
                        pending.Push(PutTarget(
                            target,
                            intrinsicCall CopyDataExcluding [EObject []; sourceExpr; EArray(List.rev keys)]))
                    | PropGetter _ | PropSetter _ | PropComputedAccessor _ -> failAt state "Invalid assignment target"
            | ArrayEnd(record, isRecord, hasRest) ->
                arrayDepth <- arrayDepth - 1
                if not hasRest then
                    step (ETernary(EVar isRecord, intrinsicCall DestructClose [EVar record; EBool false], EUndefined))
        { Temps = List.ofSeq temps; Steps = List.ofSeq steps; Records = List.ofSeq records; NeedsGuard = needsGuard }

/// The statements of a lowered pattern: its temporaries, then its steps (guarded when an
/// abrupt completion must close an iterator).
and private patternStatements (lowering: PatternLowering) : Stmt list =
    let decls = lowering.Temps |> List.map (fun t -> SSyntheticDecl(t, EUndefined))
    let body =
        if lowering.NeedsGuard then [SIteratorGuard(lowering.Steps, lowering.Records)]
        else lowering.Steps
    decls @ body

/// A binding pattern (declarations, parameters, catch parameters, for-in/of heads)
/// initialized from `source`.
and private bindingStatements state (site: int) (makeDecl: string -> Expr -> Stmt) (pattern: Expr) (source: Expr) =
    patternStatements (lowerPattern state site (BindingTargets makeDecl) pattern source)

/// A destructuring assignment as a statement: its value is not used.
and private assignmentStatements state (site: int) (pattern: Expr) (rhs: Expr) =
    patternStatements (lowerPattern state site AssignmentTargets pattern rhs)

/// A destructuring assignment as an expression (its value is the right-hand side). Its
/// steps are inline, in the function that evaluates it, over temporaries that are locals
/// of that function (ETemps), so an `await` or `yield` anywhere in the pattern suspends
/// that function. When an abrupt completion of the steps must close an iterator, a
/// pattern that suspends leaves its iterator records to the statement that contains it
/// (`GuardRecords`: SIteratorGuard around that statement; a record not yet opened, or
/// done, closes as nothing), and one that does not is the statement form in an invoked
/// arrow (whose `this`, `arguments` and `new.target` are the enclosing function's). An
/// expression statement gets the statement form directly (`expressionStatement`).
and private desugarDestructuringAssignment state site pattern rhs =
        let resultTmp = syntheticName "destructValue" site
        let lowering = lowerPattern state site AssignmentTargets pattern (EVar resultTmp)
        let expansion =
            if lowering.NeedsGuard && not (astContains SuspendQuery (QueryExpr pattern)) then
                ECall(EArrowFunction([], SSyntheticDecl(resultTmp, rhs) :: patternStatements lowering @ [SReturn(Some(EVar resultTmp))]), [])
            else
                let steps = lowering.Steps |> List.map (function SExpr e -> e | _ -> invalidOp "assignment pattern step")
                ETemps(resultTmp :: lowering.Temps, EComma(EAssign(EVar resultTmp, rhs) :: steps @ [EVar resultTmp]))
        let leftRecords =
            match expansion with
            | ETemps _ when lowering.NeedsGuard ->
                state.GuardRecords.AddRange lowering.Records
                lowering.Records
            | _ -> []
        expandedPatterns.Add(expansion, (pattern, rhs, site, leftRecords))
        expansion

/// An expression statement; a destructuring assignment gets its statement form.
and private expressionStatement state (e: Expr) =
    match e with
    | ETemps _ | ECall(EArrowFunction _, []) ->
        match expandedPatterns.TryGetValue e with
        | true, (pattern, rhs, site, leftRecords) ->
            // The statement form guards its own records.
            for record in leftRecords do state.GuardRecords.Remove record |> ignore
            let lowering = lowerPattern state site AssignmentTargets pattern rhs
            SSeq(patternStatements lowering)
        | _ -> SExpr e
    | _ -> SExpr e

and private hasAssignmentToken state =
    let token = peek state
    token = TAssign || (tryCompoundOp token).IsSome

and private consumeAssignmentOperator state expr =
    if matchTok state TAssign then
        match expr with
        | Tree(EArray _ | EObject _) | Shape MemberShape -> ()
        | Shape(PatternShape true) -> notePatternAssign state
        | Shape(NameShape name) -> noteAssign state name
        | Shape EvalShape -> noteAssign state "eval"
        | Tree node when Expr.isLValue node -> ()
        | _ -> failAt state "Invalid assignment target"
        SimpleAssignment state.Tokens.[state.Pos - 1].Offset
    else
        match tryCompoundOp (peek state) with
        | Some op ->
            advance state |> ignore
            if not (assignable expr) then failAt state "Invalid assignment target"
            match expr with
            | Shape(NameShape name) -> noteAssign state name
            | Shape EvalShape -> noteAssign state "eval"
            | _ -> ()
            CompoundAssignment op
        | None -> failAt state "Expected assignment operator"

and private assignmentResult state lhs op rhs =
    match op, lhs with
    | SimpleAssignment site, Tree((EArray _ | EObject _) as pattern) ->
        Tree(desugarDestructuringAssignment state site pattern (tree rhs))
    | SimpleAssignment _, Tree e -> Tree(EAssign(e, tree rhs))
    | CompoundAssignment compound, Tree e -> Tree(ECompoundAssign(compound, e, tree rhs))
    // An inline destructuring (ETemps); inside a literal, a nested pattern with a default.
    | SimpleAssignment _, Shape(PatternShape _) -> Shape DefaultShape
    | SimpleAssignment _, Shape _ -> Shape DefaultShape
    | CompoundAssignment _, Shape _ -> Shape ValueShape

and private parseAssignment state =
    let coverAllowed = state.CoverAllowed
    state.CoverAllowed <- false
    let coverBefore = state.CoverPending
    let finish (expr: ParsedExpr) =
        if state.CoverPending > coverBefore then
            // A literal element keeps its shorthand initializers only while it may still
            // become a pattern: `[{a = 0}] = x`, not `[{a = 0}.x] = x` or `[b = {a = 0}] = x`.
            let mayBePattern =
                match expr with
                | Tree(EArray _ | EObject _) | Shape(PatternShape _) -> true
                | _ -> false
            if not coverAllowed || not mayBePattern then
                failAt state "SyntaxError: Invalid shorthand property initializer"
        expr
    let afterLeft expr =
        if hasAssignmentToken state then
            // A pattern on the left of `=` takes the shorthand initializers inside it.
            match expr with
            | Tree(EArray _ | EObject _) | Shape(PatternShape _) when peek state = TAssign ->
                state.CoverPending <- coverBefore
            | _ -> ()
            match parseAssignmentTail state expr with
            | Completed result -> Completed(finish result)
            | pending -> parseTask.Bind(pending, fun result -> Completed(finish result))
        else Completed(finish expr)
    match parseTernary state with
    | Completed expr -> afterLeft expr
    | _ as pending -> parseTask.Bind(pending, fun expr -> afterLeft expr)

/// An element of an array or object literal: a shorthand initializer in it may still
/// become part of a pattern.
and private parseLiteralElement state =
    state.CoverAllowed <- true
    parseAssignment state

and private parseAssignmentTail state lhs =
    let op = consumeAssignmentOperator state lhs
    let coverBefore = state.CoverPending
    match parseTernary state with
    | Completed rhs ->
        if hasAssignmentToken state then parseAssignmentRest state lhs op coverBefore rhs
        else Completed(assignmentResult state lhs op rhs)
    | _ as pending ->
        parseTask.Bind(pending, fun rhs ->
            if hasAssignmentToken state then parseAssignmentRest state lhs op coverBefore rhs
            else Completed(assignmentResult state lhs op rhs))

/// `a = b = c ...`: each middle operand that is a pattern (`[a] = [b = 1] = x`) takes
/// the shorthand initializers inside it (`coverBefore`: CoverPending before it).
and private parseAssignmentRest state first firstOp coverBefore second = parseTask {
    let pending = ResizeArray<struct (ParsedExpr * AssignmentOperator)>()
    pending.Add(struct (first, firstOp))
    let mutable expr = second
    let mutable exprCover = coverBefore
    while hasAssignmentToken state do
        match expr with
        | Tree(EArray _ | EObject _) | Shape(PatternShape _) when peek state = TAssign ->
            state.CoverPending <- exprCover
        | _ -> ()
        let op = consumeAssignmentOperator state expr
        pending.Add(struct (expr, op))
        exprCover <- state.CoverPending
        let! nextExpr = parseTernary state
        expr <- nextExpr
    let mutable result = expr
    for i = pending.Count - 1 downto 0 do
        let struct (lhs, op) = pending.[i]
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
    let exprs = if summarizing state then null else ResizeArray<Expr>()
    if not (isNull exprs) then exprs.Add(tree first)
    while peek state = TComma do
        advance state |> ignore
        let! next = parseAssignment state
        if not (isNull exprs) then exprs.Add(tree next)
    return buildExpr state (fun () -> EComma(List.ofSeq exprs))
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
        return [], (if summarizing state then [] else [FunctionInfo.lengthStmt 0])
    else
        let eager = not (summarizing state)
        let items = if eager then ResizeArray<string>() else null
        let defaults = if eager then ResizeArray<Stmt>() else null
        while not (check state TRParen) && not (atEnd state) do
            let rest = matchTok state TDotDotDot
            if rest then
                formalLengthFixed <- true
                state.Header.NonSimple <- true
            let! name = parseTask {
                if check state TLBrace || check state TLBracket then
                    state.Header.NonSimple <- true
                    paramCounter <- paramCounter + 1
                    let prefix = if rest then "restPatternTmp" elif check state TLBracket then "arrayParamTmp" else "objectParamTmp"
                    let name = if eager then syntheticName prefix paramCounter else ""
                    let site = (currentTokenInfo state).Offset
                    let ownStart = if eager then defaults.Count else 0
                    let! pattern = parseBindingPattern state (bindParameter state)
                    if eager then
                        defaults.AddRange(bindingStatements state site (fun n expr -> SVar(n, Some expr)) pattern (EVar name))
                    if not rest && matchTok state TAssign then
                        formalLengthFixed <- true
                        let! value = parseAssignment state
                        if eager then
                            defaults.Insert(ownStart, SIf(EBinary(StrictEq, EVar name, EUndefined),
                                                          SExpr(EAssign(EVar name, tree value)), None))
                    elif not formalLengthFixed then formalLength <- formalLength + 1
                    return name
                else
                    match tryConsumeIdent state with
                    | Some name ->
                        bindParameter state name
                        if not rest && matchTok state TAssign then
                            state.Header.NonSimple <- true
                            formalLengthFixed <- true
                            let! value = parseAssignment state
                            if eager then
                                defaults.Add(SIf(EBinary(StrictEq, EVar name, EUndefined),
                                                 SExpr(EAssign(EVar name, tree value)), None))
                        elif not formalLengthFixed then formalLength <- formalLength + 1
                        return name
                    | None -> return failAt state "Expected parameter name"
            }
            if eager then items.Add(if rest then "..." + name else name)
            if not (check state TRParen) then
                if rest then failAt state "Rest parameter must be last"
                expect state TComma
        expect state TRParen
        if not eager then return [], []
        else
            let bindings = List.ofSeq defaults
            return List.ofSeq items, FunctionInfo.lengthStmt formalLength ::
                       (if bindings.IsEmpty then [] else bindings @ [FunctionInfo.paramsEndStmt])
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
and private parseImport state : Parse<Stmt option> =
    let emit clause path = if summarizing state then None else Some(SImport(clause, path))
    let bind name = declareLexical state name
    expect state TImport
    match peek state with
    | TString path ->
        // import "module" (side-effect only)
        advance state |> ignore
        matchTok state TSemi |> ignore
        parseTask.Return(emit ImportSideEffect path)
    | TStar ->
        // import * as ns from "..."
        advance state |> ignore
        expect state TAs
        let ns = match advance state with TIdent n -> n | _ -> failwith "Expected namespace name"
        let path = expectFromPath state
        bind ns
        parseTask.Return(emit (ImportNamespace ns) path)
    | TLBrace ->
        // import { foo, bar as baz } from "..."
        advance state |> ignore
        let specs = ResizeArray<string * string>()
        while not (check state TRBrace) && not (atEnd state) do
            let imported = consumeIdentifierName state
            let local =
                if matchTok state TAs then consumeIdentifierName state
                else imported
            bind local
            if not (summarizing state) then specs.Add((imported, local))
            if not (check state TRBrace) then expect state TComma
        expect state TRBrace
        let path = expectFromPath state
        parseTask.Return(emit (ImportNamed(List.ofSeq specs)) path)
    | TIdent _ ->
        // import foo from "..."
        // import foo, { bar } from "..."
        // import foo, * as ns from "..."
        let name = match advance state with TIdent n -> n | _ -> failwith "unreachable"
        bind name
        if matchTok state TComma then
            match peek state with
            | TLBrace ->
                // import foo, { bar, baz } from "..."
                advance state |> ignore
                let specs = ResizeArray<string * string>()
                specs.Add(("default", name))
                while not (check state TRBrace) && not (atEnd state) do
                    let imported = consumeIdentifierName state
                    let local =
                        if matchTok state TAs then consumeIdentifierName state
                        else imported
                    bind local
                    if not (summarizing state) then specs.Add((imported, local))
                    if not (check state TRBrace) then expect state TComma
                expect state TRBrace
                let path = expectFromPath state
                parseTask.Return(emit (ImportNamed(List.ofSeq specs)) path)
            | TStar ->
                // import foo, * as ns from "..."
                advance state |> ignore
                expect state TAs
                let ns = match advance state with TIdent n -> n | _ -> failwith "Expected namespace name"
                let path = expectFromPath state
                // Emit both default + namespace as a named import with default binding
                let specs = [("default", name)]
                bind ns
                parseTask.Return(if summarizing state then None else Some(SBlock [SImport(ImportNamed specs, path); SImport(ImportNamespace ns, path)]))
            | _ -> failwith "Expected '{' or '*' after comma in import"
        else
            let path = expectFromPath state
            parseTask.Return(emit (ImportDefault name) path)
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
            | TFunction -> parseFunctionExpr state
            | TClass -> parseClassExpr state
            | _ -> parseTask {
                let! expr = parseAssignment state
                matchTok state TSemi |> ignore
                return expr
              }
        return tryTree expr |> Option.map SExportDefault
    | TStar ->
        advance state |> ignore
        let path = expectFromPath state
        return if summarizing state then None else Some(SExport(ExportAllFrom path))
    | TLBrace ->
        advance state |> ignore
        let specs = ResizeArray<string * string>()
        while not (check state TRBrace) && not (atEnd state) do
            let local = consumeIdentifierName state
            let exported = if matchTok state TAs then consumeIdentifierName state else local
            specs.Add((local, exported))
            if not (check state TRBrace) then expect state TComma
        expect state TRBrace
        let specList = List.ofSeq specs
        if peek state = TFrom then
            let path = expectFromPath state
            return if summarizing state then None else Some(SExport(ExportFrom(specList, path)))
        else
            matchTok state TSemi |> ignore
            for name, _ in specList do noteReference state name
            return if summarizing state then None else Some(SExport(ExportNames specList))
    | TFunction ->
        let! decl = parseFunctionDecl state
        return Option.map (ExportDecl >> SExport) decl
    | TAsync ->
        let! decl = parseAsyncFunctionDecl state
        return Option.map (ExportDecl >> SExport) decl
    | TClass ->
        let! decl = parseClassDecl state
        return Option.map (ExportDecl >> SExport) decl
    | TVar ->
        let! decl = parseVarDecl state
        return Option.map (ExportDecl >> SExport) decl
    | TLet ->
        let! decl = parseLetDecl state
        return Option.map (ExportDecl >> SExport) decl
    | TConst ->
        let! decl = parseConstDecl state
        return Option.map (ExportDecl >> SExport) decl
    | _ -> return failwith "Unexpected token after 'export'"
}


// ============================================================================
// Statement parsing
// ============================================================================

and private scopedBlock<'T> (state: ParserState) (parse: unit -> Parse<'T>) : Parse<'T> = parseTask {
    let outer = state.Declarations
    state.Declarations <- DeclarationRegion(outer,null,false)
    let scoped = summarizing state
    if scoped then pushScope state false
    let! result = parse ()
    state.Declarations <- outer
    if scoped then finishLexicalScope state
    return result
}
/// A concise arrow body takes the iterator records its expression left (`GuardRecords`).
and private guardConciseBody state (mark: int) (body: Stmt list) =
    if state.GuardRecords.Count > mark then
        let records = List.ofSeq (state.GuardRecords.GetRange(mark, state.GuardRecords.Count - mark))
        state.GuardRecords.RemoveRange(mark, state.GuardRecords.Count - mark)
        if List.isEmpty body then body else [SIteratorGuard(body, records)]
    else body

and private parseStatementList state close trackDirectives =
    let statements = if summarizing state then null else ResizeArray<Stmt>()
    let mutable directives = trackDirectives
    let mutable strictDirective = false
    let accept start stmt =
        let mutable isStrict = false
        if directives then
            match state.Tokens.[start].Token with
            | TString s when state.Pos = start+1 || (state.Pos = start+2 && state.Tokens.[start+1].Token = TSemi) ->
                let token = state.Tokens.[start]
                if s = "use strict" && token.EndOffset-token.Offset = 12 then
                    isStrict <- true
                    strictDirective <- true
                    state.Strict <- true
            | _ -> directives <- false
        match stmt with
        | Some s ->
            if isStrict then statements.Add SUseStrict
            else
                statements.Add s
                recordStatementPosition state start s
        | None -> ()
    let rec more () =
        let mutable pending = ValueNone
        while pending.IsNone && not (check state close) && not (atEnd state) do
            let start = state.Pos
            match parseStmt state with
            | Completed s -> accept start s
            | task -> pending <- ValueSome(parseTask.Bind(task, fun s -> accept start s; more ()))
        match pending with
        | ValueSome task -> task
        | ValueNone ->
            expect state close
            let body = if isNull statements then [] else List.ofSeq statements
            Completed(struct(body,strictDirective))
    more ()
and private parseBracedStatements state directives =
    expect state TLBrace
    parseStatementList state TRBrace directives

and private parseBlock state =
    scopedBlock state (fun () -> parseTask {
        let! struct(body,_) = parseBracedStatements state false
        return body
    })

and private tryConsumeSavedChild state =
    let arr = state.SavedChildren
    if arr.Length = 0 then ValueNone
    else
        let cur = state.SavedChildCursor
        if cur < arr.Length && arr.[cur].StartToken = state.Pos then
            state.SavedChildCursor <- cur + 1
            ValueSome arr.[cur]
        else
            let mutable lo = 0
            let mutable hi = arr.Length - 1
            let mutable foundIdx = -1
            while lo <= hi && foundIdx < 0 do
                let mid = (lo + hi) >>> 1
                let s = arr.[mid].StartToken
                if s = state.Pos then foundIdx <- mid
                elif s < state.Pos then lo <- mid + 1
                else hi <- mid - 1
            if foundIdx >= 0 then
                state.SavedChildCursor <- foundIdx + 1
                ValueSome arr.[foundIdx]
            else
                ValueNone

and private parseFunctionBody state expressionBody = parseTask {
    let isIife = state.ProbablyIife
    state.ProbablyIife <- false
    let firstTokenIndex = state.Pos
    let first = currentTokenInfo state
    let enclosingStrict = state.Strict
    let outerSummary = summarizing state
    let parseContents () = parseTask {
        let outer = state.Declarations
        state.Declarations <- DeclarationRegion(null,state.Header,false)
        if expressionBody then
            let mark = state.GuardRecords.Count
            let start = state.Pos
            let! expr = parseAssignment state
            let body =
                match tryTree expr with
                | Some e ->
                    let stmt = SReturn(Some e)
                    recordStatementPosition state start stmt
                    [stmt]
                | None -> []
            let body = guardConciseBody state mark body
            state.Declarations <- outer
            return struct(body,false)
        else
            let! result = parseBracedStatements state true
            state.Declarations <- outer
            return result
    }
    let savedChild =
        if state.LazyPreparse then tryConsumeSavedChild state
        else ValueNone
    match savedChild with
    | ValueSome child ->
        state.Pos <- child.EndToken
        ParserThreadState.PrivateScopeCounter <- child.PrivateFinish
        return [SDeferredBody child]
    | ValueNone ->
        if not state.LazyPreparse || (isIife && not outerSummary) then
            let! struct(body,strictDirective) = parseContents ()
            validateParameterHeader state strictDirective
            state.Strict <- enclosingStrict
            return body
        else
            let privateStart = ParserThreadState.PrivateScopeCounter
            let outerChildren = state.Children
            let outerEval, outerThis, outerAwait = state.HasDirectEval, state.UsesThis, state.HasAwait
            state.HasDirectEval <- false
            state.UsesThis <- false
            state.HasAwait <- false
            state.Children <- ResizeArray()
            let privateNames, privateScopes = ParserThreadState.PrivateSymbolMap, ParserThreadState.PrivateSymbolStack
            pushScope state true
            pushScope state false
            let! struct(_,strictDirective) = parseContents ()
            validateParameterHeader state strictDirective
            let strict = state.Strict
            state.Strict <- enclosingStrict
            let lexical = state.Scope.Bound.ToList()
            let usesArguments =
                state.Scope.References.Contains "arguments" && not (state.Scope.Bound.Contains "arguments")
                && not state.Scope.DeclaresArgumentsFunction
            finishLexicalScope state
            let scope = state.Scope
            state.Scope <- scope.Parent
            let vars = scope.Bound.ToList()
            let references = scope.References.DrainFree scope.Bound
            let assigned = scope.Assigned.DrainFree scope.Bound
            let hasPat = scope.HasPatternAssign
            if state.SourceId < 0 then state.SourceId <- Js.Runtime.FuncTable.registerSource state.OriginalInput
            let endTokenIndex = state.Pos
            let last = state.Tokens.[endTokenIndex - 1]
            let next = currentTokenInfo state
            let span = {
                Source = state.OriginalInput; Tokens = state.Tokens; StartToken = firstTokenIndex; EndToken = endTokenIndex
                Start = first.Offset; Finish = last.EndOffset
                StartLine = first.Line; StartColumn = first.Column
                ResumeOffset = next.Offset; ResumeLine = next.Line; ResumeColumn = next.Column
                EndsDivisionContext = Lexer.isDivisionContext last.Token
                SuperHome = None; PrivateStart = privateStart; PrivateFinish = ParserThreadState.PrivateScopeCounter; SourceId = state.SourceId; ModuleUrl = state.ModuleUrl
                PrivateNames = privateNames; PrivateScopes = privateScopes; Children = List.ofSeq state.Children
                IsExpression = expressionBody; IsStrict = strict; HasDirectEval = state.HasDirectEval
                UsesThis = state.UsesThis; HasAwait = state.HasAwait; UsesArguments = usesArguments
                VarNames = vars; LexicalNames = lexical; References = references
                Assigned = assigned; HasPatternAssign = hasPat }
            state.HasDirectEval <- outerEval || span.HasDirectEval
            state.UsesThis <- outerThis || span.UsesThis
            state.HasAwait <- outerAwait || span.HasAwait
            state.Children <- outerChildren
            if outerSummary then
                outerChildren.Add span
                for name in references do noteReference state name
                for name in assigned do noteAssign state name
                if hasPat then notePatternAssign state
            if traceDeferredBodies then
                state.DeferredBodies <- state.DeferredBodies + 1
                // Descendants are already included in the outermost omitted slice.
                if not outerSummary then state.DeferredBodyUnits <- state.DeferredBodyUnits + span.Finish - span.Start
                traceDeferredBody "admitted" span
            return if outerSummary then [] else [SDeferredBody span]
}
/// Record where statement `stmt` starts: at token `start` (StatementPositions).
and private recordStatementPosition state (start: int) (stmt: Stmt) =
    match stmt with
    | SEmpty | SUseStrict | SDeferredBody _ -> ()
    | _ when start < 0 || start >= state.Limit -> ()
    | _ ->
        if state.SourceId < 0 then state.SourceId <- Js.Runtime.FuncTable.registerSource state.OriginalInput
        let token = state.Tokens.[start]
        StatementPositions.record stmt (SourcePosition(state.SourceId, token.Line, token.Column))
and private emitStmt state build : Stmt option =
    if summarizing state then None else Some(build ())
/// A statement; one whose expressions left iterator records to close on an abrupt
/// completion (`GuardRecords`) is guarded (SIteratorGuard). A label stays on its loop.
and private parseStmt state : Parse<Stmt option> =
    let mark = state.GuardRecords.Count
    let finish (stmt: Stmt option) =
        let stmt =
            match stmt with
            | Some(SLabel(label, SIteratorGuard([inner], records))) -> Some(SIteratorGuard([SLabel(label, inner)], records))
            | _ -> stmt
        if state.GuardRecords.Count > mark then
            let records = List.ofSeq (state.GuardRecords.GetRange(mark, state.GuardRecords.Count - mark))
            state.GuardRecords.RemoveRange(mark, state.GuardRecords.Count - mark)
            stmt |> Option.map (fun s -> SIteratorGuard([s], records))
        else stmt
    match parseStmtInner state with
    | Completed stmt -> Completed(finish stmt)
    | pending -> parseTask.Bind(pending, fun stmt -> Completed(finish stmt))

and private parseStmtInner state : Parse<Stmt option> =
    match peek state with
    | TVar -> parseVarDecl state
    | TLet -> parseLetDecl state
    | TConst -> parseConstDecl state
    | TFunction -> parseFunctionDecl state
    | TAsync when checkAt state 1 TFunction
                   && state.Tokens.[state.Pos + 1].Line = state.Tokens.[state.Pos].Line -> parseAsyncFunctionDecl state
    | TImport when not (checkAt state 1 TLParen || checkAt state 1 TDot) -> parseImport state
    | TExport -> parseExport state
    | TIf -> parseIf state
    | TWhile -> parseWhile state
    | TDo -> parseDoWhile state
    | TFor -> scopedBlock state (fun () -> parseFor state [])
    | TSwitch -> scopedBlock state (fun () -> parseSwitch state)
    | TReturn -> parseReturn state
    | TThrow -> parseThrow state
    | TTry -> parseTryCatch state
    | TClass -> parseClassDecl state
    | TBreak ->
        advance state |> ignore
        let label = tryLabelAfterKeyword state
        matchTok state TSemi |> ignore
        Completed(emitStmt state (fun () -> SBreak label))
    | TContinue ->
        advance state |> ignore
        let label = tryLabelAfterKeyword state
        matchTok state TSemi |> ignore
        Completed(emitStmt state (fun () -> SContinue label))
    | TSemi -> advance state |> ignore; Completed(emitStmt state (fun () -> SEmpty))
    | TLBrace -> parseStmtNested state
    | TIdent "with" when checkAt state 1 TLParen -> parseStmtNested state
    | TIdent _ when checkAt state 1 TColon -> parseStmtNested state
    | _ ->
        let finish expr =
            matchTok state TSemi |> ignore
            if summarizing state then Completed None
            else Completed(Some(expressionStatement state (tree expr)))
        match parseExpr state with
        | Completed expr -> finish expr
        | pending -> parseTask.Bind(pending, fun expr -> finish expr)

and private parseStmtNested state : Parse<Stmt option> = parseProduction {
    match peek state with
    | TLBrace ->
        let! body = parseBlock state
        return emitStmt state (fun () -> SBlock body)
    | TIdent "with" when state.Pos + 1 < state.Limit && state.Tokens.[state.Pos + 1].Token = TLParen ->
        advance state |> ignore  // consume 'with'
        if state.Strict then failAt state "with is not allowed in strict code"
        if summarizing state then state.HasDirectEval <- true
        expect state TLParen
        let! expr = parseExpr state
        expect state TRParen
        // The body is any Statement (`with (o) x = 1;`); a block keeps its statements.
        let! body = parseStmt state
        return emitStmt state (fun () ->
            match body.Value with
            | SBlock statements -> SWith(tree expr, statements)
            | statement -> SWith(tree expr, [ statement ]))
    | TIdent _ when state.Pos + 1 < state.Limit && state.Tokens.[state.Pos + 1].Token = TColon ->
        // Gather contiguous labels before parsing their shared statement.
        let labels = ResizeArray<string>()
        while (match peek state with
               | TIdent _ when checkAt state 1 TColon -> true
               | _ -> false) do
            let label =
                match advance state with
                | TIdent n when n.Length > 0 && n.[0] = '\\' -> failAt state "A reserved word cannot be a label"
                | TIdent n -> n
                | _ -> failwith "unreachable"
            expect state TColon
            labels.Add label
        if check state TFor && checkAt state 1 TAwait then
            return! scopedBlock state (fun () -> parseFor state (List.ofSeq labels))
        else
            let! innerStmt = parseStmt state
            return Option.map (fun inner -> List.foldBack (fun name body -> SLabel(name, body)) (List.ofSeq labels) inner) innerStmt
    | _ -> return failwith "Unexpected nested statement"
}
/// A binding pattern (`[a, {b = 1}]`, after `let`, in a parameter list, a catch clause
/// or a for-in/of head) as a pattern expression: names are EVar, a default an EAssign, a
/// rest element an ESpread (array) or a PropSpread entry (object), a hole the elision
/// marker. Each name is passed to `bind`. In a scope parse the result is a placeholder.
and private parseBindingPattern state (bind: string -> unit) : Parse<Expr> = parseTask {
    let eager = not (summarizing state)
    let frames = Stack<BindingPatternFrame>()
    let openFrame () =
        let isArray = match advance state with TLBracket -> true | TLBrace -> false | _ -> failAt state "Expected binding pattern"
        frames.Push { IsArray = isArray; Items = ResizeArray(); Props = ResizeArray(); Key = None; Rest = false }
    let add (f: BindingPatternFrame) (key: PropKey) (target: Expr) =
        if f.IsArray then f.Items.Add target else f.Props.Add(key, target)
    let separator (f: BindingPatternFrame) =
        if not (check state (if f.IsArray then TRBracket else TRBrace)) then expect state TComma
    let bindingName () =
        match tryConsumeIdent state with
        | Some name -> bind name; name
        | None -> failAt state "Expected binding name"
    let nestedNext () = check state TLBracket || check state TLBrace
    openFrame ()
    let mutable result = EUndefined
    let mutable finished = false
    while not finished do
        let f = frames.Peek()
        let close = if f.IsArray then TRBracket else TRBrace
        if check state close || atEnd state then
            expect state close
            frames.Pop() |> ignore
            let pattern = if f.IsArray then EArray(List.ofSeq f.Items) else EObject(List.ofSeq f.Props)
            if frames.Count = 0 then
                result <- pattern
                finished <- true
            else
                let parent = frames.Peek()
                if parent.Rest then
                    parent.Rest <- false
                    add parent PropSpread (ESpread pattern)
                    if not (check state TRBracket) then failAt state "Rest element must be last"
                else
                    let key = defaultArg parent.Key PropSpread
                    parent.Key <- None
                    if matchTok state TAssign then
                        let! fallback = parseAssignment state
                        add parent key (if eager then EAssign(pattern, tree fallback) else pattern)
                    else add parent key pattern
                    separator parent
        elif matchTok state TDotDotDot then
            if f.IsArray && nestedNext () then
                f.Rest <- true
                openFrame ()
            else
                let name = bindingName ()
                add f PropSpread (if f.IsArray then ESpread(EVar name) else EVar name)
                if not (check state close) then failAt state "Rest element must be last"
        elif f.IsArray then
            if matchTok state TComma then
                f.Items.Add Elision.expr
            elif nestedNext () then
                openFrame ()
            else
                let name = bindingName ()
                if matchTok state TAssign then
                    let! fallback = parseAssignment state
                    add f PropSpread (if eager then EAssign(EVar name, tree fallback) else EVar name)
                else add f PropSpread (EVar name)
                separator f
        else
            let mutable key = PropSpread
            let mutable shorthand = None
            if matchTok state TLBracket then
                let! keyExpr = parseAssignment state
                expect state TRBracket
                expect state TColon
                key <- PropExpr(if eager then tree keyExpr else EUndefined)
            else
                let tok = peek state
                let name = consumeLiteralPropertyName state
                key <- PropName name
                if not (matchTok state TColon) then
                    if (tryIdent tok).IsNone then failAt state "Expected ':' after destructuring property name"
                    bind name
                    shorthand <- Some name
            match shorthand with
            | None when nestedNext () ->
                f.Key <- Some key
                openFrame ()
            | _ ->
                let name = match shorthand with Some n -> n | None -> bindingName ()
                if matchTok state TAssign then
                    let! fallback = parseAssignment state
                    add f key (if eager then EAssign(EVar name, tree fallback) else EVar name)
                else add f key (EVar name)
                separator f
    return result
}
/// Desugar destructuring into multiple var/let/const declarations
/// makeDecl: function to create a declaration statement from (name, initExpr)
and private desugarDestructuring state makeDecl bind : Parse<Stmt option> = parseTask {
    let site = (currentTokenInfo state).Offset
    let! pattern = parseBindingPattern state bind
    expect state TAssign
    let! init = parseAssignment state
    return emitStmt state (fun () -> SSeq(bindingStatements state site makeDecl pattern (tree init)))
}
and private parseOptionalAssignment state : Parse<Expr option> = parseTask {
    if matchTok state TAssign then
        let! expr = parseAssignment state
        return tryTree expr
    else return None
}

and private declarationBinder state kind name =
    if kind = TVar then
        registerVar state name
        bindVar state name
    else declareLexical state name
and private declaration kind name init =
    match kind, init with
    | TVar, _ -> SVar(name,init)
    | TLet, _ -> SLet(name,init)
    | TConst, Some e -> SConst(name,e)
    | _ -> failwith "const requires initializer"

and private parseDeclarator state kind = parseTask {
    let bind = declarationBinder state kind
    if check state TLBrace || check state TLBracket then
        return! desugarDestructuring state (fun n e -> declaration kind n (Some e)) bind
    else
        let name = match tryConsumeIdent state with Some n -> n | None -> failAt state "Expected binding name"
        bind name
        if kind = TConst && not (check state TAssign) then failAt state "const requires initializer"
        let! init = parseOptionalAssignment state
        return emitStmt state (fun () -> declaration kind name init)
}

and private parseDeclarations state kind = parseProduction {
    expect state kind
    let! first = parseDeclarator state kind
    if not (check state TComma) then
        matchTok state TSemi |> ignore
        return first
    else
        let decls = ResizeArray()
        Option.iter decls.Add first
        while matchTok state TComma do
            let! next = parseDeclarator state kind
            Option.iter decls.Add next
        matchTok state TSemi |> ignore
        return emitStmt state (fun () ->
            if kind = TVar then SBlock(List.ofSeq decls) else SSeq(List.ofSeq decls))
}

and private parseVarDecl state = parseDeclarations state TVar
and private parseLetDecl state = parseDeclarations state TLet
and private parseConstDecl state = parseDeclarations state TConst

/// Rewrite function when `arguments` is used: replace named params with rest param,
/// alias named params from the rest array. Returns (newParams, newBody).
/// True when mapping the parameters of a sloppy function to its arguments object
/// (Ast.mapParametersToArguments) could not be observed: no parameter is ever written
/// (in this function or a nested one) and `arguments` is only read, as `arguments[i]`
/// or `arguments.length`, so a parameter and its element hold the same value throughout.
/// Conservative: a bare `arguments`, a nested function's own `arguments`, a `with`, or a
/// deferred body that uses `arguments` or names a parameter counts as observable.
/// True when the parameters are written but the function's own body reads its
/// arguments only as `arguments[k]` (k a literal index) and `arguments.length`, outside
/// any nested function, and declares no block binding, catch binding or loop head
/// with a parameter's name. Then `arguments[k]` for a parameter k is that parameter
/// when k < arguments.length (the mapping), undefined otherwise (argumentsIndexRead), and
/// the parameters stay ordinary locals: nothing is mapped and the arguments need not
/// exist as an object.
and private argumentsReadByLiteralIndexOnly (parameters: string list) (body: Stmt list) =
    let ps = Set.ofList parameters
    let isParam n = Set.contains n ps
    let isIndex (k: float) = k >= 0.0 && k = floor k && k < 4294967295.0
    let pending = System.Collections.Generic.Stack<struct(bool * AstNode)>()
    let pushE nested e = pending.Push(struct(nested, ExprNode e))
    let pushS nested s = pending.Push(struct(nested, StmtNode s))
    for stmt in body do pushS false stmt
    let mutable ok = true
    while ok && pending.Count > 0 do
        let struct(nested, node) = pending.Pop()
        match node with
        | ExprNode expr ->
            match expr with
            | EAssign(EIndex(EVar "arguments", _), _) | ECompoundAssign(_, EIndex(EVar "arguments", _), _)
            | EUnary((PreInc | PreDec | PostInc | PostDec | Delete), EIndex(EVar "arguments", _))
            | ECall(EIndex(EVar "arguments", _), _) | ECall(EProperty(EVar "arguments", _), _) -> ok <- false
            | EIndex(EVar "arguments", ENumber k) when not nested && isIndex k -> ()
            | EProperty(EVar "arguments", "length") when not nested -> ()
            | EVar "arguments" -> ok <- false
            // (a pattern the parser has not lowered yet)
            | EAssign((EArray _ | EObject _), _) -> ok <- false
            | EBinary(_, a, b) | EIndex(a, b) | EAssign(a, b) | ECompoundAssign(_, a, b) -> pushE nested a; pushE nested b
            | EUnary(_, a) | EProperty(a, _) | EAwait a | EYield a | EYieldStar a | ESpread a | ETemps(_, a) -> pushE nested a
            | ECall(fn, args) | ENew(fn, args) -> pushE nested fn; List.iter (pushE nested) args
            | EObject props ->
                for key, value in props do
                    match key with PropExpr k -> pushE nested k | _ -> ()
                    pushE nested value
            | EArray xs | EComma xs | EBuiltinCall(_, xs) | ETemplateLiteral(_, xs) -> List.iter (pushE nested) xs
            | ETernary(a, b, c) -> pushE nested a; pushE nested b; pushE nested c
            | EFunction(_, _, b) | EAsyncFunction(_, _, b) | EGeneratorFunction(_, _, b) | EAsyncGeneratorFunction(_, _, b)
            | EArrowFunction(_, b) | EAsyncArrowFunction(_, b) -> List.iter (pushS true) b
            | ENumber _ | EString _ | EBool _ | ENull | EUndefined | EThis | EVar _ | ERegex _
            | EPrivateSymbol _ | EIntrinsic _ -> ()
        | StmtNode stmt ->
            match stmt with
            | SLet(n, _) | SConst(n, _) when isParam n -> ok <- false
            | SForIn((ForLet n | ForConst n), _, _) | SForOf((ForLet n | ForConst n), _, _) when isParam n -> ok <- false
            | STry(_, n, _, _) when isParam n -> ok <- false
            | SDeferredBody span ->
                if span.UsesArguments || span.HasDirectEval || List.exists isParam span.LexicalNames then ok <- false
            | SWith _ -> ok <- false
            | SVar(_, v) | SLet(_, v) | SReturn v -> Option.iter (pushE nested) v
            | SConst(_, v) | SSyntheticDecl(_, v) | SExpr v | SThrow v | SExportDefault v -> pushE nested v
            | SBlock b | SSeq b | SIteratorGuard(b, _) -> List.iter (pushS nested) b
            | SIf(c, t, f) -> pushE nested c; pushS nested t; Option.iter (pushS nested) f
            | SWhile(c, b) -> pushE nested c; pushS nested b
            | SDoWhile(b, c) -> pushS nested b; pushE nested c
            | SFor(i, c, st, b) -> Option.iter (pushS nested) i; Option.iter (pushE nested) c; Option.iter (pushE nested) st; pushS nested b
            | SForIn(_, x, b) | SForOf(_, x, b) -> pushE nested x; pushS nested b
            | SFunction(_, _, b) | SAsyncFunction(_, _, b) | SGeneratorFunction(_, _, b)
            | SAsyncGeneratorFunction(_, _, b) -> List.iter (pushS true) b
            | SLabel(_, b) | SExport(ExportDecl b) -> pushS nested b
            | STry(b, _, h, f) -> List.iter (pushS nested) b; List.iter (pushS nested) h; Option.iter (List.iter (pushS nested)) f
            | SSwitch(x, cases) ->
                pushE nested x
                for c in cases do
                    Option.iter (pushE nested) c.Test
                    List.iter (pushS nested) c.Body
            | SUseStrict | SBreak _ | SContinue _ | SEmpty | SImport _ | SExport _ -> ()
    ok

/// `arguments[k]` of parameter k (argumentsReadByLiteralIndexOnly):
/// `k < arguments.length ? parameter : undefined`.
and private argumentsIndexRead (parameters: string list) (body: Stmt list) =
    let ps = Array.ofList parameters
    rewriteStmts (fun _ node ->
        match node with
        | ExprNode(EIndex(EVar "arguments", ENumber k)) when k >= 0.0 && k = floor k && k < float ps.Length ->
            ExprNode(ETernary(EBinary(Lt, ENumber k, EProperty(EVar "arguments", "length")), EVar ps.[int k], EUndefined))
        | node -> node) false body

and private argumentsMappingUnobservable (parameters: string list) (body: Stmt list) =
    let ps = Set.ofList parameters
    let isParam n = Set.contains n ps
    let pending = System.Collections.Generic.Stack<AstNode>()
    let pushE e = pending.Push(ExprNode e)
    let pushS s = pending.Push(StmtNode s)
    for stmt in body do pushS stmt
    let mutable observable = false
    while not observable && pending.Count > 0 do
        match pending.Pop() with
        | ExprNode expr ->
            match expr with
            | EIndex(EVar "arguments", i) -> pushE i
            | EProperty(EVar "arguments", "length") -> ()
            | EVar "arguments" -> observable <- true
            | EAssign(EVar n, _) | ECompoundAssign(_, EVar n, _) when isParam n -> observable <- true
            // (a pattern the parser has not lowered yet)
            | EAssign((EArray _ | EObject _), _) -> observable <- true
            | EUnary((PreInc | PreDec | PostInc | PostDec | Delete), EVar n) when isParam n -> observable <- true
            | EAssign(EIndex(EVar "arguments", _), _) | ECompoundAssign(_, EIndex(EVar "arguments", _), _)
            | EUnary((PreInc | PreDec | PostInc | PostDec | Delete), EIndex(EVar "arguments", _))
            | ECall(EIndex(EVar "arguments", _), _) | ECall(EProperty(EVar "arguments", _), _) ->
                observable <- true
            | EBinary(_, a, b) | EIndex(a, b) | EAssign(a, b) | ECompoundAssign(_, a, b) -> pushE a; pushE b
            | EUnary(_, a) | EProperty(a, _) | EAwait a | EYield a | EYieldStar a | ESpread a | ETemps(_, a) -> pushE a
            | ECall(fn, args) | ENew(fn, args) -> pushE fn; List.iter pushE args
            | EObject props ->
                for key, value in props do
                    match key with PropExpr k -> pushE k | _ -> ()
                    pushE value
            | EArray xs | EComma xs | EBuiltinCall(_, xs) | ETemplateLiteral(_, xs) -> List.iter pushE xs
            | ETernary(a, b, c) -> pushE a; pushE b; pushE c
            | EFunction(_, _, b) | EAsyncFunction(_, _, b) | EGeneratorFunction(_, _, b) | EAsyncGeneratorFunction(_, _, b)
            | EArrowFunction(_, b) | EAsyncArrowFunction(_, b) -> List.iter pushS b
            | ENumber _ | EString _ | EBool _ | ENull | EUndefined | EThis | EVar _ | ERegex _
            | EPrivateSymbol _ | EIntrinsic _ -> ()
        | StmtNode stmt ->
            match stmt with
            | SVar(n, Some _) when isParam n -> observable <- true
            | SForIn((ForVar n | ForExisting n), _, _) | SForOf((ForVar n | ForExisting n), _, _) when isParam n ->
                observable <- true
            | SDeferredBody span ->
                if span.UsesArguments || span.HasDirectEval || List.exists isParam span.References then
                    observable <- true
            | SWith _ -> observable <- true
            | SVar(_, v) | SLet(_, v) | SReturn v -> Option.iter pushE v
            | SConst(_, v) | SSyntheticDecl(_, v) | SExpr v | SThrow v | SExportDefault v -> pushE v
            | SBlock b | SSeq b | SIteratorGuard(b, _) -> List.iter pushS b
            | SIf(c, t, f) -> pushE c; pushS t; Option.iter pushS f
            | SWhile(c, b) -> pushE c; pushS b
            | SDoWhile(b, c) -> pushS b; pushE c
            | SFor(i, c, st, b) -> Option.iter pushS i; Option.iter pushE c; Option.iter pushE st; pushS b
            | SForIn(_, x, b) | SForOf(_, x, b) -> pushE x; pushS b
            | SFunction(_, _, b) | SAsyncFunction(_, _, b) | SGeneratorFunction(_, _, b)
            | SAsyncGeneratorFunction(_, _, b) -> List.iter pushS b
            | SLabel(_, b) | SExport(ExportDecl b) -> pushS b
            | STry(b, _, h, f) -> List.iter pushS b; List.iter pushS h; Option.iter (List.iter pushS) f
            | SSwitch(x, cases) ->
                pushE x
                for c in cases do
                    Option.iter pushE c.Test
                    List.iter pushS c.Body
            | SUseStrict | SBreak _ | SContinue _ | SEmpty | SImport _ | SExport _ -> ()
    not observable

and private injectArguments state start (parameters: string list) (body: Stmt list) : string list * Stmt list =
    let rec shadows = function
        | SLet("arguments",_) | SConst("arguments",_)
        | SFunction("arguments",_,_) | SAsyncFunction("arguments",_,_)
        | SAsyncGeneratorFunction("arguments",_,_)
        | SGeneratorFunction("arguments",_,_) -> true
        | SSeq stmts -> List.exists shadows stmts
        | _ -> false
    let usesArguments =
        not (List.exists (fun p -> p = "arguments" || p = "...arguments") parameters)
        && mayUseArguments state start
        && astContains ArgumentsQuery (QueryStmts body)
        // A direct body declaration owns the binding; replacing the formals
        // with ...arguments here could make their initializers read the
        // shadowing declaration instead of the caller's argument area.
        && not (List.exists shadows body)
    if usesArguments then
        // A sloppy function with a simple parameter list (no default, rest or pattern: the
        // statements before the body are only the parser's function info) has a mapped
        // arguments object: its parameters ARE the elements of the arguments array, so
        // `a = 2` changes arguments[0] and the other way round. Not with a direct eval in
        // the body (eval code names the parameters as bindings).
        let isFunctionInfo = function SExpr(EString text) -> text.StartsWith "\u0001" | _ -> false
        let strictBody = body |> List.exists (function SUseStrict -> true | SDeferredBody span -> span.IsStrict | _ -> false)
        let strictFunction = state.Strict || strictBody
        // The rest array becomes the function's Arguments object, in place, before
        // anything reads it: callee is the function itself (Ast.CalleeBindingName, which
        // JsAstToJsIR binds to it), or for a strict function the %ThrowTypeError% pair.
        let makeArguments =
            SExpr(intrinsicCall MakeArguments
                [ EVar "arguments"
                  (if strictFunction then EUndefined else EVar CalleeBindingName)
                  EBool strictFunction ])
        let mapped =
            not state.Strict && not strictBody && not (List.isEmpty parameters)
            && parameters |> List.forall (fun p -> not (p.StartsWith "...") && not (Ast.isSyntheticName p))
            && List.distinct parameters = parameters
            && not (body |> List.exists (function SExpr(EString text) -> text.StartsWith "\u0001fn-params-end" | _ -> false))
            && not (astContains DirectEvalQuery (QueryStmts body))
            && not (argumentsMappingUnobservable parameters body)
        let indexReadsOnly = mapped && argumentsReadByLiteralIndexOnly parameters body
        let mapped = mapped && not indexReadsOnly
        let body = if indexReadsOnly then argumentsIndexRead parameters body else body
        if mapped then
            let info, rest = body |> List.partition isFunctionInfo
            let rewritten = Ast.mapParametersToArguments deferredBodyMaterializer.Value MappedArgumentsName parameters rest
            // The array is the rest parameter `arguments` (what the tiers bind it to) and
            // a compiler name a nested function can reach.
            (["...arguments"], info @ [SSyntheticDecl(MappedArgumentsName, EVar "arguments"); makeArguments] @ rewritten)
        else
        let aliases =
            parameters |> List.mapi (fun i p ->
                let index = ENumber(float i)
                if p.StartsWith("...") then
                    SVar(p.Substring 3, Some(intrinsicCall ArrayRest [EVar "arguments"; index]))
                else SVar(p, Some(EIndex(EVar "arguments", index))))
        (["...arguments"], afterDirectives (makeArguments :: aliases) body)
    else (parameters, body)

and private parseDeclaredFunction state asyncFn = parseProduction {
    let start = state.Pos
    if asyncFn then expect state TAsync
    expect state TFunction
    let generator = matchTok state TStar
    let name = match tryConsumeIdent state with Some n -> n | None -> failAt state "Expected function name"
    let region = state.Declarations
    if isNull region.Parent && not region.ModuleCode then registerVar state name
    else
        let role =
            if not state.Strict && not asyncFn && not generator then SloppyBlockFunction else LexicalBinding
        registerLexical state name role
    if summarizing state then
        if state.Scope.Parent.IsFunction then
            bindVar state name
            if name = "arguments" then state.Scope.DeclaresArgumentsFunction <- true
        else bindName state name
    return! parseFunctionHeaderScope state (Some name) false (fun () -> parseTask {
        let! parameters, defaults = parseParametersWithDefaults state
        let! body = parseFunctionBody state false
        return emitStmt state (fun () ->
            let ps, stmts = injectArguments state start parameters (defaults @ withFunctionSpan state start body)
            if generator && asyncFn then SAsyncGeneratorFunction(name,ps,stmts)
            elif generator then SGeneratorFunction(name,ps,stmts)
            elif asyncFn then SAsyncFunction(name,ps,stmts)
            else SFunction(name,ps,stmts))
    })
}
and private parseFunctionDecl state = parseDeclaredFunction state false
and private parseAsyncFunctionDecl state = parseDeclaredFunction state true

and private parseIf state = parseProduction {
    expect state TIf
    expect state TLParen
    let! cond = parseExpr state
    expect state TRParen
    let! thenBranch = parseStmt state
    let! elseBranch =
        if matchTok state TElse then parseTask {
            let! branch = parseStmt state
            return branch
        } else parseTask { return None }
    return emitStmt state (fun () -> SIf(tree cond,thenBranch.Value,elseBranch))
}

and private parseWhile state = parseTask {
    expect state TWhile
    expect state TLParen
    let! cond = parseExpr state
    expect state TRParen
    let! body = parseStmt state
    return emitStmt state (fun () -> SWhile(tree cond,body.Value))
}

and private parseDoWhile state = parseTask {
    expect state TDo
    let! body = parseStmt state
    expect state TWhile
    expect state TLParen
    let! cond = parseExpr state
    expect state TRParen
    matchTok state TSemi |> ignore
    return emitStmt state (fun () -> SDoWhile(body.Value,tree cond))
}

and private parseSwitch state = parseProduction {
    expect state TSwitch
    expect state TLParen
    let! expr = parseExpr state
    expect state TRParen
    expect state TLBrace
    let! cases = parseSwitchCases state
    expect state TRBrace
    return emitStmt state (fun () -> SSwitch(tree expr,cases))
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
            if not (summarizing state) then cases.Add({ Test = Some(tree test); Body = body })
        | TDefault ->
            advance state |> ignore
            expect state TColon
            let! body = parseCaseBody state
            if not (summarizing state) then cases.Add({ Test = None; Body = body })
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
            | Completed stmt -> Option.iter stmts.Add stmt
            | _ as task ->
                pending <- ValueSome(parseTask.Bind(task, fun stmt ->
                    Option.iter stmts.Add stmt
                    parseCaseBodyContinue state stmts))
    match pending with
    | ValueSome task -> task
    | ValueNone -> Completed(List.ofSeq stmts)
and private parseForTail state init = parseTask {
    let mutable cond = None
    let mutable step = None
    if not (check state TSemi) then
        let! expr = parseExpr state
        cond <- tryTree expr
    expect state TSemi
    if not (check state TRParen) then
        let! expr = parseExpr state
        step <- tryTree expr
    expect state TRParen
    let! body = parseStmt state
    return emitStmt state (fun () -> SFor(init,cond,step,body.Value))
}

/// Lower through the ordinary await and try/finally machinery, so an abrupt
/// completion can suspend while awaiting the iterator's return method.
and private forAwaitStatement site labels names source bind body =
    let record = syntheticName "forAwaitRecord" site
    let active = syntheticName "forAwaitActive" site
    let result = syntheticName "forAwaitResult" site
    let value = syntheticName "forAwaitValue" site
    let pending = syntheticName "forAwaitPending" site
    let caught = syntheticName "forAwaitCaught" site
    let ignored = syntheticName "forAwaitIgnored" site
    let set name expr = SExpr(EAssign(EVar name, expr))
    let checkResult expr = intrinsicCall ForAwaitResult [EAwait expr]
    let close = [
        SSyntheticDecl(pending, intrinsicCall ForAwaitReturn [EVar record])
        SIf(EVar pending, SExpr(checkResult (EIndex(EVar pending, ENumber 0.0))), None)
    ]
    let loopBody = SBlock [
        set active (EBool false)
        SSyntheticDecl(result, checkResult (intrinsicCall ForAwaitNext [EVar record]))
        SIf(EProperty(EVar result, "done"), SBreak None, None)
        SSyntheticDecl(value, EProperty(EVar result, "value"))
        set active (EBool true)
        SBlock(bind (EVar value) @ [body])
    ]
    let loop = List.foldBack (fun name body -> SLabel(name, body)) labels (SWhile(EBool true, loopBody))
    let openIterator = intrinsicCall ForAwaitOpen [source]
    let opening =
        match names with
        | [] -> [SSyntheticDecl(record, openIterator)]
        | _ ->
            // The RHS sees the lexical head bindings in their TDZ. Leave this scope
            // without initializing them; each iteration has its own fresh bindings.
            let leave = syntheticName "forAwaitSource" site
            let decls = names |> List.map (fun name -> SLet(name, None))
            [SSyntheticDecl(record, EUndefined)
             SLabel(leave, SBlock(set record openIterator :: SBreak(Some leave) :: decls))]
    let handler = [
        SIf(EVar active, SBlock [set active (EBool false); STry(close, ignored, [], None)], None)
        SThrow(EVar caught)
    ]
    SBlock(opening @ [
        SSyntheticDecl(active, EBool false)
        STry([loop], caught, handler, Some [SIf(EVar active, SBlock close, None)])
    ])

and private parseFor state labels = parseProduction {
    let forSite = (currentTokenInfo state).Offset
    expect state TFor
    let isAwait = matchTok state TAwait
    if isAwait then noteAwait state
    if isAwait && summarizing state then state.HasAwait <- true
    expect state TLParen
    let readIterationOperator () =
        if isAwait then
            expect state TOf
            true
        else advance state = TOf
    let rejectClassic () =
        if isAwait then failAt state "Expected 'of' in for-await-of"
    let iteration decl = parseTask {
        let isOf = readIterationOperator ()
        let! source = parseExpr state
        expect state TRParen
        let! body = parseStmt state
        return emitStmt state (fun () ->
            if isAwait then
                let names, bind =
                    match decl with
                    | ForLet name -> [name], (fun value -> [SLet(name, Some value)])
                    | ForConst name -> [name], (fun value -> [SConst(name, value)])
                    | ForVar name -> [], (fun value -> [SVar(name, Some value)])
                    | ForExisting name -> [], (fun value -> [SExpr(EAssign(EVar name, value))])
                forAwaitStatement forSite labels names (tree source) bind body.Value
            elif isOf then SForOf(decl,tree source,body.Value)
            else SForIn(decl,tree source,body.Value))
    }
    match peek state with
    | TVar | TLet | TConst ->
        let kind = advance state
        let bind = declarationBinder state kind
        let finishClassic first = parseTask {
            rejectClassic ()
            let mutable init = first
            if check state TComma then
                let decls = ResizeArray()
                Option.iter decls.Add first
                while matchTok state TComma do
                    let! decl = parseDeclarator state kind
                    Option.iter decls.Add decl
                init <- emitStmt state (fun () -> SSeq(List.ofSeq decls))
            expect state TSemi
            return! parseForTail state init
        }
        if check state TLBrace || check state TLBracket then
            let site = (currentTokenInfo state).Offset
            let tmp = syntheticName "forOfValueTmp" site
            if not isAwait then bind tmp
            let makeDecl n e = declaration kind n (Some e)
            let names = ResizeArray<string>()
            let! pattern = parseBindingPattern state (fun name ->
                bind name
                if isAwait && kind <> TVar && not (summarizing state) then names.Add name)
            if matchTok state TAssign then
                rejectClassic ()
                let! init = parseAssignment state
                let decl = emitStmt state (fun () -> SSeq(bindingStatements state site makeDecl pattern (tree init)))
                return! finishClassic decl
            else
                let isOf =
                    if isAwait then readIterationOperator ()
                    elif matchTok state TOf then true
                    else expect state TIn; false
                let! iterable = parseExpr state
                expect state TRParen
                let! body = parseStmt state
                return emitStmt state (fun () ->
                    let binding = bindingStatements state site makeDecl pattern
                    if isAwait then forAwaitStatement forSite labels (List.ofSeq names) (tree iterable) binding body.Value
                    else
                        let body = SBlock(binding (EVar tmp) @ [body.Value])
                        if isOf then SForOf(ForVar tmp,tree iterable,body) else SForIn(ForVar tmp,tree iterable,body))
        else
            let name = match tryConsumeIdent state with Some n -> n | None -> failAt state "Expected loop binding"
            bind name
            if check state TIn || check state TOf then
                let decl = match kind with TVar -> ForVar name | TLet -> ForLet name | _ -> ForConst name
                return! iteration decl
            else
                rejectClassic ()
                if kind = TConst && not (check state TAssign) then failAt state "const requires initializer"
                let! init = parseOptionalAssignment state
                return! finishClassic (emitStmt state (fun () -> declaration kind name init))
    | TSemi ->
        rejectClassic ()
        advance state |> ignore
        return! parseForTail state None
    | TIdent name when checkAt state 1 TIn || checkAt state 1 TOf ->
        advance state |> ignore
        noteReference state name
        noteAssign state name
        return! iteration (ForExisting name)
    | _ when forTargetHead state ->
        // `for ([a, b] of xs)`, `for ({a} in o)`, `for (o.k in p)`: each value goes to a
        // fresh loop binding and the body starts with the assignment of it to the target.
        let site = (currentTokenInfo state).Offset
        let coverBefore = state.CoverPending
        let! target = parsePostfix state
        state.CoverPending <- coverBefore
        if not (check state TOf || check state TIn) then failAt state "Invalid left-hand side in for-in/for-of"
        match target with
        | Tree(EArray _ | EObject _) | Shape MemberShape -> ()
        | Shape(PatternShape true) -> notePatternAssign state
        | Tree node when Expr.isLValue node -> ()
        | Shape(NameShape name) -> noteAssign state name
        | _ -> failAt state "Invalid left-hand side in for-in/for-of"
        let tmp = syntheticName "forHeadTmp" site
        if not isAwait then declareLexical state tmp
        let isOf = readIterationOperator ()
        let! source = parseExpr state
        expect state TRParen
        let! body = parseStmt state
        return emitStmt state (fun () ->
            let assign value =
                match tree target with
                | EArray _ | EObject _ as pattern -> assignmentStatements state site pattern value
                | node -> [SExpr(EAssign(node, value))]
            if isAwait then forAwaitStatement forSite labels [] (tree source) assign body.Value
            else
                let body = SBlock(assign (EVar tmp) @ [body.Value])
                if isOf then SForOf(ForLet tmp,tree source,body) else SForIn(ForLet tmp,tree source,body))
    | _ ->
        rejectClassic ()
        let! init = parseExpr state
        expect state TSemi
        return! parseForTail state (Option.map (expressionStatement state) (tryTree init))
}
/// Whether the head of a for statement (at its first token) is a for-in / for-of head
/// with an expression target: an `of` or `in` outside brackets before any `;`. The init
/// of a classic for loop cannot contain a bare `in`.
and private forTargetHead state =
    let mutable depth = 0
    let mutable i = state.Pos
    let mutable result = ValueNone
    // Open `?` of conditionals at depth 0: an `in` between `?` and its `:` is allowed in
    // a classic init (`a ? b in c : d`); one after the `:` is not (`a ? b : c in d`),
    // and takes the for-in path, which rejects the conditional as a target.
    let mutable openConditionals = 0
    while result.IsNone && i < state.Limit do
        match state.Tokens.[i].Token with
        | TLBracket | TLBrace | TLParen -> depth <- depth + 1
        | TRBracket | TRBrace | TRParen ->
            depth <- depth - 1
            if depth < 0 then result <- ValueSome false
        | TSemi when depth = 0 -> result <- ValueSome false
        | TQuestion when depth = 0 -> openConditionals <- openConditionals + 1
        | TColon when depth = 0 && openConditionals > 0 -> openConditionals <- openConditionals - 1
        | TIn when depth = 0 && openConditionals > 0 -> ()
        | TOf | TIn when depth = 0 -> result <- ValueSome(i > state.Pos)
        | _ -> ()
        i <- i + 1
    result = ValueSome true
and private lineBreakAfterKeyword state =
    let prev = state.Tokens.[state.Pos-1]
    let next = currentTokenInfo state
    prev.Line <> next.Line ||
        (state.OriginalInput.Length > 0 && next.Offset > prev.EndOffset &&
         state.OriginalInput.AsSpan(prev.EndOffset,next.Offset-prev.EndOffset).IndexOfAny('\r','\u2028','\u2029') >= 0)

and private tryLabelAfterKeyword state =
    if not (lineBreakAfterKeyword state) then
        match peek state with
        | TIdent n when not (n.Length > 0 && n.[0] = '\\') -> advance state |> ignore; Some n
        | _ -> None
    else None

and private parseReturn state = parseTask {
    expect state TReturn
    if check state TSemi || check state TRBrace || atEnd state || lineBreakAfterKeyword state then
        matchTok state TSemi |> ignore
        return emitStmt state (fun () -> SReturn None)
    else
        let! expr = parseExpr state
        matchTok state TSemi |> ignore
        return emitStmt state (fun () -> SReturn(Some(tree expr)))
}

and private parseThrow state = parseTask {
    expect state TThrow
    if lineBreakAfterKeyword state then failAt state "Line break after throw"
    let! value = parseExpr state
    matchTok state TSemi |> ignore
    return emitStmt state (fun () -> SThrow(tree value))
}
and private parseTryCatch state = parseTask {
    expect state TTry
    let! tryBody = parseBlock state
    let mutable exnVar = ""
    let mutable catchBody = []
    let caught = matchTok state TCatch
    if caught then
        let enclosing = state.Declarations
        state.Declarations <- DeclarationRegion(enclosing,null,false)
        let scoped = summarizing state
        if scoped then pushScope state false
        let prefix = ResizeArray<Stmt>()
        if check state TLBrace then exnVar <- syntheticName "unusedErrTmp" (currentTokenInfo state).Offset
        else
            expect state TLParen
            if check state TLBrace || check state TLBracket then
                let site = (currentTokenInfo state).Offset
                exnVar <- syntheticName "catchParamTmp" site
                let! pattern = parseBindingPattern state (declareLexical state)
                if not scoped then
                    prefix.AddRange(bindingStatements state site (fun n e -> SLet(n,Some e)) pattern (EVar exnVar))
            else
                exnVar <- match advance state with TIdent n -> n | _ -> failAt state "Expected exception variable name"
                registerLexical state exnVar SimpleCatch
                bindName state exnVar
            expect state TRParen
        let! struct(body,_) = parseBracedStatements state false
        state.Declarations <- enclosing
        catchBody <- List.ofSeq prefix @ body
        if scoped then finishLexicalScope state
    let mutable cleanup = None
    if matchTok state TFinally then
        let! body = parseBlock state
        cleanup <- Some body
    elif not caught then failAt state "Expected catch or finally"
    return emitStmt state (fun () -> STry(tryBody,exnVar,catchBody,cleanup))
}
and private parseClassExpr state = parseTask {
    expect state TClass
    let name, anonymous =
        match tryConsumeClassName state with
        | Some n -> n, false
        | None -> syntheticName "classExprTmp" state.Tokens.[state.Pos-1].Offset, true
    let scoped = summarizing state
    if scoped then pushScope state false
    bindName state name
    if anonymous then bindName state ClassExpressionName
    // A class without a name takes its `name` from the wrapper's parameter: "" unless
    // the expression is bound to a name (JsAstToJsIR, NamedEvaluation). Its binding is
    // the synthetic one and never JS-visible.
    let visibleName = if anonymous then EVar ClassExpressionName else EString name
    let! stmts = parseClassBody state name visibleName
    if scoped then finishLexicalScope state
    return buildExpr state (fun () ->
        if anonymous then
            ECall(EArrowFunction([ClassExpressionName],stmts @ [SReturn(Some(EVar name))]),[EString ""])
        else
            ECall(EArrowFunction([],stmts @ [SReturn(Some(EVar name))]),[]))
}
and private parseClassDecl state = parseTask {
    expect state TClass
    let name = match tryConsumeClassName state with Some n -> n | None -> failAt state "Expected class name"
    registerLexical state name LexicalBinding
    bindName state name
    let! stmts = parseClassBody state name (EString name)
    return emitStmt state (fun () -> SSeq stmts)
}
/// `visibleName`: the value of the class's own `name` property, defined before the
/// static members (a static `name` member replaces it).
and private parseClassBody state className (visibleName: Expr) = parseTask {
    let eager = not (summarizing state)
    let enclosingStrict = state.Strict
    state.Strict <- true
    let methodBody memberStart = parseFunctionHeaderScope state None false (fun () -> parseTask {
        // A method's super references belong to this class, not an enclosing
        // function or class. Its own saved body still reports them for rewrite.
        bindName state "super"
        let! ps, defaults = parseParametersWithDefaults state
        let! stmts = parseFunctionBody state false
        return if eager then injectArguments state memberStart ps (defaults @ withFunctionSpan state memberStart stmts) else [],[]
    })
    // A static block's body (`static { ... }`): a method body without parameters.
    let staticBlockBody memberStart = parseFunctionHeaderScope state None false (fun () -> parseTask {
        bindName state "super"
        let! stmts = parseFunctionBody state false
        return if eager then injectArguments state memberStart [] (withFunctionSpan state memberStart stmts) else [],[]
    })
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
        parentClass <- tryTree parent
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
        let children = state.SavedChildren
        let mutable childIdx = 0
        let mutable prev: TokenInfo option = None
        while i < state.Limit && depth >= 0 do
            while childIdx < children.Length && children.[childIdx].StartToken < i do
                childIdx <- childIdx + 1
            if childIdx < children.Length && children.[childIdx].StartToken = i then
                let child = children.[childIdx]
                if child.EndToken > child.StartToken then
                    prev <- Some state.Tokens.[child.EndToken - 1]
                i <- child.EndToken
                childIdx <- childIdx + 1
            else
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

    // Field initializers in declaration order, public and private: (target -> statement),
    // the target being `this` (instance) or the class (static).
    let mutable staticFields: (Expr -> Stmt) list = []
    // A static field's value with `this` or `super` in it is evaluated as a static block is,
    // in a function called with the class as `this` (`super` its parent's members).
    let staticFieldValue (value: Expr) (target: Expr) =
        if astContains SuperThisQuery (QueryExpr value) then
            let body = [ SUseStrict; FunctionInfo.methodStmt; SReturn(Some value) ]
            let body =
                if parentClass.IsSome then rewriteClassSuper (syntheticName "classHome" state.Tokens.[classStart].Offset) true 0 body
                else body
            callWithThis (EFunction(None, [], body)) target []
        else value
    let mutable instanceFields: (Expr -> Stmt) list = []
    let mutable computedMethods: (Expr * string list * Stmt list) list = []
    // Computed accessors (`get [expr]() {}`): (key, getter, static, parameters, body).
    let mutable computedAccessors: (Expr * bool * bool * string list * Stmt list) list = []
    // Computed field keys (`[expr] = value;`): (synthetic binding, key), evaluated once
    // when the class is defined.
    let mutable computedFieldKeys: (string * Expr) list = []
    // Generator methods (`*name() {}`, `static *name() {}`, `*[expr]() {}`): which of
    // the entries above are generators.
    let mutable generatorMethods: Set<string> = Set.empty
    let mutable generatorStaticMethods: Set<string> = Set.empty
    let mutable generatorComputedMethods: Set<int> = Set.empty
    let mutable asyncComputedMethods: Set<int> = Set.empty
    // Which computed members are `static [expr]() {}`.
    let mutable staticComputedMethods: Set<int> = Set.empty
    // `constructor() {}` was written (an empty body is still an explicit constructor).
    let mutable hasExplicitConstructor = false
    // Private methods and accessors: (privateSymbolId, kind 0 method / 1 getter / 2 setter,
    // function). Installed before any field initializer runs (a field may use one that is
    // declared after it: #i = this.#c.bind(this) ahead of #c() in MDN's script).
    let mutable privateInstanceMethods: (int * int * Expr) list = []
    let mutable privateStaticMethods: (int * int * Expr) list = []

    while not (check state TRBrace) && not (atEnd state) do
        // Skip semicolons (empty statements in class body)
        if matchTok state TSemi then () else
        let startsModifiedMember () =
            state.Pos + 1 < state.Limit &&
            (match state.Tokens.[state.Pos + 1].Token with
             | TPrivateIdent _ | TLBracket | TStar -> true
             | tok -> isLiteralPropertyName tok)
        // `static { ... }`: a static initialization block, run with `this` the class.
        if check state TStatic && isUnescapedWord 6 (currentTokenInfo state) &&
           state.Pos + 1 < state.Limit &&
           (match state.Tokens.[state.Pos + 1].Token with TLBrace -> true | _ -> false) then
            advance state |> ignore
            let blockStart = state.Pos
            let! parameters, body = staticBlockBody blockStart
            if eager then
                if astContains ArgumentsNameQuery (QueryStmts body) then
                    failAt state "'arguments' is not allowed in a class static block"
                let body = SUseStrict :: FunctionInfo.methodStmt :: body
                let body =
                    if parentClass.IsSome then rewriteClassSuper (syntheticName "classHome" state.Tokens.[classStart].Offset) true 0 body
                    else body
                let init (target: Expr) = SExpr(callWithThis (EFunction(None, parameters, body)) target [])
                staticFields <- staticFields @ [init]
        else
        let isStatic =
            check state TStatic && isUnescapedWord 6 (currentTokenInfo state) &&
            startsModifiedMember () && matchTok state TStatic
        // A member's own text does not include `static`.
        let memberStart = state.Pos
        let isAsync =
            check state TAsync && isUnescapedWord 5 (currentTokenInfo state) && startsModifiedMember () &&
            state.Tokens.[state.Pos].Line = state.Tokens.[state.Pos + 1].Line && matchTok state TAsync
        let isGenerator = matchTok state TStar
        // Handle computed method names: [expr]() { ... }
        if peek state = TLBracket then
            let keyOffset = (currentTokenInfo state).Offset
            advance state |> ignore  // consume [
            let! keyExpr = parseAssignment state
            expect state TRBracket
            if not isAsync && not isGenerator &&
               (check state TAssign || check state TSemi || check state TRBrace ||
                (not (check state TLParen) && state.Tokens.[state.Pos - 1].Line < (currentTokenInfo state).Line)) then
                // A field with a computed name: the key is evaluated once, when the class is
                // defined; each initialization defines the property (CreateDataPropertyOrThrow).
                let mutable value = None
                if matchTok state TAssign then
                    let! expr = parseExpr state
                    value <- tryTree expr
                    // A field initializer cannot contain `arguments` (early error).
                    if eager && astContains ArgumentsNameQuery (QueryExpr (tree expr)) then
                        failAt state "'arguments' is not allowed in class field initializer"
                ignore (matchTok state TSemi)
                if eager then
                    let keyName = syntheticName "classFieldKey" keyOffset
                    computedFieldKeys <- computedFieldKeys @ [(keyName, tree keyExpr)]
                    let value = defaultArg value EUndefined
                    let init (target: Expr) = SExpr(intrinsicCall DefineData [target; EVar keyName; value; EBool false])
                    if isStatic then staticFields <- staticFields @ [init]
                    else instanceFields <- instanceFields @ [init]
            else
            let! parameters, body = methodBody memberStart
            if eager then
                if isGenerator then generatorComputedMethods <- Set.add computedMethods.Length generatorComputedMethods
                if isAsync then asyncComputedMethods <- Set.add computedMethods.Length asyncComputedMethods
                if isStatic then staticComputedMethods <- Set.add computedMethods.Length staticComputedMethods
                computedMethods <- computedMethods @ [(tree keyExpr, parameters, body)]
        elif not isAsync && not isGenerator && isAccessorPrefix (currentTokenInfo state) &&
             state.Pos + 1 < state.Limit && state.Tokens.[state.Pos + 1].Token = TLBracket then
            // `get [expr]() {}` / `set [expr](v) {}`
            let isGetter = isUnescapedWord 3 (currentTokenInfo state) && (peek state = TIdent "get")
            advance state |> ignore  // get / set
            advance state |> ignore  // [
            let! keyExpr = parseAssignment state
            expect state TRBracket
            let! parameters, body = methodBody memberStart
            if eager then
                computedAccessors <- computedAccessors @ [(tree keyExpr, isGetter, isStatic, parameters, body)]
        else
        // Check for private field/method
        let nameInfo = currentTokenInfo state
        let isPrivate = match peek state with TPrivateIdent _ -> true | _ -> false
        let memberPrivateId: int option = if isPrivate then match advance state with TPrivateIdent pn -> Some (getOrCreatePrivateSymbol pn) | _ -> None else None
        let methodName =
            if isPrivate then "privateDummy"  // dummy, not used
            else consumeLiteralPropertyName state
        // Check for getter/setter: get propName() { ... } / set propName(x) { ... } / get #x() { ... }
        let (actualName, isGetter, isSetter, privateSymId) =
            if not isAsync && not isGenerator && not isPrivate && isAccessorPrefix nameInfo && isLiteralPropertyName (peek state) then
                let propName = consumeLiteralPropertyName state
                (propName, methodName = "get", methodName = "set", None)
            elif not isAsync && not isGenerator && not isPrivate && isAccessorPrefix nameInfo
                 && (match peek state with TPrivateIdent _ -> true | _ -> false) then
                let id = match advance state with TPrivateIdent pn -> Some (getOrCreatePrivateSymbol pn) | _ -> None
                ("privateDummy", methodName = "get", methodName = "set", id)
            else
                (methodName, false, false, memberPrivateId)
        // Check for class field (= expr or ; or } after name, not method with parentheses)
        if not (isGetter || isSetter || isAsync || isGenerator) &&
           (check state TAssign || check state TSemi || check state TRBrace ||
            (not (check state TLParen) && state.Tokens.[state.Pos - 1].Line < (currentTokenInfo state).Line)) then
            // Class field declaration
            let mutable value = None
            if matchTok state TAssign then
                let! expr = parseExpr state
                ignore (matchTok state TSemi) // optional semicolon
                value <- tryTree expr
                // A field initializer cannot contain `arguments` (early error).
                if eager && astContains ArgumentsNameQuery (QueryExpr (tree expr)) then
                    failAt state "'arguments' is not allowed in class field initializer"
            else
                ignore (matchTok state TSemi) // optional semicolon
            if eager then
                let value = defaultArg value EUndefined
                let init =
                    match privateSymId with
                    | Some id -> fun (target: Expr) -> SExpr(intrinsicCall PrivateDefine [target; EVar(privateNameBinding id); value; EBool false])
                    | None -> fun (target: Expr) -> SExpr(EAssign(EProperty(target, actualName), value))
                // A static field is defined on the constructor (CreateDataPropertyOrThrow), not
                // assigned: it replaces the class's own non-writable `name` / `length`.
                let init =
                    match privateSymId with
                    | None when isStatic -> fun (target: Expr) -> SExpr(intrinsicCall DefineData [target; EString actualName; staticFieldValue value target; EBool false])
                    | Some id when isStatic -> fun (target: Expr) -> SExpr(intrinsicCall PrivateDefine [target; EVar(privateNameBinding id); staticFieldValue value target; EBool false])
                    | _ -> init
                if isStatic then staticFields <- staticFields @ [init]
                else instanceFields <- instanceFields @ [init]
        else
            let! parameters', body' = methodBody memberStart
            if eager then
                // Class code is strict: a method called without a receiver sees `this`
                // undefined, not the global object.
                let body' = if actualName = "constructor" then body' else SUseStrict :: FunctionInfo.methodStmt :: body'
                if privateSymId.IsSome then
                    // Private method or accessor: kept in the object's (or for a static one,
                    // the class's) hidden storage, see Intrinsic.PrivateDefine.
                    let id = privateSymId.Value
                    let funcExpr =
                        if isGenerator && isAsync then EAsyncGeneratorFunction(None, parameters', body')
                        elif isGenerator then EGeneratorFunction(None, parameters', body')
                        elif isAsync then EAsyncFunction(None, parameters', body')
                        else EFunction(None, parameters', body')
                    let kind = if isGetter then 1 elif isSetter then 2 else 0
                    if isStatic then privateStaticMethods <- privateStaticMethods @ [(id, kind, funcExpr)]
                    else privateInstanceMethods <- privateInstanceMethods @ [(id, kind, funcExpr)]
                elif actualName = "constructor" then
                    if isGenerator || isAsync then failAt state "A class constructor cannot be async or a generator"
                    constructorParams <- parameters'
                    constructorBody <- body'
                    hasExplicitConstructor <- true
                elif isStatic then
                    if isGenerator then generatorStaticMethods <- Set.add actualName generatorStaticMethods
                    staticMethods <- staticMethods @ [(actualName, isGetter, isSetter, isAsync, parameters', body')]
                else
                    if isGenerator then generatorMethods <- Set.add actualName generatorMethods
                    methods <- methods @ [(actualName, isGetter, isSetter, isAsync, parameters', body')]

    expect state TRBrace
    let privateNames = ParserThreadState.PrivateSymbolMap
    ParserThreadState.PrivateSymbolMap <- List.head ParserThreadState.PrivateSymbolStack
    ParserThreadState.PrivateSymbolStack <- List.tail ParserThreadState.PrivateSymbolStack
    state.Strict <- enclosingStrict
    if not eager then return []
    else
        // The public function's [[Call]] fails before parameters or fields run.
        // Only construction dispatch can enter the private constructor body.
        let callBody =
            SUseStrict :: SExpr(intrinsicCall ClassCallError []) ::
                (FunctionInfo.classLengthInfo constructorBody |> withFunctionSpan state classStart)

        // `super`. The parent is never named: the heritage expression is evaluated once, by
        // `classInherit`, and from then on the parent is whatever the class's (or its
        // prototype object's) [[Prototype]] is - which is also what the spec says
        // (GetSuperConstructor, HomeObject.[[GetPrototypeOf]]()).
        //   super(args)        the parent constructor called with this `this`
        //   super.m(args)      the parent's `m` called with this `this`
        //   super.x            a read from the parent
        // The calls are calls with an explicit `this` (Intrinsic.CallWithThis), not
        // `.call` / `.apply` lookups on a function the page handed us.
        // Generated references to the class are not uses of its source identifier:
        // a constructor parameter or method local can legally shadow that name.
        let homeName = syntheticName "classHome" state.Tokens.[classStart].Offset
        let classHome = EVar homeName
        let superConstructor = prototypeOfExpr classHome
        let superCalledFlag = "%superCalled"
        let rewriteSuperInBodyWith inStatic body =
            if parentClass.IsSome then rewriteClassSuper homeName inStatic 0 body else body
        let rewriteSuperInBody body = rewriteSuperInBodyWith false body

        // Prepend instance field initializers to constructor body: this.field = value
        let instanceFieldInits = instanceFields |> List.map (fun init -> init EThis)
        // Private methods and accessors: one definition per name (a getter and a setter
        // of the same name are one accessor).
        let privateMethodDefs (target: Expr) (members: (int * int * Expr) list) =
            let ids = members |> List.map (fun (id, _, _) -> id) |> List.distinct
            [ for id in ids do
                let ofKind k = members |> List.tryPick (fun (i, kind, f) -> if i = id && kind = k then Some f else None)
                match ofKind 0 with
                | Some fn -> SExpr(intrinsicCall PrivateDefine [target; EVar(privateNameBinding id); fn; EBool true])
                | None ->
                    let getter = defaultArg (ofKind 1) EUndefined
                    let setter = defaultArg (ofKind 2) EUndefined
                    SExpr(intrinsicCall PrivateDefineAccessor [target; EVar(privateNameBinding id); getter; setter]) ]
        let privateMethodInits = privateMethodDefs EThis privateInstanceMethods
        let fieldInits = privateMethodInits @ instanceFieldInits
        // Instance field initializers run with `this` as the new instance, `new.target` as
        // undefined, and the enclosing class body's lexical scope (ECMA-262 §15.7.14).
        let fieldInitName = syntheticName "classFieldInit" state.Tokens.[classStart].Offset
        let fieldInitDecl =
            if List.isEmpty fieldInits then []
            else
                let initBody = SUseStrict :: rewriteSuperInBody fieldInits
                [ SSyntheticDecl(fieldInitName, EFunction(None, [], initBody)) ]
        let derivedFieldInitExpr =
            if List.isEmpty fieldInits then EUndefined else EVar fieldInitName

        let fullBody =
            match parentClass with
            | Some _ when not hasExplicitConstructor ->
                // The implicit constructor of a derived class, `constructor(...args) {
                // super(...args) }`: every argument is forwarded, as the array the rest
                // parameter already is (no iterator is consulted, as in the spec).
                let restName = ImplicitConstructorArguments
                constructorParams <- ["..." + restName]
                let target = intrinsicCall SuperConstructor [superConstructor]
                derivedConstructorPrologue derivedFieldInitExpr
                @ [ SExpr(derivedSuperCall superConstructor
                            (EBuiltinCall("fn_apply", [target; EVar DerivedThis; EVar restName])))
                    SReturn(Some(EVar DerivedThis)) ]
            | Some _ ->
                // A derived constructor must have called `super(...)` by the time it
                // finishes. (Reading `this` before the call is not detected.) Its `this`
                // is what the parent constructor returned (`%this`), which is also what
                // it returns, unless it returns another object itself.
                derivedConstructorPrologue derivedFieldInitExpr
                @ derivedConstructorBody homeName constructorBody
                @ [ SIf(
                        EUnary(Not, EVar superCalledFlag),
                        SExpr(intrinsicCall DerivedConstructorCheck [EVar superCalledFlag]),
                        None)
                    SReturn(Some(EVar DerivedThis)) ]
            | None ->
                if List.isEmpty fieldInits then constructorBody
                else SExpr(callWithThis (EVar fieldInitName) EThis []) :: constructorBody

        // Constructor bodies, including field initializers and generated guards,
        // are class code and therefore strict even without a source directive.
        let fullBody = SUseStrict :: fullBody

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
                        if isAsyncMethod && generators.Contains name then EAsyncGeneratorFunction(None, parameters, body')
                        elif generators.Contains name then EGeneratorFunction(None, parameters, body')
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
                    if generatorComputedMethods.Contains index && asyncComputedMethods.Contains index then EAsyncGeneratorFunction(None, parameters, body')
                    elif generatorComputedMethods.Contains index then EGeneratorFunction(None, parameters, body')
                    elif asyncComputedMethods.Contains index then EAsyncFunction(None, parameters, body')
                    else EFunction(None, parameters, body')
                // Bit 3 (MemberKind.nameFromKey): the method takes its `name` from the
                // computed key at runtime (SetFunctionName).
                match memberGroup inStatic false keyExpr funcExpr EUndefined with
                | ENumber kind :: rest -> ENumber(float (int kind ||| 8)) :: rest
                | group -> group)
            |> List.concat
        // Accessor groups with bit 3: the function is named "get " / "set " + the key.
        let computedAccessorGroups =
            computedAccessors
            |> List.collect (fun (keyExpr, isGetter, inStatic, parameters, body) ->
                let body' = rewriteSuperInBodyWith inStatic (SUseStrict :: FunctionInfo.methodStmt :: body)
                let fn = EFunction(None, parameters, body')
                let getter, setter = if isGetter then fn, EUndefined else EUndefined, fn
                match memberGroup inStatic true keyExpr getter setter with
                | ENumber kind :: rest -> ENumber(float (int kind ||| 8)) :: rest
                | group -> group)

        // Static members live on the constructor. `this` inside one is the constructor it
        // was called on, and a subclass finds them through its [[Prototype]] (set by
        // `classInherit`).
        // Class definition first, so a static `name` member can replace the class's
        // name. Name the implementation for stacks without introducing a self binding:
        // the class identifier in its body must still refer to the public function.
        let implementation =
            intrinsicCall NamedEvaluation [EString className; EFunction(None, constructorParams, fullBody)]
        let memberGroups =
            [ ENumber 4.0; EString "name"; visibleName; implementation ]
            @ methodGroups false methods generatorMethods
            @ accessorGroups false methods
            @ computedGroups
            @ computedAccessorGroups
            @ methodGroups true staticMethods generatorStaticMethods
            @ accessorGroups true staticMethods
        let memberStmts = [ SExpr(intrinsicCall ClassDefineMembers [classHome; EArray memberGroups]) ]

        // The heritage: evaluated here, once. `classInherit` links the prototype objects
        // (so `new B() instanceof A`) and the constructors (static members are inherited,
        // and `super` finds the parent).
        let inheritStmts =
            match parentClass with
            | Some parent -> [ SExpr(intrinsicCall ClassInherit [classHome; parent]) ]
            | None -> []

        // Static field initializers: ClassName.field = value
        let staticFieldStmts =
            privateMethodDefs classHome privateStaticMethods
            @ (staticFields |> List.map (fun init -> init classHome))

        // Each evaluation of the class body allocates a fresh runtime id for every private
        // name it declares (Intrinsic.PrivateNameAlloc); `#x` reads its binding.
        let privateSymbolDecls =
            privateNames |> Map.toList |> List.map (fun (_name, id) ->
                SSyntheticDecl(privateNameBinding id, intrinsicCall PrivateNameAlloc []))

        let allStmts =
            privateSymbolDecls
            @ [SLet(className, Some(EFunction(None, [], callBody))); SSyntheticDecl(homeName, EVar className)]
            @ inheritStmts
            @ (computedFieldKeys |> List.map (fun (name, key) -> SSyntheticDecl(name, key)))
            @ fieldInitDecl
            @ memberStmts
            @ staticFieldStmts

        return allStmts
}
/// The reference a rewritten super member read stands for: `home.p` / `home[k]`.
and private homeReference target =
    match target with
    | EBuiltinCall(_, [home; EString p; _]) -> EProperty(home,p)
    | EBuiltinCall(_, [home; key; _]) -> EIndex(home,key)
    | other -> other
and private rewriteClassSuper homeName inStatic (derived: int) body =
    let derivedCtor = derived > 0
    let classHome = EVar homeName
    let ctor = prototypeOfExpr classHome
    let home = if inStatic then ctor else prototypeOfExpr (EProperty(classHome,"prototype"))
    // In a derived constructor `this` is the variable `%this`: `super(...)` binds it to
    // what the parent constructor returned (see derivedSuperCall). Arrow functions see
    // the same variable; other functions have their own `this` and are not visited.
    let thisExpr = if derivedCtor then EVar DerivedThis else EThis
    let rewrite original rebuilt =
        match original, rebuilt with
        | StmtNode(SDeferredBody span), _ when List.contains "super" span.References || (derivedCtor && span.UsesThis) ->
            let refs = span.References |> List.filter ((<>) "super")
            let extra = if derivedCtor then [ DerivedThis; DerivedSuperResult; DerivedFieldInit ] else []
            StmtNode(SDeferredBody { span with SuperHome = Some(homeName,inStatic,(if derivedCtor then 1 else 0)); UsesThis = true
                                               References = homeName :: "%superCalled" :: extra @ refs })
        | ExprNode EThis, _ when derivedCtor -> ExprNode thisExpr
        | ExprNode(ECall(EVar "super", _)), ExprNode(ECall(_,args)) ->
            if derivedCtor then
                let target = intrinsicCall SuperConstructor [ctor]
                ExprNode(derivedSuperCall ctor (callWithThis target thisExpr args))
            else ExprNode(EComma [callWithThis ctor EThis args; EAssign(EVar "%superCalled",EBool true); EThis])
        | ExprNode(ECall(EProperty(EVar "super",m),_)), ExprNode(ECall(_,args)) ->
            ExprNode(callWithThis (EProperty(home,m)) thisExpr args)
        | ExprNode(ECall(EIndex(EVar "super",_),_)), ExprNode(ECall(EIndex(_,key),args)) ->
            ExprNode(callWithThis (EIndex(home,key)) thisExpr args)
        // A super property read runs a getter with `this` as its receiver (Reflect.get), not
        // the home object. Assignment and update targets stay references to the home object.
        | ExprNode(EAssign((EProperty(EVar "super",_) | EIndex(EVar "super",_)),_)), ExprNode(EAssign(target,rhs)) ->
            ExprNode(EAssign(homeReference target,rhs))
        | ExprNode(ECompoundAssign(_,(EProperty(EVar "super",_) | EIndex(EVar "super",_)),_)), ExprNode(ECompoundAssign(op,target,rhs)) ->
            ExprNode(ECompoundAssign(op,homeReference target,rhs))
        | ExprNode(EUnary((PreInc | PostInc | PreDec | PostDec | Delete),(EProperty(EVar "super",_) | EIndex(EVar "super",_)))),
          ExprNode(EUnary(op,target)) ->
            ExprNode(EUnary(op,homeReference target))
        | ExprNode(EProperty(EVar "super",p)), _ -> ExprNode(EBuiltinCall("reflect_get", [home; EString p; thisExpr]))
        | ExprNode(EIndex(EVar "super",_)), ExprNode(EIndex(_,key)) -> ExprNode(EBuiltinCall("reflect_get", [home; key; thisExpr]))
        | _ -> rebuilt
    rewriteStmts rewrite true body
/// A derived constructor's own statements: `super` and `this` rewritten, and its
/// `return` statements. A body the lazy parser saved is marked to get the same when it is
/// parsed.
and private derivedConstructorBody homeName body =
    rewriteClassSuper homeName false 1 body
    |> List.map (function
        | SDeferredBody span -> SDeferredBody { span with SuperHome = Some(homeName,false,2); UsesThis = true
                                                          References = homeName :: "%superCalled" :: DerivedThis :: DerivedSuperResult :: DerivedFieldInit :: span.References }
        | stmt -> stmt)
    |> derivedConstructorReturns
/// Re-enter at the grammar production that certified this body, in its original
/// lexical context. Child headers are parsed normally; their body intervals are
/// consumed by parseFunctionBody without producing their syntax a second time.
let parseDeferredBody (span: DeferredBody) : Stmt list =
    let saved = ParserThreadState.PrivateScopeCounter
    let names, scopes = ParserThreadState.PrivateSymbolMap, ParserThreadState.PrivateSymbolStack
    try
        ParserThreadState.PrivateScopeCounter <- span.PrivateStart
        ParserThreadState.PrivateSymbolMap <- span.PrivateNames
        ParserThreadState.PrivateSymbolStack <- span.PrivateScopes
        let state = createState span.Tokens span.StartToken span.EndToken span.Source true
        state.Strict <- span.IsStrict
        state.SourceId <- span.SourceId
        state.ModuleUrl <- span.ModuleUrl
        state.SavedChildren <- if List.isEmpty span.Children then Array.empty else Array.ofList span.Children
        state.SavedChildCursor <- 0
        let body =
            if span.IsExpression then
                let body = [SReturn(Some(tree (parseRun (parseAssignment state))))]
                guardConciseBody state 0 body
            else
                let struct(stmts,_) = parseRun (parseBracedStatements state true)
                stmts
        expect state TEof
        if traceDeferredBodies then traceDeferredBody "materialized" span
        match span.SuperHome with
        | Some(home,_,2) -> rewriteClassSuper home false 1 body |> derivedConstructorReturns
        | Some(home,stat,derived) -> rewriteClassSuper home stat derived body
        | None -> body
    finally
        ParserThreadState.PrivateScopeCounter <- saved
        ParserThreadState.PrivateSymbolMap <- names
        ParserThreadState.PrivateSymbolStack <- scopes
deferredBodyMaterializer.Value <- parseDeferredBody

/// The parameters of a dynamic function: names (each must lex as one identifier) or source
/// text parsed as FormalParameters.
type DynamicParameters =
    | ParameterNames of string list
    | ParameterText of string

/// CreateDynamicFunction's parse (ECMA-262 CreateDynamicFunction): the parameters and the body
/// are each lexed ALONE and parsed as FormalParameters and FunctionBody. They meet only as
/// token arrays, between synthetic `(` `)` `{` `}` tokens at known indices, and each production
/// must end exactly at its own synthetic token: a `)` or `}` in either text that would close
/// the function early (`}); evil(); (function(){`) is a SyntaxError, and nothing in one text
/// can reach the other. Positions in errors are those of the text they occur in (line 1 is its
/// first line). The source text (Function.prototype.toString) is the spec's synthesized
/// `function <name>(<parameters>\n) {\n<body>\n}`; it is never parsed. The result is an
/// anonymous function expression (the caller gives it its name without a binding).
let parseDynamicFunction (isAsync: bool) (name: string) (parameters: DynamicParameters) (body: string) : Expr =
    resetParserState ()
    let lexAlone (text: string) = Lexer.tokenizeArray text |> Array.filter (fun t -> t.Token <> TEof)
    let shift by (t: TokenInfo) = { t with Offset = t.Offset + by; EndOffset = t.EndOffset + by }
    let parameterTokens, parameterText =
        match parameters with
        | ParameterText text -> lexAlone text, text
        | ParameterNames names ->
            let tokens = ResizeArray<TokenInfo>()
            let mutable offset = 0
            names |> List.iteri (fun i n ->
                if i > 0 then
                    tokens.Add { Token = TComma; Line = 1; Column = offset + 1; Offset = offset; EndOffset = offset + 1 }
                    offset <- offset + 1
                match lexAlone n with
                | [| { Token = TIdent _ } as t |] when t.Offset = 0 && t.EndOffset = n.Length -> tokens.Add (shift offset t)
                | _ -> failwithf "Invalid parameter name '%s'" n
                offset <- offset + n.Length)
            tokens.ToArray(), String.concat "," names
    let bodyTokens = lexAlone body
    let prefix = (if isAsync then "async function " else "function ") + name + "("
    let middle = "\n) {\n"
    let source = prefix + parameterText + middle + body + "\n}"
    let bodyStart = prefix.Length + parameterText.Length + middle.Length
    let lastLine = if bodyTokens.Length = 0 then 1 else bodyTokens.[bodyTokens.Length - 1].Line
    let synthetic token offset line = { Token = token; Line = line; Column = 0; Offset = offset; EndOffset = offset + 1 }
    let tokens =
        Array.concat [
            [| { synthetic TLParen 0 1 with EndOffset = prefix.Length } |]
            parameterTokens |> Array.map (shift prefix.Length)
            [| synthetic TRParen (prefix.Length + parameterText.Length + 1) 1; synthetic TLBrace (bodyStart - 2) 1 |]
            bodyTokens |> Array.map (shift bodyStart)
            [| synthetic TRBrace (source.Length - 1) (lastLine + 1)
               { synthetic TEof source.Length (lastLine + 1) with EndOffset = source.Length } |] ]
    let closeParen = 1 + parameterTokens.Length
    let closeBrace = closeParen + 2 + bodyTokens.Length
    let state = createState tokens 0 tokens.Length source false
    let parsed =
        parseRun (parseFunctionHeaderScope state None false (fun () -> parseTask {
            let! parameterList, defaults = parseParametersWithDefaults state
            if state.Pos <> closeParen + 1 then failAt state "Unexpected token in the parameters"
            let! statements = parseFunctionBody state false
            if state.Pos <> closeBrace + 1 then failAt state "Unexpected token in the function body"
            return buildExpr state (fun () ->
                let parameterList, statements =
                    injectArguments state 0 parameterList (defaults @ withFunctionSpan state 0 statements)
                if isAsync then EAsyncFunction(None, parameterList, statements)
                else EFunction(None, parameterList, statements))
        }))
    expect state TEof
    tree parsed

let private parseSource defaultDefer inheritedStrict moduleUrl importBaseUrl (input: string) : Program =
    resetParserState ()
    let profile = System.Environment.GetEnvironmentVariable("JS_PARSER_PROFILE") = "1"
    let start = if profile then Stopwatch.GetTimestamp() else 0L
    let tokens = Lexer.tokenizeArray input
    let tokenizeDone = if profile then Stopwatch.GetTimestamp() else 0L
    let allocated = if profile then GC.GetAllocatedBytesForCurrentThread() else 0L
    let lazyPreparse =
        match Environment.GetEnvironmentVariable("JS_LAZY_PREPARSE") with
        | "1" -> true
        | "0" -> false
        | _ -> defaultDefer
    let state = createState tokens 0 tokens.Length input lazyPreparse
    state.ModuleUrl <- moduleUrl
    if moduleUrl.IsSome then state.Declarations <- DeclarationRegion(null,null,true)
    state.Strict <- inheritedStrict || moduleUrl.IsSome
    let struct(program,_) = parseRun (parseStatementList state TEof true)
    lastModuleHasTopLevelAwait <- state.TopLevelAwait
    if moduleUrl.IsSome && state.SourceId >= 0 then
        Js.Runtime.FuncTable.setSourceUrl state.SourceId moduleUrl.Value
        Js.Runtime.FuncTable.setSourceImportBase state.SourceId importBaseUrl
    if profile then
        let parseDone = Stopwatch.GetTimestamp()
        let astBytes = GC.GetAllocatedBytesForCurrentThread() - allocated
        let toUs ticks = string (ticks * 1000000L / Stopwatch.Frequency) + "us"
        Console.Error.WriteLine(
            "[parser-profile] len=" + string input.Length + " tokens=" + string tokens.Length
            + " tokenize=" + toUs (tokenizeDone - start) + " ast=" + toUs (parseDone - tokenizeDone)
            + " total=" + toUs (parseDone - start) + " stmts=" + string program.Length
            + " astBytes=" + string astBytes)
    if lazyPreparse && traceDeferredBodies then
        eprintfn "[lazy-preparse] sourceUtf16=%d deferred=%d deferredUtf16=%d"
            input.Length state.DeferredBodies state.DeferredBodyUnits
    if not state.UsesImportMeta then program
    else
        let metadata = intrinsicCall DefineData [EBuiltinCall("obj_create", [ENull]); EString "url"; EString moduleUrl.Value; EBool false]
        afterDirectives [SSyntheticDecl("%importMeta", metadata)] program

let parsePage defaultDefer input = parseSource defaultDefer false ValueNone "" input

let parse input = parsePage false input

let parseEval inheritedStrict input = parseSource false inheritedStrict ValueNone "" input

let private defaultDeferForSourceLength (sourceLength: int) =
    let defaultThreshold = 8 * 1024
    match Environment.GetEnvironmentVariable("JS_BASELINE_V4_DEFER_BODIES") with
    | "1" -> true
    | "0" -> false
    | _ ->
        match Environment.GetEnvironmentVariable("JS_BASELINE_V4_DEFER_BODY_THRESHOLD") with
        | null
        | "" -> sourceLength >= defaultThreshold
        | raw ->
            match Int32.TryParse raw with
            | true, threshold when threshold >= 0 -> sourceLength >= threshold
            | _ -> sourceLength >= defaultThreshold

/// Import metadata names the module, but an inline module resolves against the document base.
let parseModuleWithImportBase url baseUrl (input: string) =
    parseSource (defaultDeferForSourceLength input.Length) true (ValueSome url) baseUrl input

let parseModule url input = parseModuleWithImportBase url url input
