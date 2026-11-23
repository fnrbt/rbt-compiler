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
}

let create (tokens: TokenInfo list) =
    { Tokens = Array.ofList tokens; Pos = 0; OriginalInput = ""; SourceId = -1
      ModuleUrl = ValueNone; UsesImportMeta = false }

let createWithInputArray (tokens: TokenInfo array) (input: string) =
    { Tokens = tokens; Pos = 0; OriginalInput = input; SourceId = -1
      ModuleUrl = ValueNone; UsesImportMeta = false }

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
        // Check outer class scopes
        let rec search stk =
            match stk with
            | [] -> failwithf "Private field #%s used outside of class body" name
            | m :: rest ->
                match Map.tryFind name m with
                | Some id -> EPrivateSymbol id
                | None -> search rest
        search ParserThreadState.PrivateSymbolStack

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

/// Parse binary operators left-associative (with stop set optimization)
let private binaryOp state parseOperand tryOp =
    let mutable left = parseOperand state
    let mutable keepGoing = true
    while keepGoing do
        match tryOp (peek state) with
        | Some op ->
            advance state |> ignore
            let right = parseOperand state
            left <- EBinary(op, left, right)
        | None ->
            keepGoing <- false
    left

let private tryMulOp = function
    | TStar -> Some Mul
    | TSlash -> Some Div
    | TPercent -> Some Mod
    | _ -> None

let private tryAddOp = function
    | TPlus -> Some Add
    | TMinus -> Some Sub
    | _ -> None

let private tryBitShiftOp = function
    | TLeftShift -> Some Shl
    | TRightShift -> Some Shr
    | TUnsignedRightShift -> Some UShr
    | _ -> None

let private tryComparisonOp = function
    | TLt -> Some Lt
    | TGt -> Some Gt
    | TLe -> Some Le
    | TGe -> Some Ge
    | TIn -> Some In
    | TInstanceOf -> Some InstanceOf
    | _ -> None

let private tryEqualityOp = function
    | TEq -> Some Eq
    | TNe -> Some Ne
    | TStrictEq -> Some StrictEq
    | TStrictNe -> Some StrictNe
    | _ -> None

let private tryBitAndOp = function
    | TBitAnd -> Some BitAnd
    | _ -> None

let private tryBitXorOp = function
    | TBitXor -> Some BitXor
    | _ -> None

let private tryBitOrOp = function
    | TBitOr -> Some BitOr
    | _ -> None

let private tryAndOp = function
    | TAnd -> Some And
    | _ -> None

let private tryOrOp = function
    | TOr -> Some Or
    | _ -> None

let private tryNullCoalesceOp = function
    | TQuestionQuestion -> Some NullCoalesce
    | _ -> None

/// Parse separated list until stop token (nla_repsep)
let private sepByUntil state stop sep parseItem =
    let mutable items = []
    while not (check state stop) && not (atEnd state) do
        items <- parseItem state :: items
        if not (check state stop) then expect state sep
    List.rev items

/// Parse zero-or-more until stop token
let private manyUntil state stop parseItem =
    let mutable items = []
    while not (check state stop) && not (atEnd state) do
        items <- parseItem state :: items
    List.rev items

/// Optional parse with lookahead
let private optional state tok f =
    if matchTok state tok then Some (f()) else None

/// Parse between delimiters (e.g., parentheses, brackets, braces)
let private bracketed state open' close parser =
    expect state open'
    let result = parser state
    expect state close
    result

/// Parse postfix operations (for call chains like foo.bar[0](args))
let private postfix state parseBase handlers =
    let mutable expr = parseBase state
    let mutable cont = true
    while cont do
        match List.tryFind (fun (tok, _) -> check state tok) handlers with
        | Some (tok, handler) ->
            advance state |> ignore
            expr <- handler state expr
        | None -> cont <- false
    expr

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
let rec private afterDirectives initializers = function
    | (SExpr(EString _) as directive) :: rest -> directive :: afterDirectives initializers rest
    | rest -> initializers @ rest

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

/// Only the "arguments" bit of free-variable analysis is needed while building
/// functions. Respect local bindings and nested non-arrow function boundaries
/// without constructing a Set of every identifier in each function body.
let rec private exprUsesArguments (expr: Expr) : bool =
    match expr with
    | EVar name -> name = "arguments"
    | EBinary(_, a, b) | EIndex(a, b) | EAssign(a, b) | ECompoundAssign(_, a, b) ->
        exprUsesArguments a || exprUsesArguments b
    | EUnary(_, e) | EProperty(e, _) | EAwait e | EYield e | EYieldStar e | ESpread e ->
        exprUsesArguments e
    | ECall(fn, args) | ENew(fn, args) ->
        exprUsesArguments fn || List.exists exprUsesArguments args
    | EObject props ->
        List.exists (fun (key, value) ->
            (match key with PropExpr e -> exprUsesArguments e | _ -> false)
            || exprUsesArguments value) props
    | EArray items | EComma items | EBuiltinCall(_, items) | ETemplateLiteral(_, items) ->
        List.exists exprUsesArguments items
    | ETernary(cond, yes, no) ->
        exprUsesArguments cond || exprUsesArguments yes || exprUsesArguments no
    | EArrowFunction(parameters, body) | EAsyncArrowFunction(parameters, body) ->
        not (List.exists (fun p -> p = "arguments" || p = "...arguments") parameters)
        && List.exists stmtUsesArguments body
    | EFunction _ | EAsyncFunction _ | EGeneratorFunction _ ->
        false // These functions bind their own arguments.
    | ENumber _ | EString _ | EBool _ | ENull | EUndefined | EThis
    | ERegex _ | EPrivateSymbol _ | EIntrinsic _ -> false

and private stmtUsesArguments (stmt: Stmt) : bool =
    match stmt with
    | SVar(name, Some e) | SLet(name, Some e) ->
        name <> "arguments" && exprUsesArguments e
    | SConst(name, e) | SSyntheticDecl(name, e) ->
        name <> "arguments" && exprUsesArguments e
    | SVar(_, None) | SLet(_, None) | SBreak _ | SContinue _ | SEmpty
    | SImport _ -> false
    | SExpr e | SThrow e | SExportDefault e -> exprUsesArguments e
    | SReturn value -> Option.exists exprUsesArguments value
    | SBlock stmts | SSeq stmts -> List.exists stmtUsesArguments stmts
    | SWith(e, stmts) -> exprUsesArguments e || List.exists stmtUsesArguments stmts
    | SIf(cond, thenBranch, elseBranch) ->
        exprUsesArguments cond || stmtUsesArguments thenBranch
        || Option.exists stmtUsesArguments elseBranch
    | SWhile(cond, body) | SDoWhile(body, cond) ->
        exprUsesArguments cond || stmtUsesArguments body
    | SFor(init, cond, incr, body) ->
        Option.exists stmtUsesArguments init || Option.exists exprUsesArguments cond
        || Option.exists exprUsesArguments incr || stmtUsesArguments body
    | SForIn(decl, source, body) | SForOf(decl, source, body) ->
        exprUsesArguments source
        || ((match decl with ForVar n | ForLet n | ForConst n | ForExisting n -> n <> "arguments")
            && stmtUsesArguments body)
    | SFunction _ | SAsyncFunction _ | SGeneratorFunction _ ->
        false // The function's own binding excludes "arguments" from its free variables.
    | SLabel(_, inner) -> stmtUsesArguments inner
    | STry(tryBody, exnVar, catchBody, finallyBody) ->
        List.exists stmtUsesArguments tryBody
        || (exnVar <> "arguments" && List.exists stmtUsesArguments catchBody)
        || Option.exists (List.exists stmtUsesArguments) finallyBody
    | SSwitch(expr, cases) ->
        exprUsesArguments expr
        || List.exists (fun c ->
            Option.exists exprUsesArguments c.Test || List.exists stmtUsesArguments c.Body) cases
    | SExport(ExportDecl decl) -> stmtUsesArguments decl
    | SExport _ -> false

let rec private parsePrimary state =
    // Try arrow function first (handles x => and (x) => cases)
    match tryParseArrowFunction state with
    | Some arrowFn -> arrowFn
    | None ->
        match peek state with
        | TNumber n -> advance state |> ignore; ENumber n
        | TBigInt digits -> advance state |> ignore; EBuiltinCall("js_bigint_from_string", [EString digits])
        | TString s -> advance state |> ignore; EString s
        | TTrue -> advance state |> ignore; EBool true
        | TFalse -> advance state |> ignore; EBool false
        | TNull -> advance state |> ignore; ENull
        | TUndefined -> advance state |> ignore; EUndefined
        | TThis -> advance state |> ignore; EThis
        | TSuper -> advance state |> ignore; EVar "super"
        | TIdent name -> advance state |> ignore; EVar name
        // Contextual keywords usable as identifiers
        | TFrom -> advance state |> ignore; EVar "from"
        | TAs -> advance state |> ignore; EVar "as"
        | TOf -> advance state |> ignore; EVar "of"
        | TStatic -> advance state |> ignore; EVar "static"
        | TTemplateNoSub(s, _) -> advance state |> ignore; EString s
        | TTemplateHead _ -> parseTemplateLiteral state
        | TLParen -> bracketed state TLParen TRParen parseExpr
        | TLBrace -> parseObjectLiteral state
        | TLBracket -> parseArrayLiteral state
        | TFunction -> parseFunctionExpr state
        | TImport when checkAt state 1 TDot && checkAt state 2 (TIdent "meta") ->
            if state.ModuleUrl.IsNone then failwith "SyntaxError: import.meta outside a module"
            state.Pos <- state.Pos + 3
            state.UsesImportMeta <- true
            // A meta-property produces a value, never an assignment target.
            EComma [EVar "%importMeta"]
        | TImport ->
            // import(specifier) — dynamic import expression
            advance state |> ignore
            expect state TLParen
            let specifier = parseExpr state
            expect state TRParen
            ECall(EVar "dynamicImportImpl", [specifier])
        | TNew when checkAt state 1 TDot && checkAt state 2 (TIdent "target") ->
            advance state |> ignore
            advance state |> ignore
            advance state |> ignore
            EProperty(EThis, "constructor")
        | TNew -> parseNewExpr state
        | TAsync -> parseAsyncFunctionExpr state
        | TClass -> parseClassExpr state
        | TSlash | TSlashAssign ->
            // Re-lex as regex literal from original input
            parseRegexLiteral state
        | TRegex(pattern, flags) ->
            advance state |> ignore
            ERegex(pattern, flags)
        | _ ->
            let pos = if state.Pos < state.Tokens.Length then state.Tokens.[state.Pos].Line else -1
            let col = if state.Pos < state.Tokens.Length then state.Tokens.[state.Pos].Column else -1
            failwithf "Unexpected token %A at line %d col %d" (peek state) pos col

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
        ERegex(pattern, flags)
    | _ -> failwith "Expected TRegex from readRegexBody"

and private parseTemplateLiteral state =
    // TTemplateHead has already been peeked, consume it
    let headText = match advance state with TTemplateHead(s, _) -> s | _ -> failwith "Expected template head"
    let parts = ResizeArray<string>()
    let exprs = ResizeArray<Expr>()
    parts.Add(headText)
    // Parse expression, then expect TTemplateMiddle or TTemplateTail
    let mutable cont = true
    while cont do
        let expr = parseExpr state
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
    ETemplateLiteral(List.ofSeq parts, List.ofSeq exprs)

and private parseObjectLiteral state =
    bracketed state TLBrace TRBrace (fun state ->
        sepByUntil state TRBrace TComma (fun state ->
            let propStart = state.Pos
            if matchTok state TDotDotDot then
                (PropSpread, parseAssignment state)
            elif peek state = TLBracket then
                // Computed property name: { [expr]: value } or { [expr]() { ... } }
                advance state |> ignore  // consume [
                let keyExpr = parseAssignment state
                expect state TRBracket
                if peek state = TLParen then
                    // Computed method shorthand: { [expr]() { ... } }
                    let (parameters, defaultStmts) = parseParametersWithDefaults state
                    let body = parseBlock state |> withFunctionSpan state propStart
                    let (parameters', body') = injectArguments parameters (defaultStmts @ body)
                    (PropExpr keyExpr, EFunction(None, parameters', body'))
                else
                    expect state TColon
                    (PropExpr keyExpr, parseAssignment state)
            elif peek state = TStar then
                // Generator method shorthand: { *gen() { ... } }. Like the
                // ordinary method shorthand below, the function is anonymous:
                // the property key names it via NamedEvaluation, not a binding.
                advance state |> ignore  // consume *
                let name =
                    match advance state with
                    | TIdent n | TString n -> n
                    | TNumber n -> Js.Runtime.NumberFormat.toJsString n
                    | tok ->
                        let pos = if state.Pos < state.Tokens.Length then state.Tokens.[state.Pos].Line else -1
                        failwithf "Expected generator method name, got %A at line %d" tok pos
                let (parameters, defaultStmts) = parseParametersWithDefaults state
                let body = parseBlock state |> withFunctionSpan state propStart
                (PropName name, EGeneratorFunction(None, parameters, defaultStmts @ body))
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
                    let key =
                        match peek state with
                        | TIdent n | TString n -> advance state |> ignore; PropName n
                        | TNumber n -> advance state |> ignore; PropName (Js.Runtime.NumberFormat.toJsString n)
                        | TLBracket ->
                            advance state |> ignore
                            let keyExpr = parseAssignment state
                            expect state TRBracket
                            PropExpr keyExpr
                        | _ -> PropName (consumeSpecifierName state)
                    let (parameters, defaultStmts) = parseParametersWithDefaults state
                    let body = parseBlock state |> withFunctionSpan state propStart
                    let (parameters', body') = injectArguments parameters (defaultStmts @ body)
                    (key, EAsyncFunction(None, parameters', body'))
                // Check for getter/setter: get propName() { ... } / set propName(x) { ... }
                elif (name = "get" || name = "set") && (match peek state with TIdent _ -> true | _ -> false) then
                    let propName = match advance state with TIdent n -> n | _ -> ""
                    let propKey = if name = "get" then PropGetter propName else PropSetter propName
                    let (parameters, defaultStmts) = parseParametersWithDefaults state
                    let body = parseBlock state |> withFunctionSpan state propStart
                    let (parameters', body') = injectArguments parameters (defaultStmts @ body)
                    (propKey, EFunction(None, parameters', body'))
                elif peek state = TColon then
                    // Regular: { x: expr }
                    advance state |> ignore
                    (PropName name, parseAssignment state)
                elif peek state = TLParen then
                    // Method shorthand: { foo() { ... } } -> { foo: function() { ... } }
                    let (parameters, defaultStmts) = parseParametersWithDefaults state
                    let body = parseBlock state |> withFunctionSpan state propStart
                    let (parameters', body') = injectArguments parameters (defaultStmts @ body)
                    (PropName name, EFunction(None, parameters', body'))
                else
                    // Property shorthand: { x } means { x: x }
                    (PropName name, EVar name)
        )
    ) |> EObject

and private parseArrayLiteral state =
    expect state TLBracket
    let mutable items = []
    while not (check state TRBracket) && not (atEnd state) do
        if check state TComma then
            // Elision: [,x] or [x,,y] — a hole in a literal, a skipped element in a pattern
            items <- Elision.expr :: items
            advance state |> ignore
        else
            let item =
                if matchTok state TDotDotDot then ESpread(parseAssignment state)
                else parseAssignment state
            items <- item :: items
            if not (check state TRBracket) then
                expect state TComma
    expect state TRBracket
    EArray(List.rev items)

and private parseFunctionExpr state =
    let fnStart = state.Pos
    expect state TFunction
    // Check for generator: function* ...
    if matchTok state TStar then
        // (A function expression's own name may be a contextual keyword: `function from() {}`.)
        let name = tryConsumeIdent state
        let (parameters, defaultStmts) = parseParametersWithDefaults state
        let body = parseBlock state |> withFunctionSpan state fnStart
        EGeneratorFunction(name, parameters, defaultStmts @ body)
    else
        let name = tryConsumeIdent state
        let (parameters, defaultStmts) = parseParametersWithDefaults state
        let body = parseBlock state |> withFunctionSpan state fnStart
        let (parameters', body') = injectArguments parameters (defaultStmts @ body)
        EFunction(name, parameters', body')

and private parseAsyncFunctionExpr state =
    let fnStart = state.Pos
    expect state TAsync
    // Check for async arrow: async () => ... or async x => ...
    if peek state <> TFunction then
        // Try parsing as async arrow function
        match tryParseArrowFunction state with
        | Some(EArrowFunction(parms, body)) ->
            // The source text of an async arrow starts at `async`.
            EAsyncArrowFunction(parms, FunctionInfo.withoutSpan body |> withFunctionSpan state fnStart)
        | _ ->
            failwith "Expected function or arrow after async"
    else
    expect state TFunction
    let name = tryConsumeIdent state
    let (parameters, defaultStmts) = parseParametersWithDefaults state
    let body = parseBlock state |> withFunctionSpan state fnStart
    let (parameters', body') = injectArguments parameters (defaultStmts @ body)
    EAsyncFunction(name, parameters', body')

/// Try to parse arrow function: (params) => body or ident => body
and private tryParseArrowFunction state =
    let startPos = state.Pos
    match peek state with
    | TIdent name ->
        // Single param arrow: x => body
        advance state |> ignore
        if peek state = TArrow then
            advance state |> ignore
            let body = parseArrowBody state |> withFunctionSpan state startPos
            Some (EArrowFunction([name], FunctionInfo.lengthStmt 1 :: body))
        else
            // Not an arrow function, restore position
            state.Pos <- startPos
            None
    | TLParen ->
        // Lookahead: scan past balanced parens to check for =>
        let scanPos = state.Pos
        advance state |> ignore  // consume (
        let mutable depth = 1
        let mutable scanOk = true
        while depth > 0 && scanOk && state.Pos < state.Tokens.Length do
            match advance state with
            | TLParen -> depth <- depth + 1
            | TRParen -> depth <- depth - 1
            | TEof -> scanOk <- false
            | _ -> ()
        let isArrow = scanOk && depth = 0 && peek state = TArrow
        state.Pos <- startPos  // restore for actual parsing
        if isArrow then
            let (paramNames, defaultStmts) = parseParametersWithDefaults state
            if peek state = TArrow then
                advance state |> ignore
                let body = parseArrowBody state |> withFunctionSpan state startPos
                Some (EArrowFunction(paramNames, defaultStmts @ body))
            else
                state.Pos <- startPos
                None
        else
            None
    | _ -> None

/// Parse arrow function body: either expression or block
and private parseArrowBody state =
    if peek state = TLBrace then
        parseBlock state  // { statements }
    else
        // Single expression - wrap in return
        [SReturn(Some (parseAssignment state))]

and private parseNewExpr state =
    expect state TNew
    // Parse constructor: primary + member access (.prop, [idx]) but NOT call chains
    let mutable ctor =
        if peek state = TNew then parseNewExpr state
        else parsePrimary state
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
            let idx = parseExpr state
            expect state TRBracket
            ctor <- EIndex(ctor, idx)
        | _ -> keepGoing <- false
    // Consume one argument list for the new expression
    if check state TLParen then
        expect state TLParen
        let args =
            if check state TRParen then []
            else sepByUntil state TRParen TComma (fun state ->
                if peek state = TDotDotDot then
                    advance state |> ignore
                    ESpread(parseAssignment state)
                else
                    parseAssignment state)
        expect state TRParen
        ENew(ctor, args)
    else
        ENew(ctor, [])

and private parseCall state =
    let mutable expr = parsePrimary state
    let mutable cont = true
    while cont do
        match peek state with
        | TLParen ->
            advance state |> ignore
            let args = if check state TRParen then []
                       else sepByUntil state TRParen TComma (fun state ->
                           if peek state = TDotDotDot then
                               advance state |> ignore
                               ESpread(parseAssignment state)
                           else
                               parseAssignment state)
            expect state TRParen
            expr <- ECall(expr, args)
        | TDot ->
            advance state |> ignore
            let tok = advance state
            match tok with
            | TPrivateIdent name ->
                expr <- EIndex(expr, resolvePrivateIdent name)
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
                | Some prop -> expr <- EProperty(expr, prop)
                | None -> failwith "Expected property name after '.'"
        | TQuestionDot ->
            advance state |> ignore
            // Use temp var to avoid exponential expression duplication in chains:
            // optChainTmpN = expr; optChainTmpN == null ? undefined : optChainTmpN.prop
            ParserThreadState.OptionalChainCounter <- ParserThreadState.OptionalChainCounter + 1
            let tmpName = syntheticName "optChainTmp" ParserThreadState.OptionalChainCounter
            let tmpVar = EVar tmpName
            // Use == (loose eq) so null==undefined catches both
            let isNullish = EBinary(Eq, tmpVar, ENull)
            let parseCallArgs () =
                advance state |> ignore
                let args =
                    if check state TRParen then []
                    else
                        sepByUntil state TRParen TComma (fun state ->
                            if peek state = TDotDotDot then
                                advance state |> ignore
                                ESpread(parseAssignment state)
                            else
                                parseAssignment state)
                expect state TRParen
                args
            let rec exprContainsAwait expr =
                match expr with
                | EAwait _ -> true
                | EFunction _
                | EAsyncFunction _
                | EAsyncArrowFunction _
                | EGeneratorFunction _ -> false
                | EArrowFunction(_, body) -> stmtsContainAwait body
                | EBinary(_, l, r)
                | EAssign(l, r)
                | ECompoundAssign(_, l, r) ->
                    exprContainsAwait l || exprContainsAwait r
                | EUnary(_, e)
                | EProperty(e, _)
                | ESpread e
                | EYield e
                | EYieldStar e ->
                    exprContainsAwait e
                | EIndex(obj, key) ->
                    exprContainsAwait obj || exprContainsAwait key
                | ECall(fn, args)
                | ENew(fn, args) ->
                    exprContainsAwait fn || List.exists exprContainsAwait args
                | EObject props ->
                    props
                    |> List.exists (fun (key, value) ->
                        let keyAwait =
                            match key with
                            | PropExpr e -> exprContainsAwait e
                            | _ -> false
                        keyAwait || exprContainsAwait value)
                | EArray items
                | EComma items
                | EBuiltinCall(_, items)
                | ETemplateLiteral(_, items) ->
                    List.exists exprContainsAwait items
                | ETernary(c, t, e) ->
                    exprContainsAwait c || exprContainsAwait t || exprContainsAwait e
                | _ -> false
            and stmtContainsAwait stmt =
                match stmt with
                | SExpr e
                | SThrow e
                | SExportDefault e ->
                    exprContainsAwait e
                | SVar(_, value)
                | SLet(_, value) ->
                    value |> Option.exists exprContainsAwait
                | SConst(_, value)
                | SSyntheticDecl(_, value) ->
                    exprContainsAwait value
                | SReturn value ->
                    value |> Option.exists exprContainsAwait
                | SBlock body
                | SSeq body ->
                    stmtsContainAwait body
                | SIf(cond, thn, els) ->
                    exprContainsAwait cond
                    || stmtContainsAwait thn
                    || (els |> Option.exists stmtContainsAwait)
                | SWhile(cond, body) ->
                    exprContainsAwait cond || stmtContainsAwait body
                | SDoWhile(body, cond) ->
                    stmtContainsAwait body || exprContainsAwait cond
                | SFor(init, cond, step, body) ->
                    (init |> Option.exists stmtContainsAwait)
                    || (cond |> Option.exists exprContainsAwait)
                    || (step |> Option.exists exprContainsAwait)
                    || stmtContainsAwait body
                | SForIn(_, source, body)
                | SForOf(_, source, body) ->
                    exprContainsAwait source || stmtContainsAwait body
                | STry(body, _, handler, cleanup) ->
                    stmtsContainAwait body
                    || stmtsContainAwait handler
                    || (cleanup |> Option.exists stmtsContainAwait)
                | SSwitch(test, cases) ->
                    exprContainsAwait test
                    || (cases |> List.exists (fun c ->
                        (c.Test |> Option.exists exprContainsAwait) || stmtsContainAwait c.Body))
                | SWith(scopeExpr, body) ->
                    exprContainsAwait scopeExpr || stmtsContainAwait body
                | SLabel(_, body) ->
                    stmtContainsAwait body
                | SExport clause ->
                    match clause with
                    | ExportDecl decl -> stmtContainsAwait decl
                    | _ -> false
                | SFunction _
                | SAsyncFunction _
                | SGeneratorFunction _
                | SImport _
                | SEmpty
                | SBreak _
                | SContinue _ ->
                    false
            and stmtsContainAwait stmts =
                List.exists stmtContainsAwait stmts
            let rec replaceExprVar name replacement expr =
                let rw = replaceExprVar name replacement
                match expr with
                | EVar n when n = name -> replacement
                | EFunction _
                | EAsyncFunction _
                | EAsyncArrowFunction _
                | EGeneratorFunction _ -> expr
                | EArrowFunction(parms, body) -> EArrowFunction(parms, List.map (replaceStmtVar name replacement) body)
                | EBinary(op, l, r) -> EBinary(op, rw l, rw r)
                | EAssign(l, r) -> EAssign(rw l, rw r)
                | ECompoundAssign(op, l, r) -> ECompoundAssign(op, rw l, rw r)
                | EUnary(op, e) -> EUnary(op, rw e)
                | EProperty(obj, prop) -> EProperty(rw obj, prop)
                | EIndex(obj, key) -> EIndex(rw obj, rw key)
                | ECall(fn, args) -> ECall(rw fn, List.map rw args)
                | ENew(fn, args) -> ENew(rw fn, List.map rw args)
                | EObject props ->
                    EObject(props |> List.map (fun (key, value) ->
                        let key' =
                            match key with
                            | PropExpr e -> PropExpr(rw e)
                            | _ -> key
                        key', rw value))
                | EArray items -> EArray(List.map rw items)
                | ETernary(c, t, e) -> ETernary(rw c, rw t, rw e)
                | ETemplateLiteral(parts, exprs) -> ETemplateLiteral(parts, List.map rw exprs)
                | ESpread e -> ESpread(rw e)
                | EAwait e -> EAwait(rw e)
                | EYield e -> EYield(rw e)
                | EYieldStar e -> EYieldStar(rw e)
                | EComma items -> EComma(List.map rw items)
                | EBuiltinCall(name, items) -> EBuiltinCall(name, List.map rw items)
                | _ -> expr
            and replaceStmtVar name replacement stmt =
                let rw = replaceExprVar name replacement
                let rs = replaceStmtVar name replacement
                match stmt with
                | SExpr e -> SExpr(rw e)
                | SThrow e -> SThrow(rw e)
                | SExportDefault e -> SExportDefault(rw e)
                | SVar(n, value) -> SVar(n, Option.map rw value)
                | SLet(n, value) -> SLet(n, Option.map rw value)
                | SConst(n, value) -> SConst(n, rw value)
                | SSyntheticDecl(n, value) -> SSyntheticDecl(n, rw value)
                | SReturn value -> SReturn(Option.map rw value)
                | SBlock body -> SBlock(List.map rs body)
                | SSeq body -> SSeq(List.map rs body)
                | SIf(cond, thn, els) -> SIf(rw cond, rs thn, Option.map rs els)
                | SWhile(cond, body) -> SWhile(rw cond, rs body)
                | SDoWhile(body, cond) -> SDoWhile(rs body, rw cond)
                | SFor(init, cond, step, body) ->
                    SFor(Option.map rs init, Option.map rw cond, Option.map rw step, rs body)
                | SForIn(decl, source, body) -> SForIn(decl, rw source, rs body)
                | SForOf(decl, source, body) -> SForOf(decl, rw source, rs body)
                | STry(body, binding, handler, cleanup) ->
                    STry(List.map rs body, binding, List.map rs handler, Option.map (List.map rs) cleanup)
                | SSwitch(test, cases) ->
                    SSwitch(rw test, cases |> List.map (fun c -> { c with Test = Option.map rw c.Test; Body = List.map rs c.Body }))
                | SWith(scopeExpr, body) -> SWith(rw scopeExpr, List.map rs body)
                | SLabel(label, body) -> SLabel(label, rs body)
                | SExport(ExportDecl decl) -> SExport(ExportDecl(rs decl))
                | _ -> stmt
            let rec consumePlainPostfixTail current =
                match peek state with
                | TLParen ->
                    let args = parseCallArgs()
                    consumePlainPostfixTail (ECall(current, args))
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
                    consumePlainPostfixTail next
                | TLBracket ->
                    advance state |> ignore
                    let index = parseExpr state
                    expect state TRBracket
                    consumePlainPostfixTail (EIndex(current, index))
                | _ ->
                    current

            let optionalChainResult body =
                let body = consumePlainPostfixTail body
                if exprContainsAwait body then
                    let directBody = replaceExprVar tmpName expr body
                    ETernary(EBinary(Eq, expr, ENull), EUndefined, directBody)
                else
                    ECall(EFunction(None, [tmpName], [SReturn(Some(ETernary(isNullish, EUndefined, body)))]), [expr])
            let optionalMemberCallResult obj memberExpr args =
                ParserThreadState.OptionalChainCounter <- ParserThreadState.OptionalChainCounter + 1
                let fnName = syntheticName "optChainTmp" ParserThreadState.OptionalChainCounter
                let fnVar = EVar fnName
                let fnNullish = EBinary(Eq, fnVar, ENull)
                ECall(
                    EFunction(
                        None,
                        [tmpName],
                        [
                            SVar(fnName, Some memberExpr)
                            SReturn(
                                Some(
                                    ETernary(
                                        fnNullish,
                                        EUndefined,
                                        consumePlainPostfixTail (callWithThis fnVar tmpVar args))))
                        ]),
                    [obj])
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
                let body =
                    if check state TLParen then ECall(access, parseCallArgs())
                    else access
                expr <- optionalChainResult body
            | TLParen ->
                // Optional call: expr?.(...args).  If the callee is a member
                // expression, preserve its receiver: obj.method?.() must call
                // method with this === obj, not as a detached function.
                let args = parseCallArgs()
                match expr with
                | EProperty(obj, prop) ->
                    expr <- optionalMemberCallResult obj (EProperty(tmpVar, prop)) args
                | EIndex(obj, key) ->
                    ParserThreadState.OptionalChainCounter <- ParserThreadState.OptionalChainCounter + 1
                    let keyName = syntheticName "optChainTmp" ParserThreadState.OptionalChainCounter
                    let keyVar = EVar keyName
                    let fnName = syntheticName "optChainTmp" (ParserThreadState.OptionalChainCounter + 1)
                    ParserThreadState.OptionalChainCounter <- ParserThreadState.OptionalChainCounter + 1
                    let fnVar = EVar fnName
                    let fnNullish = EBinary(Eq, fnVar, ENull)
                    expr <-
                        ECall(
                            EFunction(
                                None,
                                [tmpName; keyName],
                                [
                                    SVar(fnName, Some(EIndex(tmpVar, keyVar)))
                                    SReturn(
                                        Some(
                                            ETernary(
                                                fnNullish,
                                                EUndefined,
                                                consumePlainPostfixTail (callWithThis fnVar tmpVar args))))
                                ]),
                            [obj; key])
                | _ ->
                    expr <- optionalChainResult (ECall(tmpVar, args))
            | TLBracket ->
                // Optional computed: expr?.[key], with receiver preserved for
                // the immediate method-call form expr?.[key]().
                advance state |> ignore
                let index = parseExpr state
                expect state TRBracket
                let access = EIndex(tmpVar, index)
                let body =
                    if check state TLParen then ECall(access, parseCallArgs())
                    else access
                expr <- optionalChainResult body
            | _ ->
                match keywordPropertyName () with
                | Some prop ->
                    let access = EProperty(tmpVar, prop)
                    let body =
                        if check state TLParen then ECall(access, parseCallArgs())
                        else access
                    expr <- optionalChainResult body
                | None -> failwith "Expected property name, '(' or '[' after '?.'"
        | TLBracket ->
            advance state |> ignore
            let index = parseExpr state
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
                let e = parseExpr state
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
    expr

and private parseUnary state =
    match peek state with
    | TPlus -> advance state |> ignore; EUnary(Pos, parseUnary state)
    | TMinus -> advance state |> ignore; EUnary(Neg, parseUnary state)
    | TNot -> advance state |> ignore; EUnary(Not, parseUnary state)
    | TTypeOf -> advance state |> ignore; EUnary(TypeOf, parseUnary state)
    | TVoid -> advance state |> ignore; EUnary(Void, parseUnary state)
    | TBitNot -> advance state |> ignore; EUnary(BitNot, parseUnary state)
    | TPlusPlus -> advance state |> ignore; EUnary(PreInc, parseUnary state)
    | TMinusMinus -> advance state |> ignore; EUnary(PreDec, parseUnary state)
    | TAwait -> advance state |> ignore; EAwait(parseUnary state)
    | TYield ->
        advance state |> ignore
        match peek state with
        | TStar ->
            advance state |> ignore
            EYieldStar(parseAssignment state)
        | TSemi | TRBrace | TRParen | TEof -> EYield(EUndefined)
        | _ -> EYield(parseAssignment state)
    | TDelete -> advance state |> ignore; EUnary(Delete, parseUnary state)
    | _ -> parsePostfix state

and private parsePostfix state =
    let expr = parseCall state
    match peek state with
    | TPlusPlus -> advance state |> ignore; EUnary(PostInc, expr)
    | TMinusMinus -> advance state |> ignore; EUnary(PostDec, expr)
    | _ -> expr

// All binary operators factored out with JS precedence (low to high):
// || → && → | → ^ → & → ==/!= → </> → <<>> → +- → */% → ** → unary
and private parseExp state =
    // ** is right-associative, so we recurse into parseExp for the right operand
    let left = parseUnary state
    if check state TStarStar then
        advance state |> ignore
        let right = parseExp state
        EBinary(Exp, left, right)
    else left
and private parseMul state = binaryOp state parseExp tryMulOp
and private parseAdd state = binaryOp state parseMul tryAddOp
and private parseBitShift state = binaryOp state parseAdd tryBitShiftOp
and private parseComparison state = binaryOp state parseBitShift tryComparisonOp
and private parseEquality state = binaryOp state parseComparison tryEqualityOp
and private parseBitAnd state = binaryOp state parseEquality tryBitAndOp
and private parseBitXor state = binaryOp state parseBitAnd tryBitXorOp
and private parseBitOr state = binaryOp state parseBitXor tryBitOrOp
and private parseAnd state = binaryOp state parseBitOr tryAndOp
and private parseOr state = binaryOp state parseAnd tryOrOp
and private parseNullCoalesce state = binaryOp state parseOr tryNullCoalesceOp

    and private parseTernary state =
        let cond = parseNullCoalesce state
        if matchTok state TQuestion then
            let thenExpr = parseAssignment state
            expect state TColon
            let elseExpr = parseAssignment state
            ETernary(cond, thenExpr, elseExpr)
        else cond

    and private desugarDestructuringAssignment state pattern rhs =
        ParserThreadState.DestructTmpCounter <- ParserThreadState.DestructTmpCounter + 1
        let sourceTmp = syntheticName "destructAssignTmp" ParserThreadState.DestructTmpCounter
        let stmts = ResizeArray<Stmt>()

        let rec assignTarget target value =
            match target with
            | EAssign(inner, defaultExpr) ->
                ParserThreadState.DestructTmpCounter <- ParserThreadState.DestructTmpCounter + 1
                let valueTmp = syntheticName "destructAssignValueTmp" ParserThreadState.DestructTmpCounter
                stmts.Add(SVar(valueTmp, Some value))
                assignTarget
                    inner
                    (ETernary(EBinary(StrictEq, EVar valueTmp, EUndefined), defaultExpr, EVar valueTmp))
            | EArray items ->
                ParserThreadState.DestructTmpCounter <- ParserThreadState.DestructTmpCounter + 1
                let nestedTmp = syntheticName "destructAssignTmp" ParserThreadState.DestructTmpCounter
                let hasRest = items |> List.exists (function ESpread _ -> true | _ -> false)
                stmts.Add(SVar(nestedTmp, Some (iterTakeExpr value (if hasRest then -1 else items.Length))))
                let mutable index = 0
                for item in items do
                    match item with
                    | EUndefined ->
                        ()
                    | elided when Elision.isElision elided ->
                        ()
                    | ESpread restTarget ->
                        assignTarget restTarget (intrinsicCall ArrayRest [ EVar nestedTmp; ENumber(float index) ])
                    | _ ->
                        assignTarget item (EIndex(EVar nestedTmp, ENumber(float index)))
                    index <- index + 1
            | EObject props ->
                ParserThreadState.DestructTmpCounter <- ParserThreadState.DestructTmpCounter + 1
                let nestedTmp = syntheticName "destructAssignTmp" ParserThreadState.DestructTmpCounter
                stmts.Add(SVar(nestedTmp, Some value))
                assignObject (EVar nestedTmp) props
            | _ ->
                if not (Expr.isLValue target) then failAt state "Invalid assignment target"
                stmts.Add(SExpr(EAssign(target, value)))

        and assignObject sourceExpr props =
            let extractedKeys = ResizeArray<string>()
            for propKey, target in props do
                match propKey with
                | PropName name ->
                    extractedKeys.Add(name)
                    assignTarget target (EProperty(sourceExpr, name))
                | PropExpr keyExpr ->
                    assignTarget target (EIndex(sourceExpr, keyExpr))
                | PropSpread ->
                    assignTarget target (copyPropertiesExpr (EObject []) sourceExpr)
                    match target with
                    | EVar restName ->
                        for key in extractedKeys do
                            stmts.Add(SExpr(EUnary(Delete, EProperty(EVar restName, key))))
                    | _ -> ()
                | PropGetter _ | PropSetter _ ->
                    failAt state "Invalid assignment target"

        stmts.Add(SVar(sourceTmp, Some rhs))
        assignTarget pattern (EVar sourceTmp)
        stmts.Add(SReturn(Some (EVar sourceTmp)))
        ECall(EArrowFunction([], List.ofSeq stmts), [])

    and private parseAssignment state =
        let expr = parseTernary state
        if matchTok state TAssign then
            // Support destructuring assignment: [a, b] = expr
            match expr with
            | EArray _ | EObject _ ->
                desugarDestructuringAssignment state expr (parseAssignment state)
            | _ ->
                if not (Expr.isLValue expr) then failAt state "Invalid assignment target"
                EAssign(expr, parseAssignment state)
        else
            // Check for compound assignment operators
            let compoundOp =
                match peek state with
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
            match compoundOp with
            | Some op ->
                advance state |> ignore
                if not (Expr.isLValue expr) then failAt state "Invalid assignment target"
                ECompoundAssign(op, expr, parseAssignment state)
            | None -> expr

and private parseExpr state =
    let first = parseAssignment state
    if peek state = TComma then
        // Check if this is a for-loop context or other statement context
        // The comma operator only applies in expression contexts
        // We need to be careful: for (a, b; ...) or function(a, b) are NOT comma operators
        // Since parseExpr is only called from expression statement contexts,
        // we can safely parse comma sequences here
        let exprs = ResizeArray<Expr>()
        exprs.Add first
        while peek state = TComma do
            advance state |> ignore
            // Only treat as comma operator if next token is NOT the start of a statement
            // Parse next assignment expression
            exprs.Add(parseAssignment state)
        if exprs.Count = 1 then first
        else EComma(List.ofSeq exprs)
    else first

/// Parse parameter list, returning (names, defaultStmts)
/// Default params are desugared: function f(x = 10) -> f(x) with body prefix: if (x === undefined) x = 10;
/// Rest params are marked with "..." prefix: function f(a, ...rest) -> params = ["a"; "...rest"]
and private parseParametersWithDefaults state : string list * Stmt list =
    let mutable paramCounter = 0
    // `length`: parameters before the first one with a default, or the rest parameter.
    // Only known here: `injectArguments` may replace the whole list afterwards.
    let mutable formalLength = 0
    let mutable formalLengthFixed = false
    bracketed state TLParen TRParen (fun state ->
        if check state TRParen then ([], [FunctionInfo.lengthStmt 0])
        else
            let names = ResizeArray<string>()
            let defaults = ResizeArray<Stmt>()
            let items = sepByUntil state TRParen TComma (fun state ->
                if peek state = TDotDotDot then
                    formalLengthFixed <- true
                    advance state |> ignore  // consume ...
                    if peek state = TLBrace || peek state = TLBracket then
                        // Rest element with a pattern: function f(...[a, b]) / f(...{length}).
                        // The rest array gets a synthetic name and is destructured at the
                        // top of the body, like a destructured ordinary parameter.
                        paramCounter <- paramCounter + 1
                        let syntheticName = syntheticName "restPatternTmp" paramCounter
                        let restName = "..." + syntheticName
                        names.Add(restName)
                        let makeDecl name expr = SVar(name, Some expr)
                        let stmts = ResizeArray<Stmt>()
                        let arity = desugarDestructRecursive state makeDecl (EVar syntheticName) stmts
                        arity |> Option.iter (fun count ->
                            defaults.Add(SExpr(EAssign(EVar syntheticName, iterTakeExpr (EVar syntheticName) count))))
                        for s in stmts do defaults.Add(s)
                        restName
                    else
                    match advance state with
                    | TIdent p ->
                        let restName = "..." + p
                        names.Add(restName)
                        restName
                    | _ -> failwith "Expected parameter name after ..."
                elif peek state = TLBrace || peek state = TLBracket then
                    // Parameter destructuring: function f({x, y}) or function f([a, b])
                    paramCounter <- paramCounter + 1
                    let isArray = peek state = TLBracket
                    let syntheticName = syntheticName (if isArray then "arrayParamTmp" else "objectParamTmp") paramCounter
                    names.Add(syntheticName)
                    // Parse the destructuring pattern and generate body prefix
                    let makeDecl name expr = SVar(name, Some expr)
                    let stmts = ResizeArray<Stmt>()
                    // Where this parameter's statements start: its default goes there, after
                    // the defaults of the parameters to its left (left-to-right evaluation).
                    let ownStart = defaults.Count
                    let arity = desugarDestructRecursive state makeDecl (EVar syntheticName) stmts
                    // An array pattern takes its elements through the iteration
                    // protocol. (A default for the whole parameter is inserted in
                    // front of these statements below, so it applies first.)
                    arity |> Option.iter (fun count ->
                        defaults.Add(SExpr(EAssign(EVar syntheticName, iterTakeExpr (EVar syntheticName) count))))
                    for s in stmts do defaults.Add(s)
                    // Check for default value: function f({x, y} = {})
                    if matchTok state TAssign then
                        formalLengthFixed <- true
                        let defaultExpr = parseAssignment state
                        defaults.Insert(ownStart, SIf(
                            EBinary(StrictEq, EVar syntheticName, EUndefined),
                            SExpr(EAssign(EVar syntheticName, defaultExpr)),
                            None))
                    elif not formalLengthFixed then formalLength <- formalLength + 1
                    syntheticName
                else
                    match tryConsumeIdent state with
                    | Some p ->
                        names.Add(p)
                        if matchTok state TAssign then
                            formalLengthFixed <- true
                            let defaultExpr = parseAssignment state
                            // if (p === undefined) p = defaultExpr;
                            defaults.Add(SIf(
                                EBinary(StrictEq, EVar p, EUndefined),
                                SExpr(EAssign(EVar p, defaultExpr)),
                                None))
                        elif not formalLengthFixed then formalLength <- formalLength + 1
                        p
                    | None -> failwith "Expected parameter name"
            )
            // (The marker after the default / destructuring statements tells the lowering
            // where the parameter binding ends: a generator runs that part at the call.)
            let bindings = List.ofSeq defaults
            (items, FunctionInfo.lengthStmt formalLength :: (if List.isEmpty bindings then [] else bindings @ [FunctionInfo.paramsEndStmt]))
    )

and private parseParameters state =
    let (names, _) = parseParametersWithDefaults state
    names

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
and private parseImport state : Stmt =
    expect state TImport
    match peek state with
    | TString path ->
        // import "module" (side-effect only)
        advance state |> ignore
        matchTok state TSemi |> ignore
        SImport(ImportSideEffect, path)
    | TStar ->
        // import * as ns from "..."
        advance state |> ignore
        expect state TAs
        let ns = match advance state with TIdent n -> n | _ -> failwith "Expected namespace name"
        let path = expectFromPath state
        SImport(ImportNamespace ns, path)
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
        SImport(ImportNamed(List.ofSeq specs), path)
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
                SImport(ImportNamed(List.ofSeq specs), path)
            | TStar ->
                // import foo, * as ns from "..."
                advance state |> ignore
                expect state TAs
                let ns = match advance state with TIdent n -> n | _ -> failwith "Expected namespace name"
                let path = expectFromPath state
                // Emit both default + namespace as a named import with default binding
                let specs = [("default", name)]
                SBlock [SImport(ImportNamed specs, path); SImport(ImportNamespace ns, path)]
            | _ -> failwith "Expected '{' or '*' after comma in import"
        else
            let path = expectFromPath state
            SImport(ImportDefault name, path)
    | _ -> failwith "Unexpected token after 'import'"

/// Parse: export function foo() { ... }
///        export const x = 5
///        export { foo, bar as baz }
///        export default expr
///        export * from "..."
///        export { foo } from "..."
and private parseExport state : Stmt =
    expect state TExport
    match peek state with
    | TDefault ->
        // export default expr
        advance state |> ignore
        let expr =
            match peek state with
            | TFunction -> parseFunctionExprOrDecl state
            | TClass ->
                // export default class Foo { ... } — parse as class decl, wrap in expression
                let classStmt = parseClassDecl state
                match classStmt with
                | SFunction(name, ps, body) -> EFunction(Some name, ps, body)
                | SBlock(SFunction(name, ps, body) :: _) -> EFunction(Some name, ps, body)
                | _ -> failwith "Expected class to desugar to function"
            | _ ->
                let e = parseAssignment state
                matchTok state TSemi |> ignore
                e
        SExportDefault expr
    | TStar ->
        // export * from "..."
        advance state |> ignore
        let path = expectFromPath state
        SExport(ExportAllFrom path)
    | TLBrace ->
        // export { foo, bar as baz } [from "..."]
        advance state |> ignore
        let specs = ResizeArray<string * string>()
        while not (check state TRBrace) && not (atEnd state) do
            let local = consumeSpecifierName state
            let exported =
                if matchTok state TAs then consumeSpecifierName state
                else local
            specs.Add((local, exported))
            if not (check state TRBrace) then expect state TComma
        expect state TRBrace
        let specList = List.ofSeq specs
        if peek state = TFrom then
            let path = expectFromPath state
            SExport(ExportFrom(specList, path))
        else
            matchTok state TSemi |> ignore
            SExport(ExportNames specList)
    | TFunction ->
        // export function foo() { ... }
        let decl = parseFunctionDecl state
        SExport(ExportDecl decl)
    | TAsync ->
        // export async function foo() { ... }
        let decl = parseAsyncFunctionDecl state
        SExport(ExportDecl decl)
    | TClass ->
        // export class Foo { ... }
        let decl = parseClassDecl state
        SExport(ExportDecl decl)
    | TVar ->
        let decl = parseVarDecl state
        SExport(ExportDecl decl)
    | TLet ->
        let decl = parseLetDecl state
        SExport(ExportDecl decl)
    | TConst ->
        let decl = parseConstDecl state
        SExport(ExportDecl decl)
    | _ -> failwith "Unexpected token after 'export'"

/// Parse function expression or declaration for export default context
and private parseFunctionExprOrDecl state : Expr =
    let fnStart = state.Pos
    expect state TFunction
    if matchTok state TStar then
        let name = tryConsumeIdent state
        let (parameters, defaultStmts) = parseParametersWithDefaults state
        let body = parseBlock state |> withFunctionSpan state fnStart
        EGeneratorFunction(name, parameters, defaultStmts @ body)
    else
        let name = tryConsumeIdent state
        let (parameters, defaultStmts) = parseParametersWithDefaults state
        let body = parseBlock state |> withFunctionSpan state fnStart
        EFunction(name, parameters, defaultStmts @ body)

// ============================================================================
// Statement parsing
// ============================================================================

and private parseBlock state =
    bracketed state TLBrace TRBrace (fun state ->
        manyUntil state TRBrace (fun state -> parseStmt state)
    )

and private parseStmt state : Stmt =
    match peek state with
    | TVar -> parseVarDecl state
    | TLet -> parseLetDecl state
    | TConst -> parseConstDecl state
    | TFunction -> parseFunctionDecl state
    | TAsync -> parseAsyncFunctionDecl state
    | TImport when checkAt state 1 TLParen || checkAt state 1 TDot ->
        // Dynamic import and module metadata are expression statements.
        let expr = parseExpr state
        matchTok state TSemi |> ignore
        SExpr expr
    | TImport -> parseImport state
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
        SBreak label
    | TContinue ->
        advance state |> ignore
        let label = match peek state with TIdent n -> advance state |> ignore; Some n | _ -> None
        matchTok state TSemi |> ignore
        SContinue label
    | TLBrace -> SBlock (parseBlock state)
    | TSemi -> advance state |> ignore; SEmpty
    | TIdent "with" when state.Pos + 1 < state.Tokens.Length && state.Tokens.[state.Pos + 1].Token = TLParen ->
        advance state |> ignore  // consume 'with'
        expect state TLParen
        let expr = parseExpr state
        expect state TRParen
        let body = parseBlock state
        SWith(expr, body)
    | TIdent _ when state.Pos + 1 < state.Tokens.Length && state.Tokens.[state.Pos + 1].Token = TColon ->
        // Labeled statement: label: stmt
        let label = match advance state with TIdent n -> n | _ -> failwith "unreachable"
        expect state TColon
        let inner = parseStmt state
        SLabel(label, inner)
    | _ ->
        let expr = parseExpr state
        matchTok state TSemi |> ignore
        SExpr expr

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
and private desugarDestructRecursive state (makeDecl: string -> Expr -> Stmt) (tmpExpr: Expr) (stmts: ResizeArray<Stmt>) : int option =
    match peek state with
    | TLBracket ->
        // Array destructuring pattern: [a, b, c] or [a, [b, c]] or [a = 1, ...rest]
        expect state TLBracket
        let mutable idx = 0
        let mutable hasRest = false
        while not (check state TRBracket) && not (atEnd state) do
            if check state TDotDotDot then
                // Rest element: ...rest
                advance state |> ignore
                match advance state with
                | TIdent restName ->
                    // var rest = arrayRest(tmp, N)
                    stmts.Add(makeDecl restName (intrinsicCall ArrayRest [tmpExpr; ENumber(float idx)]))
                    hasRest <- true
                | _ -> failwith "Expected identifier after '...' in destructuring"
                // rest must be last element
                if not (check state TRBracket) then failwith "Rest element must be last"
            elif check state TComma then
                // hole: skip
                idx <- idx + 1
            elif check state TLBracket || check state TLBrace then
                // Nested destructuring, possibly with default: [[a, b] = [1, 2]]
                ParserThreadState.DestructTmpCounter <- ParserThreadState.DestructTmpCounter + 1
                let nestedTmp = syntheticName "destructTmp" ParserThreadState.DestructTmpCounter
                let accessExpr = EIndex(tmpExpr, ENumber(float idx))
                let insertIdx = stmts.Count
                let nestedArity = desugarDestructRecursive state makeDecl (EVar nestedTmp) stmts
                let initExpr =
                    if check state TAssign then
                        advance state |> ignore
                        let defaultExpr = parseAssignment state
                        ETernary(EBinary(StrictNe, accessExpr, EUndefined), accessExpr, defaultExpr)
                    else
                        accessExpr
                let initExpr =
                    match nestedArity with
                    | Some count -> iterTakeExpr initExpr count
                    | None -> initExpr
                stmts.Insert(insertIdx, SSyntheticDecl(nestedTmp, initExpr))
                idx <- idx + 1
            else
                match advance state with
                | TIdent name ->
                    let accessExpr = EIndex(tmpExpr, ENumber(float idx))
                    if check state TAssign then
                        // Default value: a = defaultExpr
                        advance state |> ignore
                        let defaultExpr = parseAssignment state
                        for s in emitDefault makeDecl name accessExpr defaultExpr do
                            stmts.Add(s)
                    else
                        stmts.Add(makeDecl name accessExpr)
                    idx <- idx + 1
                | _ -> failwith "Expected identifier in destructuring pattern"
            if not (check state TRBracket) then expect state TComma
        expect state TRBracket
        Some (if hasRest then -1 else idx)

    | TLBrace ->
        // Object destructuring pattern: { x, y } or { x: a, y: b } or { x = 5 } or { x: {y} } or { x, ...rest }
        expect state TLBrace
        let extractedKeys = ResizeArray<string>()
        while not (check state TRBrace) && not (atEnd state) do
            if check state TDotDotDot then
                // Rest element: ...rest = copy of tmp's own enumerable properties; delete rest.key1; ...
                advance state |> ignore
                match advance state with
                | TIdent restName ->
                    stmts.Add(makeDecl restName (copyPropertiesExpr (EObject []) tmpExpr))
                    // Delete already-extracted keys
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
                            // Nested: { prop: [a, b] } or { prop: {y} } or { prop: {y} = default }
                            ParserThreadState.DestructTmpCounter <- ParserThreadState.DestructTmpCounter + 1
                            let nestedTmp = syntheticName "destructTmp" ParserThreadState.DestructTmpCounter
                            let accessExpr = EProperty(tmpExpr, name)
                            let insertIdx = stmts.Count  // position before nested stmts
                            let nestedArity = desugarDestructRecursive state makeDecl (EVar nestedTmp) stmts
                            // Check for default value: { prop: {y} = defaultExpr }
                            let initExpr =
                                if check state TAssign then
                                    advance state |> ignore
                                    let defaultExpr = parseAssignment state
                                    ETernary(EBinary(StrictNe, accessExpr, EUndefined), accessExpr, defaultExpr)
                                else
                                    accessExpr
                            let initExpr =
                                match nestedArity with
                                | Some count -> iterTakeExpr initExpr count
                                | None -> initExpr
                            stmts.Insert(insertIdx, SSyntheticDecl(nestedTmp, initExpr))
                        else
                            match tryConsumeIdent state with
                            | Some varName ->
                                let accessExpr = EProperty(tmpExpr, name)
                                if check state TAssign then
                                    advance state |> ignore
                                    let defaultExpr = parseAssignment state
                                    for s in emitDefault makeDecl varName accessExpr defaultExpr do
                                        stmts.Add(s)
                                else
                                    stmts.Add(makeDecl varName accessExpr)
                            | None -> failwithf "Expected identifier after ':' in destructuring, got %A" (peek state)
                    elif check state TAssign then
                        // { prop = defaultExpr } shorthand with default
                        advance state |> ignore
                        let defaultExpr = parseAssignment state
                        let accessExpr = EProperty(tmpExpr, name)
                        for s in emitDefault makeDecl name accessExpr defaultExpr do
                            stmts.Add(s)
                    else
                        // { prop } shorthand
                        stmts.Add(makeDecl name (EProperty(tmpExpr, name)))
                | None when peek state = TLBracket ->
                    // Computed key: { [expr]: varName }
                    advance state |> ignore  // consume [
                    let keyExpr = parseAssignment state
                    expect state TRBracket
                    expect state TColon
                    match advance state with
                    | TIdent varName ->
                        let accessExpr = EIndex(tmpExpr, keyExpr)
                        if check state TAssign then
                            advance state |> ignore
                            let defaultExpr = parseAssignment state
                            for s in emitDefault makeDecl varName accessExpr defaultExpr do
                                stmts.Add(s)
                        else
                            stmts.Add(makeDecl varName accessExpr)
                    | _ -> failwith "Expected identifier after ':' in computed destructuring"
                | None -> failwithf "Expected property name in destructuring pattern, got %A" (peek state)
            if not (check state TRBrace) then expect state TComma
        expect state TRBrace
        None

    | _ -> failwith "Expected destructuring pattern"

/// Desugar destructuring into multiple var/let/const declarations
/// makeDecl: function to create a declaration statement from (name, initExpr)
and private desugarDestructuring state (makeDecl: string -> Expr -> Stmt) : Stmt =
    ParserThreadState.DestructTmpCounter <- ParserThreadState.DestructTmpCounter + 1
    let tmpName = syntheticName "destructTmp" ParserThreadState.DestructTmpCounter
    let stmts = ResizeArray<Stmt>()
    // Parse the pattern (consumes [ ] or { })
    let patternStart = peek state
    let arity = desugarDestructRecursive state makeDecl (EVar tmpName) stmts
    expect state TAssign
    let initExpr = parseAssignment state
    let initExpr =
        match arity with
        | Some count -> iterTakeExpr initExpr count
        | None -> initExpr
    let tmpDecl = SSyntheticDecl(tmpName, initExpr)
    SSeq(tmpDecl :: List.ofSeq stmts)

and private parseVarDecl state =
    expect state TVar
    let decls = ResizeArray<Stmt>()
    let parseOneVarDeclarator () =
        if peek state = TLBracket || peek state = TLBrace then
            let destruct = desugarDestructuring state (fun name expr -> SVar(name, Some expr))
            decls.Add(destruct)
        else
            match tryConsumeIdent state with
            | Some name ->
                let init = optional state TAssign (fun () -> parseAssignment state)
                decls.Add(SVar(name, init))
            | None ->
                let info = state.Tokens.[state.Pos]
                failwithf "parseVarDecl: expected variable name, got %A at line %d col %d" info.Token info.Line info.Column
    parseOneVarDeclarator ()
    while matchTok state TComma do
        parseOneVarDeclarator ()
    matchTok state TSemi |> ignore
    match List.ofSeq decls with
    | [single] -> single
    | many -> SBlock(many)

and private parseLetDecl state =
    expect state TLet
    let decls = ResizeArray<Stmt>()
    let parseOneLetDeclarator () =
        if peek state = TLBracket || peek state = TLBrace then
            let destruct = desugarDestructuring state (fun name expr -> SLet(name, Some expr))
            decls.Add(destruct)
        else
            match tryConsumeIdent state with
            | Some name ->
                let init = optional state TAssign (fun () -> parseAssignment state)
                decls.Add(SLet(name, init))
            | None ->
                let info = state.Tokens.[state.Pos]
                failwithf "parseLetDecl: expected variable name, got %A at line %d col %d" info.Token info.Line info.Column
    parseOneLetDeclarator ()
    while matchTok state TComma do
        parseOneLetDeclarator ()
    matchTok state TSemi |> ignore
    match List.ofSeq decls with
    | [single] -> single
    | many -> SSeq(many)

and private parseConstDecl state =
    expect state TConst
    let decls = ResizeArray<Stmt>()
    let parseOneConstDeclarator () =
        if peek state = TLBracket || peek state = TLBrace then
            let destruct = desugarDestructuring state (fun name expr -> SConst(name, expr))
            decls.Add(destruct)
        else
            match tryConsumeIdent state with
            | Some name ->
                expect state TAssign  // const must have initializer
                let init = parseAssignment state
                decls.Add(SConst(name, init))
            | _ ->
                let info = state.Tokens.[state.Pos]
                failwithf "parseConstDecl: expected variable name, got %A at line %d col %d" info.Token info.Line info.Column
    parseOneConstDeclarator ()
    while matchTok state TComma do
        parseOneConstDeclarator ()
    matchTok state TSemi |> ignore
    match List.ofSeq decls with
    | [single] -> single
    | many -> SSeq(many)

/// Rewrite function when `arguments` is used: replace named params with rest param,
/// alias named params from the rest array. Returns (newParams, newBody).
and private injectArguments (parameters: string list) (body: Stmt list) : string list * Stmt list =
    let usesArguments =
        not (List.exists (fun p -> p = "arguments" || p = "...arguments") parameters)
        && List.exists stmtUsesArguments body
    if usesArguments then
        let cleanParams = parameters |> List.map (fun p -> if p.StartsWith("...") then p.Substring(3) else p)
        // Alias named params: var a = arguments[0]; var b = arguments[1]; ...
        let aliases =
            cleanParams |> List.mapi (fun i p ->
                SVar(p, Some (EIndex(EVar "arguments", ENumber(float i)))))
        (["...arguments"], afterDirectives aliases body)
    else (parameters, body)

and private parseFunctionDecl state =
    let fnStart = state.Pos
    expect state TFunction
    // Check for generator: function* name() { ... }
    if matchTok state TStar then
        match tryConsumeIdent state with
        | Some name ->
            let (parameters, defaultStmts) = parseParametersWithDefaults state
            let body = parseBlock state |> withFunctionSpan state fnStart
            SGeneratorFunction(name, parameters, defaultStmts @ body)
        | None -> failwith "Expected generator function name"
    else
        match tryConsumeIdent state with
        | Some name ->
            let (parameters, defaultStmts) = parseParametersWithDefaults state
            let body = parseBlock state |> withFunctionSpan state fnStart
            let (parameters', body') = injectArguments parameters (defaultStmts @ body)
            SFunction(name, parameters', body')
        | None ->
            let info = state.Tokens.[state.Pos]
            failwithf "Expected function name but got %A at line %d col %d" info.Token info.Line info.Column

and private parseAsyncFunctionDecl state =
    let fnStart = state.Pos
    expect state TAsync
    expect state TFunction
    match tryConsumeIdent state with
    | Some name ->
        let (parameters, defaultStmts) = parseParametersWithDefaults state
        let body = parseBlock state |> withFunctionSpan state fnStart
        let (parameters', body') = injectArguments parameters (defaultStmts @ body)
        SAsyncFunction(name, parameters', body')
    | None -> failwith "Expected function name"

and private parseIf state =
    expect state TIf
    let cond = bracketed state TLParen TRParen parseExpr
    let thenBranch = parseStmt state
    let elseBranch = optional state TElse (fun () -> parseStmt state)
    SIf(cond, thenBranch, elseBranch)

and private parseWhile state =
    expect state TWhile
    let cond = bracketed state TLParen TRParen parseExpr
    let body = parseStmt state
    SWhile(cond, body)

and private parseDoWhile state =
    expect state TDo
    let body = parseStmt state
    expect state TWhile
    let cond = bracketed state TLParen TRParen parseExpr
    matchTok state TSemi |> ignore
    SDoWhile(body, cond)

and private parseSwitch state =
    expect state TSwitch
    let expr = bracketed state TLParen TRParen parseExpr
    expect state TLBrace
    let cases = parseSwitchCases state
    expect state TRBrace
    SSwitch(expr, cases)

and private parseSwitchCases state =
    let cases = ResizeArray<SwitchCase>()
    let mutable keepGoing = true
    while keepGoing do
        match peek state with
        | TRBrace -> keepGoing <- false
        | TCase ->
            advance state |> ignore
            let test = parseExpr state
            expect state TColon
            let body = parseCaseBody state
            cases.Add({ Test = Some test; Body = body })
        | TDefault ->
            advance state |> ignore
            expect state TColon
            let body = parseCaseBody state
            cases.Add({ Test = None; Body = body })
        | _ -> failwith "Expected case or default in switch"
    Seq.toList cases

and private parseCaseBody state =
    let stmts = ResizeArray<Stmt>()
    let mutable keepGoing = true
    while keepGoing do
        match peek state with
        | TCase | TDefault | TRBrace -> keepGoing <- false
        | _ -> stmts.Add(parseStmt state)
    Seq.toList stmts

and private parseFor state =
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
        let finishClassicFor (firstDecl: Stmt) =
            let init =
                if peek state = TComma then
                    // Multi-var: for (var i=0, j=10; ...)
                    let decls = ResizeArray<Stmt>()
                    decls.Add(firstDecl)
                    while matchTok state TComma do
                        match peek state with
                        | TLBracket
                        | TLBrace ->
                            // Support mixed declaration lists like:
                            // for (var a = 0, {b} = obj; ...; ...)
                            let destruct = desugarDestructuring state makeDestructDecl
                            decls.Add(destruct)
                        | _ ->
                            match tryConsumeIdent state with
                            | Some n2 ->
                                let init2 = optional state TAssign (fun () -> parseAssignment state)
                                decls.Add(makeDecl n2 init2)
                            | _ ->
                                let info = state.Tokens.[state.Pos]
                                failwithf "parseFor(decl-list): expected variable name, got %A at line %d col %d" info.Token info.Line info.Column
                    SSeq(List.ofSeq decls)
                else
                    firstDecl
            expect state TSemi
            let cond = if check state TSemi then None else Some (parseExpr state)
            expect state TSemi
            let incr = if check state TRParen then None else Some (parseExpr state)
            expect state TRParen
            let body = parseStmt state
            SFor(Some init, cond, incr, body)
        match peek state with
        | (TLBracket | TLBrace) when patternHasInitializer ->
            finishClassicFor (desugarDestructuring state makeDestructDecl)
        | TLBracket | TLBrace ->
            // Destructuring in for-of: for (const [a, b] of arr) or for (const {x, y} of arr)
            ParserThreadState.ForOfTmpCounter <- ParserThreadState.ForOfTmpCounter + 1
            let n = ParserThreadState.ForOfTmpCounter
            let valueTmp = syntheticName "forOfValueTmp" n
            // Always use SVar for loop-internal destructuring temps (re-declared each iteration)
            let makeDecl nm expr = SVar(nm, Some expr)
            let stmts = ResizeArray<Stmt>()
            let arity = desugarDestructRecursive state makeDecl (EVar valueTmp) stmts
            // An array pattern takes its elements through the iteration protocol.
            arity |> Option.iter (fun count -> stmts.Insert(0, SVar(valueTmp, Some (iterTakeExpr (EVar valueTmp) count))))
            expect state TOf
            let iterable = parseExpr state
            expect state TRParen
            let body = parseStmt state
            // A for-of over the iterable itself (lazy, closing); each value is bound
            // to the temp and destructured at the top of the body.
            SForOf(ForVar valueTmp, iterable, SBlock (List.ofSeq stmts @ [body]))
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
                let obj = parseExpr state
                expect state TRParen
                let body = parseStmt state
                SForIn(varDecl, obj, body)
            | TOf ->
                advance state |> ignore
                let iterable = parseExpr state
                expect state TRParen
                let body = parseStmt state
                let varDeclOf =
                    match declKind with
                    | TVar -> ForVar name
                    | TLet -> ForLet name
                    | TConst -> ForConst name
                    | _ -> failwith "unreachable"
                SForOf(varDeclOf, iterable, body)
            | _ ->
                // Regular for: for (var x = ...; ...; ...) or multi-var for (var i=0, j=10; ...)
                let initExpr = optional state TAssign (fun () -> parseAssignment state)
                finishClassicFor (makeDecl name initExpr)
        | None ->
            let info = state.Tokens.[state.Pos]
            failwithf "parseFor(first-decl): expected variable name, got %A at line %d col %d" info.Token info.Line info.Column
    | TSemi ->
        // for (; cond; incr)
        advance state |> ignore
        let cond = if check state TSemi then None else Some (parseExpr state)
        expect state TSemi
        let incr = if check state TRParen then None else Some (parseExpr state)
        expect state TRParen
        let body = parseStmt state
        SFor(None, cond, incr, body)
    | TIdent _ ->
        // Could be: for (x in obj), for (x of iterable), or for (expr; cond; incr)
        // Peek ahead: if ident followed by 'in' or 'of', treat as for-in/for-of
        let savedPos = state.Pos
        match advance state with
        | TIdent name when peek state = TIn ->
            // for (x in obj) — existing variable, no declaration
            advance state |> ignore  // consume 'in'
            let obj = parseExpr state
            expect state TRParen
            let body = parseStmt state
            SForIn(ForExisting name, obj, body)
        | TIdent name when peek state = TOf ->
            // for (x of iterable) — existing variable, no declaration
            advance state |> ignore  // consume 'of'
            let iterable = parseExpr state
            expect state TRParen
            let body = parseStmt state
            SForOf(ForExisting name, iterable, body)
        | _ ->
            // Not for-in/for-of — restore position and parse as regular for loop
            state.Pos <- savedPos
            let initExpr = parseExpr state
            expect state TSemi
            let cond = if check state TSemi then None else Some (parseExpr state)
            expect state TSemi
            let incr = if check state TRParen then None else Some (parseExpr state)
            expect state TRParen
            let body = parseStmt state
            SFor(Some (SExpr initExpr), cond, incr, body)
    | _ ->
        // for (expr; cond; incr) — expression doesn't start with an identifier
        let initExpr = parseExpr state
        expect state TSemi
        let cond = if check state TSemi then None else Some (parseExpr state)
        expect state TSemi
        let incr = if check state TRParen then None else Some (parseExpr state)
        expect state TRParen
        let body = parseStmt state
        SFor(Some (SExpr initExpr), cond, incr, body)

and private parseReturn state =
    expect state TReturn
    let value =
        if check state TSemi || check state TRBrace || atEnd state then None
        else Some (parseExpr state)
    matchTok state TSemi |> ignore
    SReturn value

and private parseThrow state =
    expect state TThrow
    let value = parseExpr state
    matchTok state TSemi |> ignore
    SThrow value

and private parseTryCatch state =
    expect state TTry
    let tryBody = parseBlock state
    let exnVar, catchBody =
        if peek state = TCatch then
            advance state |> ignore
            // Optional catch binding: catch { ... } without (e)
            // A destructured catch parameter - catch ({message}) / catch ([a, b]) - binds
            // the exception to a synthetic name and destructures it at the top of the block.
            let patternStmts = ResizeArray<Stmt>()
            let ev =
                if peek state = TLBrace then
                    "unusedErrTmp"
                else
                    bracketed state TLParen TRParen (fun state ->
                        if peek state = TLBrace || peek state = TLBracket then
                            ParserThreadState.DestructTmpCounter <- ParserThreadState.DestructTmpCounter + 1
                            let syntheticName = syntheticName "catchParamTmp" ParserThreadState.DestructTmpCounter
                            let makeDecl name expr = SLet(name, Some expr)
                            let stmts = ResizeArray<Stmt>()
                            let arity = desugarDestructRecursive state makeDecl (EVar syntheticName) stmts
                            arity |> Option.iter (fun count ->
                                patternStmts.Add(SExpr(EAssign(EVar syntheticName, iterTakeExpr (EVar syntheticName) count))))
                            for s in stmts do patternStmts.Add(s)
                            syntheticName
                        else
                        match advance state with
                        | TIdent name -> name
                        | _ -> failwith "Expected exception variable name"
                    )
            ev, (List.ofSeq patternStmts @ parseBlock state)
        else
            "", []  // empty string = no catch clause at all
    let finallyBody =
        if matchTok state TFinally then
            Some (parseBlock state)
        else
            None
    STry(tryBody, exnVar, catchBody, finallyBody)

/// Parse class declaration and desugar to constructor function + method assignments
/// class Foo { constructor(x) { this.x = x; } getX() { return this.x; } }
/// becomes:
/// function Foo(x) { this.x = x; this.getX = function() { return this.x; }; }
and private parseClassExpr state =
    // class expression: class [Name] { ... } → (function() { class [Name] { ... }; return [Name]; })()
    expect state TClass
    let className =
        match peek state with
        | TIdent _ -> match advance state with TIdent n -> n | _ -> ""
        | _ ->
            ParserThreadState.DestructTmpCounter <- ParserThreadState.DestructTmpCounter + 1
            "classExprTmp" + string ParserThreadState.DestructTmpCounter
    let body = parseClassBody state className
    // Wrap in IIFE that declares the class and returns the constructor
    let stmts =
        match body with
        | SBlock ss
        | SSeq ss -> ss
        | s -> [s]
    ECall(EFunction(None, [], stmts @ [SReturn(Some (EVar className))]), [])

and private parseClassDecl state =
    expect state TClass
    let className =
        match advance state with
        | TIdent name -> name
        | _ -> failwith "Expected class name"
    parseClassBody state className

and private parseClassBody state className =
    // The class text starts at the `class` keyword, consumed just before (optionally
    // followed by the name).
    let classStart =
        if state.Pos >= 1 && state.Tokens.[state.Pos - 1].Token = TClass then state.Pos - 1
        elif state.Pos >= 2 && state.Tokens.[state.Pos - 2].Token = TClass then state.Pos - 2
        else -1
    // Optional: extends ParentClass
    let parentClass =
        if matchTok state TExtends then
            Some (parseAssignment state)
        else None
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
            let keyExpr = parseAssignment state
            expect state TRBracket
            let (parameters, defaultStmts) = parseParametersWithDefaults state
            let body = parseBlock state |> withFunctionSpan state memberStart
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
            let value =
                if matchTok state TAssign then
                    let expr = parseExpr state
                    ignore (matchTok state TSemi) // optional semicolon
                    expr
                else
                    ignore (matchTok state TSemi) // optional semicolon
                    EUndefined
            match privateSymId with
            | Some id ->
                privateInstanceFields <- privateInstanceFields @ [(id, value)]
            | None ->
                if isStatic then
                    staticFields <- staticFields @ [(actualName, value)]
                else
                    instanceFields <- instanceFields @ [(actualName, value)]
        else
            let (parameters, defaultStmts) = parseParametersWithDefaults state
            let body = parseBlock state |> withFunctionSpan state memberStart
            let (parameters', body') = injectArguments parameters (defaultStmts @ body)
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

    // Build method assignment statements to append to constructor body.
    // Rewrite `this` references in methods to use `selfRef` captured from constructor scope.
    // this.methodName = function(params) { /* body with this -> selfRef */ }
    let rec rewriteThisExpr (selfVar: string) (expr: Expr) : Expr =
        match expr with
        | EThis -> EVar selfVar
        | EBinary(op, l, r) -> EBinary(op, rewriteThisExpr selfVar l, rewriteThisExpr selfVar r)
        | EUnary(op, e) -> EUnary(op, rewriteThisExpr selfVar e)
        | EProperty(obj, prop) -> EProperty(rewriteThisExpr selfVar obj, prop)
        | EIndex(obj, idx) -> EIndex(rewriteThisExpr selfVar obj, rewriteThisExpr selfVar idx)
        | ECall(fn, args) -> ECall(rewriteThisExpr selfVar fn, List.map (rewriteThisExpr selfVar) args)
        | ENew(ctor, args) -> ENew(rewriteThisExpr selfVar ctor, List.map (rewriteThisExpr selfVar) args)
        | EObject props -> EObject(props |> List.map (fun (k, v) ->
            let k' = match k with PropExpr e -> PropExpr(rewriteThisExpr selfVar e) | _ -> k
            (k', rewriteThisExpr selfVar v)))
        | EArray elems -> EArray(List.map (rewriteThisExpr selfVar) elems)
        | EAssign(lhs, rhs) -> EAssign(rewriteThisExpr selfVar lhs, rewriteThisExpr selfVar rhs)
        | ECompoundAssign(op, lhs, rhs) -> ECompoundAssign(op, rewriteThisExpr selfVar lhs, rewriteThisExpr selfVar rhs)
        | ETernary(c, t, e) -> ETernary(rewriteThisExpr selfVar c, rewriteThisExpr selfVar t, rewriteThisExpr selfVar e)
        | ETemplateLiteral(parts, exprs) -> ETemplateLiteral(parts, List.map (rewriteThisExpr selfVar) exprs)
        | ESpread e -> ESpread(rewriteThisExpr selfVar e)
        | EAwait e -> EAwait(rewriteThisExpr selfVar e)
        | EArrowFunction(parms, body) -> EArrowFunction(parms, List.map (rewriteThisStmt selfVar) body)  // Arrow inherits this
        | EAsyncArrowFunction(parms, body) -> EAsyncArrowFunction(parms, List.map (rewriteThisStmt selfVar) body)  // so does an async arrow
        | EFunction _ | EAsyncFunction _ -> expr  // Don't recurse into nested functions
        | EBuiltinCall(name, args) -> EBuiltinCall(name, List.map (rewriteThisExpr selfVar) args)
        | _ -> expr

    and rewriteThisStmt selfVar stmt =
        match stmt with
        | SExpr e -> SExpr(rewriteThisExpr selfVar e)
        | SVar(n, Some e) -> SVar(n, Some(rewriteThisExpr selfVar e))
        | SLet(n, Some e) -> SLet(n, Some(rewriteThisExpr selfVar e))
        | SConst(n, e) -> SConst(n, rewriteThisExpr selfVar e)
        | SSyntheticDecl(n, e) -> SSyntheticDecl(n, rewriteThisExpr selfVar e)
        | SIf(c, t, e) -> SIf(rewriteThisExpr selfVar c, rewriteThisStmt selfVar t, Option.map (rewriteThisStmt selfVar) e)
        | SReturn(Some e) -> SReturn(Some(rewriteThisExpr selfVar e))
        | SWhile(c, b) -> SWhile(rewriteThisExpr selfVar c, rewriteThisStmt selfVar b)
        | SBlock stmts -> SBlock(List.map (rewriteThisStmt selfVar) stmts)
        | SSeq stmts -> SSeq(List.map (rewriteThisStmt selfVar) stmts)
        | SFor(init, cond, incr, body) ->
            SFor(Option.map (rewriteThisStmt selfVar) init, Option.map (rewriteThisExpr selfVar) cond, Option.map (rewriteThisExpr selfVar) incr, rewriteThisStmt selfVar body)
        | _ -> stmt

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
            let rec rewriteSuperExpr expr =
                match expr with
                | ECall(EVar "super", args) ->
                    // Evaluates to `this`, as SuperCall does.
                    EComma
                        [ callWithThis superConstructor EThis (List.map rewriteSuperExpr args)
                          EAssign(EVar superCalledFlag, EBool true)
                          EThis ]
                | ECall(EProperty(EVar "super", method), args) ->
                    callWithThis (EProperty(superHome, method)) EThis (List.map rewriteSuperExpr args)
                | ECall(EIndex(EVar "super", key), args) ->
                    callWithThis (EIndex(superHome, rewriteSuperExpr key)) EThis (List.map rewriteSuperExpr args)
                | EProperty(EVar "super", prop) ->
                    EProperty(superHome, prop)
                | EIndex(EVar "super", key) ->
                    EIndex(superHome, rewriteSuperExpr key)
                | ENew(ctor, args) -> ENew(rewriteSuperExpr ctor, List.map rewriteSuperExpr args)
                | EBinary(op, l, r) -> EBinary(op, rewriteSuperExpr l, rewriteSuperExpr r)
                | EUnary(op, e) -> EUnary(op, rewriteSuperExpr e)
                | EProperty(obj, prop) -> EProperty(rewriteSuperExpr obj, prop)
                | EIndex(obj, idx) -> EIndex(rewriteSuperExpr obj, rewriteSuperExpr idx)
                | ECall(fn, args) -> ECall(rewriteSuperExpr fn, List.map rewriteSuperExpr args)
                | EObject props ->
                    EObject(props |> List.map (fun (k, v) ->
                        let k' = match k with PropExpr e -> PropExpr(rewriteSuperExpr e) | other -> other
                        (k', rewriteSuperExpr v)))
                | EArray elems -> EArray(List.map rewriteSuperExpr elems)
                | EAssign(lhs, rhs) -> EAssign(rewriteSuperExpr lhs, rewriteSuperExpr rhs)
                | ECompoundAssign(op, lhs, rhs) -> ECompoundAssign(op, rewriteSuperExpr lhs, rewriteSuperExpr rhs)
                | ETernary(c, t, e) -> ETernary(rewriteSuperExpr c, rewriteSuperExpr t, rewriteSuperExpr e)
                | EArrowFunction(parms, body) -> EArrowFunction(parms, List.map rewriteSuperStmt body)
                | EAsyncArrowFunction(parms, body) -> EAsyncArrowFunction(parms, List.map rewriteSuperStmt body)
                | EAwait e -> EAwait(rewriteSuperExpr e)
                | EYield e -> EYield(rewriteSuperExpr e)
                | EYieldStar e -> EYieldStar(rewriteSuperExpr e)
                | ETemplateLiteral(parts, exprs) -> ETemplateLiteral(parts, List.map rewriteSuperExpr exprs)
                | ESpread e -> ESpread(rewriteSuperExpr e)
                | EComma exprs -> EComma(List.map rewriteSuperExpr exprs)
                | EBuiltinCall(name, args) -> EBuiltinCall(name, List.map rewriteSuperExpr args)
                | _ -> expr
            and rewriteSuperStmt stmt =
                match stmt with
                | SExpr e -> SExpr(rewriteSuperExpr e)
                | SVar(n, Some e) -> SVar(n, Some(rewriteSuperExpr e))
                | SLet(n, Some e) -> SLet(n, Some(rewriteSuperExpr e))
                | SConst(n, e) -> SConst(n, rewriteSuperExpr e)
                | SSyntheticDecl(n, e) -> SSyntheticDecl(n, rewriteSuperExpr e)
                | SIf(c, t, e) -> SIf(rewriteSuperExpr c, rewriteSuperStmt t, Option.map rewriteSuperStmt e)
                | SWhile(c, b) -> SWhile(rewriteSuperExpr c, rewriteSuperStmt b)
                | SDoWhile(b, c) -> SDoWhile(rewriteSuperStmt b, rewriteSuperExpr c)
                | SFor(init, cond, incr, body) ->
                    SFor(Option.map rewriteSuperStmt init, Option.map rewriteSuperExpr cond, Option.map rewriteSuperExpr incr, rewriteSuperStmt body)
                | SForIn(v, obj, body) -> SForIn(v, rewriteSuperExpr obj, rewriteSuperStmt body)
                | SForOf(v, iter, body) -> SForOf(v, rewriteSuperExpr iter, rewriteSuperStmt body)
                | SReturn(Some e) -> SReturn(Some(rewriteSuperExpr e))
                | SThrow e -> SThrow(rewriteSuperExpr e)
                | SLabel(lbl, s) -> SLabel(lbl, rewriteSuperStmt s)
                | SBlock stmts -> SBlock(List.map rewriteSuperStmt stmts)
                | SSeq stmts -> SSeq(List.map rewriteSuperStmt stmts)
                | STry(tryBody, exnVar, catchBody, finallyBody) ->
                    STry(List.map rewriteSuperStmt tryBody, exnVar, List.map rewriteSuperStmt catchBody, Option.map (List.map rewriteSuperStmt) finallyBody)
                | SSwitch(e, cases) ->
                    SSwitch(rewriteSuperExpr e, cases |> List.map (fun c ->
                        { Test = Option.map rewriteSuperExpr c.Test; Body = List.map rewriteSuperStmt c.Body }))
                | SWith(e, body) -> SWith(rewriteSuperExpr e, List.map rewriteSuperStmt body)
                | _ -> stmt
            List.map rewriteSuperStmt body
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
    | [single] -> single
    | _ -> SSeq(allStmts)

let private parseSource moduleUrl (input: string) : Program =
    resetParserState ()
    let profile = System.Environment.GetEnvironmentVariable("JS_PARSER_PROFILE") = "1"
    let start = if profile then Stopwatch.GetTimestamp() else 0L
    let tokens = Lexer.tokenizeArray input
    let tokenizeDone = if profile then Stopwatch.GetTimestamp() else 0L
    let state = createWithInputArray tokens input
    state.ModuleUrl <- moduleUrl
    let program = manyUntil state TEof (fun state -> parseStmt state)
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
