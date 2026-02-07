/// JavaScript parser (recursive descent with factored patterns)
module Js.Lang.Parser

open Js.Lang.Ast
open Js.Lang.Lexer

type ParserState = {
    Tokens: TokenInfo array
    mutable Pos: int
    /// Tracks static methods: className -> Set<methodName>
    mutable StaticMethods: Map<string, Set<string>>
}

let create (tokens: TokenInfo list) =
    { Tokens = Array.ofList tokens; Pos = 0; StaticMethods = Map.empty }

let mutable private destructTmpCounter = 0
let mutable private forOfTmpCounter = 0

let private atEnd state =
    state.Pos >= state.Tokens.Length || state.Tokens.[state.Pos].Token = TEof

let private peek state =
    if state.Pos >= state.Tokens.Length then TEof
    else state.Tokens.[state.Pos].Token

let private advance state =
    let tok = peek state
    state.Pos <- state.Pos + 1
    tok

let private check state tok = peek state = tok

let private matchTok state tok =
    if check state tok then
        advance state |> ignore
        true
    else false

let private expect state tok =
    if not (matchTok state tok) then
        failwithf "Expected %A but got %A" tok (peek state)

// ============================================================================
// Combinators
// ============================================================================

/// Parse binary operators left-associative (with stop set optimization)
let private binaryOp state parseOperand tokOpPairs =
    let mutable left = parseOperand state
    let tokens = tokOpPairs |> List.map fst
    while List.exists (check state) tokens do
        let tok = advance state
        let op = tokOpPairs |> List.find (fst >> (=) tok) |> snd
        let right = parseOperand state
        left <- EBinary(op, left, right)
    left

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

let rec private parsePrimary state =
    // Try arrow function first (handles x => and (x) => cases)
    match tryParseArrowFunction state with
    | Some arrowFn -> arrowFn
    | None ->
        match peek state with
        | TNumber n -> advance state |> ignore; ENumber n
        | TString s -> advance state |> ignore; EString s
        | TTrue -> advance state |> ignore; EBool true
        | TFalse -> advance state |> ignore; EBool false
        | TNull -> advance state |> ignore; ENull
        | TUndefined -> advance state |> ignore; EUndefined
        | TThis -> advance state |> ignore; EThis
        | TSuper -> advance state |> ignore; EVar "super"
        | TIdent name -> advance state |> ignore; EVar name
        | TTemplateNoSub s -> advance state |> ignore; EString s
        | TTemplateHead _ -> parseTemplateLiteral state
        | TLParen -> bracketed state TLParen TRParen parseExpr
        | TLBrace -> parseObjectLiteral state
        | TLBracket -> parseArrayLiteral state
        | TFunction -> parseFunctionExpr state
        | TNew -> parseNewExpr state
        | TAsync -> parseAsyncFunctionExpr state
        | _ -> failwithf "Unexpected token %A" (peek state)

and private parseTemplateLiteral state =
    // TTemplateHead has already been peeked, consume it
    let headText = match advance state with TTemplateHead s -> s | _ -> failwith "Expected template head"
    let parts = ResizeArray<string>()
    let exprs = ResizeArray<Expr>()
    parts.Add(headText)
    // Parse expression, then expect TTemplateMiddle or TTemplateTail
    let mutable cont = true
    while cont do
        let expr = parseExpr state
        exprs.Add(expr)
        match peek state with
        | TTemplateMiddle s ->
            advance state |> ignore
            parts.Add(s)
        | TTemplateTail s ->
            advance state |> ignore
            parts.Add(s)
            cont <- false
        | _ -> failwith "Expected template continuation"
    ETemplateLiteral(List.ofSeq parts, List.ofSeq exprs)

and private parseObjectLiteral state =
    bracketed state TLBrace TRBrace (fun state ->
        sepByUntil state TRBrace TComma (fun state ->
            if peek state = TLBracket then
                // Computed property name: { [expr]: value }
                advance state |> ignore  // consume [
                let keyExpr = parseAssignment state
                expect state TRBracket
                expect state TColon
                (PropExpr keyExpr, parseAssignment state)
            else
                let name =
                    match peek state with
                    | TIdent n | TString n -> advance state |> ignore; n
                    | TNumber n -> advance state |> ignore; string n
                    | _ -> failwith "Expected property name"
                if peek state = TColon then
                    // Regular: { x: expr }
                    advance state |> ignore
                    (PropName name, parseAssignment state)
                elif peek state = TLParen then
                    // Method shorthand: { foo() { ... } } -> { foo: function() { ... } }
                    let (parameters, defaultStmts) = parseParametersWithDefaults state
                    let body = parseBlock state
                    (PropName name, EFunction(None, parameters, defaultStmts @ body))
                else
                    // Property shorthand: { x } means { x: x }
                    (PropName name, EVar name)
        )
    ) |> EObject

and private parseArrayLiteral state =
    bracketed state TLBracket TRBracket (fun state ->
        sepByUntil state TRBracket TComma (fun state ->
            if matchTok state TDotDotDot then
                ESpread(parseAssignment state)
            else
                parseAssignment state)
    ) |> EArray

and private parseFunctionExpr state =
    expect state TFunction
    let name = optional state (TIdent "_") (fun () ->
        match advance state with TIdent n -> n | _ -> failwith "unreachable"
    )
    let (parameters, defaultStmts) = parseParametersWithDefaults state
    let body = parseBlock state
    EFunction(name, parameters, defaultStmts @ body)

and private parseAsyncFunctionExpr state =
    expect state TAsync
    expect state TFunction
    let name = optional state (TIdent "_") (fun () ->
        match advance state with TIdent n -> n | _ -> failwith "unreachable"
    )
    let (parameters, defaultStmts) = parseParametersWithDefaults state
    let body = parseBlock state
    EAsyncFunction(name, parameters, defaultStmts @ body)

/// Try to parse arrow function: (params) => body or ident => body
and private tryParseArrowFunction state =
    let startPos = state.Pos
    match peek state with
    | TIdent name ->
        // Single param arrow: x => body
        advance state |> ignore
        if peek state = TArrow then
            advance state |> ignore
            let body = parseArrowBody state
            Some (EFunction(None, [name], body))
        else
            // Not an arrow function, restore position
            state.Pos <- startPos
            None
    | TLParen ->
        // Try (params) => body, with optional default values
        advance state |> ignore  // consume (
        let mutable params = []
        let mutable defaults: (string * Expr) list = []
        let mutable valid = true
        while valid && peek state <> TRParen do
            match peek state with
            | TIdent name ->
                advance state |> ignore
                params <- params @ [name]
                // Check for default value: = expr
                if peek state = TAssign then
                    advance state |> ignore
                    let defaultVal = parseAssignment state
                    defaults <- defaults @ [(name, defaultVal)]
                if peek state = TComma then
                    advance state |> ignore
                elif peek state <> TRParen then
                    valid <- false
            | TRParen -> ()  // empty params or end
            | _ -> valid <- false
        if valid && peek state = TRParen then
            advance state |> ignore  // consume )
            if peek state = TArrow then
                advance state |> ignore
                let defaultStmts =
                    defaults |> List.map (fun (name, defaultVal) ->
                        SIf(EBinary(StrictEq, EVar name, EUndefined),
                            SExpr(EAssign(EVar name, defaultVal)),
                            None))
                let body = parseArrowBody state
                Some (EFunction(None, params, defaultStmts @ body))
            else
                // Not arrow, restore and return None
                state.Pos <- startPos
                None
        else
            state.Pos <- startPos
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
    let ctor = parseCall state
    match ctor with
    | ECall(fn, args) -> ENew(fn, args)
    | _ -> ENew(ctor, [])

and private parseCall state =
    postfix state parsePrimary [
        TLParen, (fun state expr ->
            let args = if check state TRParen then []
                       else sepByUntil state TRParen TComma (fun state ->
                           if peek state = TDotDotDot then
                               advance state |> ignore
                               ESpread(parseAssignment state)
                           else
                               parseAssignment state)
            expect state TRParen
            ECall(expr, args))
        TDot, (fun state expr ->
            match advance state with
            | TIdent prop ->
                // Rewrite ClassName.staticMethod to ClassName$staticMethod
                match expr with
                | EVar className ->
                    match Map.tryFind className state.StaticMethods with
                    | Some methods when Set.contains prop methods ->
                        EVar(className + "$" + prop)
                    | _ -> EProperty(expr, prop)
                | _ -> EProperty(expr, prop)
            | _ -> failwith "Expected property name after '.'")
        TQuestionDot, (fun state expr ->
            match advance state with
            | TIdent prop ->
                // a?.b desugars to: (a === null || a === undefined) ? undefined : a.b
                let nullCheck = EBinary(StrictEq, expr, ENull)
                let undefCheck = EBinary(StrictEq, expr, EUndefined)
                let isNullish = EBinary(Or, nullCheck, undefCheck)
                ETernary(isNullish, EUndefined, EProperty(expr, prop))
            | _ -> failwith "Expected property name after '?.'")
        TLBracket, (fun state expr ->
            let index = parseExpr state
            expect state TRBracket
            EIndex(expr, index))
    ]

and private parseUnary state =
    match peek state with
    | TMinus -> advance state |> ignore; EUnary(Neg, parseUnary state)
    | TNot -> advance state |> ignore; EUnary(Not, parseUnary state)
    | TTypeOf -> advance state |> ignore; EUnary(TypeOf, parseUnary state)
    | TVoid -> advance state |> ignore; EUnary(Void, parseUnary state)
    | TBitNot -> advance state |> ignore; EUnary(BitNot, parseUnary state)
    | TPlusPlus -> advance state |> ignore; EUnary(PreInc, parseUnary state)
    | TMinusMinus -> advance state |> ignore; EUnary(PreDec, parseUnary state)
    | TAwait -> advance state |> ignore; EAwait(parseUnary state)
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
and private parseMul state = binaryOp state parseExp [TStar, Mul; TSlash, Div; TPercent, Mod]
and private parseAdd state = binaryOp state parseMul [TPlus, Add; TMinus, Sub]
and private parseBitShift state = binaryOp state parseAdd [TLeftShift, Shl; TRightShift, Shr; TUnsignedRightShift, UShr]
and private parseComparison state = binaryOp state parseBitShift [TLt, Lt; TGt, Gt; TLe, Le; TGe, Ge]
and private parseEquality state = binaryOp state parseComparison [TEq, Eq; TNe, Ne; TStrictEq, StrictEq; TStrictNe, StrictNe]
and private parseBitAnd state = binaryOp state parseEquality [TBitAnd, BitAnd]
and private parseBitXor state = binaryOp state parseBitAnd [TBitXor, BitXor]
and private parseBitOr state = binaryOp state parseBitXor [TBitOr, BitOr]
and private parseAnd state = binaryOp state parseBitOr [TAnd, And]
and private parseOr state = binaryOp state parseAnd [TOr, Or]
and private parseNullCoalesce state = binaryOp state parseOr [TQuestionQuestion, NullCoalesce]

and private parseTernary state =
    let cond = parseNullCoalesce state
    if matchTok state TQuestion then
        let thenExpr = parseAssignment state
        expect state TColon
        let elseExpr = parseAssignment state
        ETernary(cond, thenExpr, elseExpr)
    else cond

and private parseAssignment state =
    let expr = parseTernary state
    if matchTok state TAssign then
        if not (Expr.isLValue expr) then failwith "Invalid assignment target"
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
            if not (Expr.isLValue expr) then failwith "Invalid assignment target"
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
        let mutable exprs = [first]
        while peek state = TComma do
            advance state |> ignore
            // Only treat as comma operator if next token is NOT the start of a statement
            // Parse next assignment expression
            exprs <- exprs @ [parseAssignment state]
        match exprs with
        | [single] -> single
        | many -> EComma(many)
    else first

/// Parse parameter list, returning (names, defaultStmts)
/// Default params are desugared: function f(x = 10) -> f(x) with body prefix: if (x === undefined) x = 10;
/// Rest params are marked with "..." prefix: function f(a, ...rest) -> params = ["a"; "...rest"]
and private parseParametersWithDefaults state : string list * Stmt list =
    bracketed state TLParen TRParen (fun state ->
        if check state TRParen then ([], [])
        else
            let names = ResizeArray<string>()
            let defaults = ResizeArray<Stmt>()
            let items = sepByUntil state TRParen TComma (fun state ->
                if peek state = TDotDotDot then
                    advance state |> ignore  // consume ...
                    match advance state with
                    | TIdent p ->
                        let restName = "..." + p
                        names.Add(restName)
                        restName
                    | _ -> failwith "Expected parameter name after ..."
                else
                    match advance state with
                    | TIdent p ->
                        names.Add(p)
                        if matchTok state TAssign then
                            let defaultExpr = parseAssignment state
                            // if (p === undefined) p = defaultExpr;
                            defaults.Add(SIf(
                                EBinary(StrictEq, EVar p, EUndefined),
                                SExpr(EAssign(EVar p, defaultExpr)),
                                None))
                        p
                    | _ -> failwith "Expected parameter name"
            )
            (items, List.ofSeq defaults)
    )

and private parseParameters state =
    let (names, _) = parseParametersWithDefaults state
    names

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
    | TIf -> parseIf state
    | TWhile -> parseWhile state
    | TDo -> parseDoWhile state
    | TFor -> parseFor state
    | TSwitch -> parseSwitch state
    | TReturn -> parseReturn state
    | TThrow -> parseThrow state
    | TTry -> parseTryCatch state
    | TClass -> parseClassDecl state
    | TBreak -> advance state |> ignore; matchTok state TSemi |> ignore; SBreak
    | TContinue -> advance state |> ignore; matchTok state TSemi |> ignore; SContinue
    | TLBrace -> SBlock (parseBlock state)
    | TSemi -> advance state |> ignore; SEmpty
    | _ ->
        let expr = parseExpr state
        matchTok state TSemi |> ignore
        SExpr expr

/// Parse array destructuring pattern: [a, b, c]
/// Returns list of names (None for holes like [a, , c])
and private parseArrayDestructPattern state : string option list =
    expect state TLBracket
    let names = ResizeArray<string option>()
    while not (check state TRBracket) && not (atEnd state) do
        if check state TComma then
            names.Add(None)  // hole
        else
            match advance state with
            | TIdent name -> names.Add(Some name)
            | _ -> failwith "Expected identifier in destructuring pattern"
        if not (check state TRBracket) then expect state TComma
    expect state TRBracket
    List.ofSeq names

/// Parse object destructuring pattern: { x, y } or { x: a, y: b }
/// Returns list of (propName, varName)
and private parseObjectDestructPattern state : (string * string) list =
    expect state TLBrace
    let bindings = ResizeArray<string * string>()
    while not (check state TRBrace) && not (atEnd state) do
        match advance state with
        | TIdent name ->
            if matchTok state TColon then
                // { prop: varName }
                match advance state with
                | TIdent varName -> bindings.Add((name, varName))
                | _ -> failwith "Expected identifier after ':' in destructuring"
            else
                // { prop } shorthand (prop name = var name)
                bindings.Add((name, name))
        | _ -> failwith "Expected property name in destructuring pattern"
        if not (check state TRBrace) then expect state TComma
    expect state TRBrace
    List.ofSeq bindings

/// Desugar destructuring into multiple var/let/const declarations
/// makeDecl: function to create a declaration statement from (name, initExpr)
and private desugarDestructuring state (makeDecl: string -> Expr -> Stmt) : Stmt =
    destructTmpCounter <- destructTmpCounter + 1
    let tmpName = sprintf "__destruct_%d" destructTmpCounter
    match peek state with
    | TLBracket ->
        let names = parseArrayDestructPattern state
        expect state TAssign
        let initExpr = parseExpr state
        matchTok state TSemi |> ignore
        // Generate: var __tmp = expr; var a = __tmp[0]; var b = __tmp[1]; ...
        let tmpDecl = makeDecl tmpName initExpr
        let bindings =
            names |> List.mapi (fun i nameOpt ->
                match nameOpt with
                | Some name -> Some (makeDecl name (EIndex(EVar tmpName, ENumber(float i))))
                | None -> None
            ) |> List.choose id
        SBlock(tmpDecl :: bindings)
    | TLBrace ->
        let bindings = parseObjectDestructPattern state
        expect state TAssign
        let initExpr = parseExpr state
        matchTok state TSemi |> ignore
        let tmpDecl = makeDecl tmpName initExpr
        let propDecls =
            bindings |> List.map (fun (prop, varName) ->
                makeDecl varName (EProperty(EVar tmpName, prop))
            )
        SBlock(tmpDecl :: propDecls)
    | _ -> failwith "Expected destructuring pattern"

and private parseVarDecl state =
    expect state TVar
    match peek state with
    | TLBracket | TLBrace ->
        desugarDestructuring state (fun name expr -> SVar(name, Some expr))
    | _ ->
        match advance state with
        | TIdent name ->
            let init = optional state TAssign (fun () -> parseExpr state)
            matchTok state TSemi |> ignore
            SVar(name, init)
        | _ -> failwith "Expected variable name"

and private parseLetDecl state =
    expect state TLet
    match peek state with
    | TLBracket | TLBrace ->
        desugarDestructuring state (fun name expr -> SLet(name, Some expr))
    | _ ->
        match advance state with
        | TIdent name ->
            let init = optional state TAssign (fun () -> parseExpr state)
            matchTok state TSemi |> ignore
            SLet(name, init)
        | _ -> failwith "Expected variable name"

and private parseConstDecl state =
    expect state TConst
    match peek state with
    | TLBracket | TLBrace ->
        desugarDestructuring state (fun name expr -> SConst(name, expr))
    | _ ->
        match advance state with
        | TIdent name ->
            expect state TAssign  // const must have initializer
            let init = parseExpr state
            matchTok state TSemi |> ignore
            SConst(name, init)
        | _ -> failwith "Expected variable name"

and private parseFunctionDecl state =
    expect state TFunction
    match advance state with
    | TIdent name ->
        let (parameters, defaultStmts) = parseParametersWithDefaults state
        let body = parseBlock state
        SFunction(name, parameters, defaultStmts @ body)
    | _ -> failwith "Expected function name"

and private parseAsyncFunctionDecl state =
    expect state TAsync
    expect state TFunction
    match advance state with
    | TIdent name ->
        let (parameters, defaultStmts) = parseParametersWithDefaults state
        let body = parseBlock state
        SAsyncFunction(name, parameters, defaultStmts @ body)
    | _ -> failwith "Expected function name"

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
    let cases = parseSwitchCases state []
    expect state TRBrace
    SSwitch(expr, List.rev cases)

and private parseSwitchCases state acc =
    match peek state with
    | TRBrace -> acc
    | TCase ->
        advance state |> ignore
        let test = parseExpr state
        expect state TColon
        let body = parseCaseBody state []
        parseSwitchCases state ({ Test = Some test; Body = List.rev body } :: acc)
    | TDefault ->
        advance state |> ignore
        expect state TColon
        let body = parseCaseBody state []
        parseSwitchCases state ({ Test = None; Body = List.rev body } :: acc)
    | _ -> failwith "Expected case or default in switch"

and private parseCaseBody state acc =
    match peek state with
    | TCase | TDefault | TRBrace -> acc
    | _ ->
        let stmt = parseStmt state
        parseCaseBody state (stmt :: acc)

and private parseFor state =
    expect state TFor
    expect state TLParen

    // Check for for-in or for-of: for (var/let/const x in/of ...)
    match peek state with
    | TVar | TLet | TConst ->
        let declKind = advance state
        match advance state with
        | TIdent name ->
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
                // for-of: for (var x of arr) body
                // Desugar to: for (var __i = 0; __i < arr.length; __i++) { var x = arr[__i]; body }
                advance state |> ignore
                forOfTmpCounter <- forOfTmpCounter + 1
                let idxTmp = sprintf "__forof_idx_%d" forOfTmpCounter
                let iterable = parseExpr state
                expect state TRParen
                let body = parseStmt state
                SFor(
                    Some (SVar(idxTmp, Some (ENumber 0.0))),
                    Some (EBinary(Lt, EVar idxTmp, EProperty(iterable, "length"))),
                    Some (EAssign(EVar idxTmp, EBinary(Add, EVar idxTmp, ENumber 1.0))),
                    SBlock [
                        SVar(name, Some (EIndex(iterable, EVar idxTmp)))
                        body
                    ]
                )
            | _ ->
                // Regular for: for (var x = ...; ...; ...)
                let init =
                    let initExpr = optional state TAssign (fun () -> parseExpr state)
                    match declKind with
                    | TVar -> SVar(name, initExpr)
                    | TLet -> SLet(name, initExpr)
                    | TConst ->
                        match initExpr with
                        | Some e -> SConst(name, e)
                        | None -> failwith "const requires initializer"
                    | _ -> failwith "unreachable"
                expect state TSemi
                let cond = if check state TSemi then None else Some (parseExpr state)
                expect state TSemi
                let incr = if check state TRParen then None else Some (parseExpr state)
                expect state TRParen
                let body = parseStmt state
                SFor(Some init, cond, incr, body)
        | _ -> failwith "Expected variable name"
    | TSemi ->
        // for (; cond; incr)
        advance state |> ignore
        let cond = if check state TSemi then None else Some (parseExpr state)
        expect state TSemi
        let incr = if check state TRParen then None else Some (parseExpr state)
        expect state TRParen
        let body = parseStmt state
        SFor(None, cond, incr, body)
    | _ ->
        // for (expr; cond; incr)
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
        if check state TSemi || atEnd state then None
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
    expect state TCatch
    let exnVar = bracketed state TLParen TRParen (fun state ->
        match advance state with
        | TIdent name -> name
        | _ -> failwith "Expected exception variable name"
    )
    let catchBody = parseBlock state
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
and private parseClassDecl state =
    expect state TClass
    let className =
        match advance state with
        | TIdent name -> name
        | _ -> failwith "Expected class name"

    // Optional: extends ParentClass
    let parentClass =
        if matchTok state TExtends then
            match advance state with
            | TIdent name -> Some name
            | _ -> failwith "Expected parent class name"
        else None

    // Parse class body { ... }
    expect state TLBrace
    let mutable constructorParams = []
    let mutable constructorBody = []
    let mutable methods: (string * string list * Stmt list) list = []
    let mutable staticMethods: (string * string list * Stmt list) list = []

    while not (check state TRBrace) && not (atEnd state) do
        let isStatic = matchTok state TStatic
        let methodName =
            match advance state with
            | TIdent name -> name
            | _ -> failwith "Expected method name in class body"
        let (parameters, defaultStmts) = parseParametersWithDefaults state
        let body = parseBlock state
        if methodName = "constructor" then
            constructorParams <- parameters
            constructorBody <- defaultStmts @ body
        elif isStatic then
            staticMethods <- staticMethods @ [(methodName, parameters, defaultStmts @ body)]
        else
            methods <- methods @ [(methodName, parameters, defaultStmts @ body)]

    expect state TRBrace

    // Build method assignment statements to append to constructor body.
    // Rewrite `this` references in methods to use `__self` captured from constructor scope.
    // this.methodName = function(params) { /* body with this -> __self */ }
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
        | EFunction _ | EAsyncFunction _ -> expr  // Don't recurse into nested functions
        | _ -> expr

    let rec rewriteThisStmt selfVar stmt =
        match stmt with
        | SExpr e -> SExpr(rewriteThisExpr selfVar e)
        | SVar(n, Some e) -> SVar(n, Some(rewriteThisExpr selfVar e))
        | SLet(n, Some e) -> SLet(n, Some(rewriteThisExpr selfVar e))
        | SConst(n, e) -> SConst(n, rewriteThisExpr selfVar e)
        | SIf(c, t, e) -> SIf(rewriteThisExpr selfVar c, rewriteThisStmt selfVar t, Option.map (rewriteThisStmt selfVar) e)
        | SReturn(Some e) -> SReturn(Some(rewriteThisExpr selfVar e))
        | SWhile(c, b) -> SWhile(rewriteThisExpr selfVar c, rewriteThisStmt selfVar b)
        | SBlock stmts -> SBlock(List.map (rewriteThisStmt selfVar) stmts)
        | SFor(init, cond, incr, body) ->
            SFor(Option.map (rewriteThisStmt selfVar) init, Option.map (rewriteThisExpr selfVar) cond, Option.map (rewriteThisExpr selfVar) incr, rewriteThisStmt selfVar body)
        | _ -> stmt

    let selfVar = "__self_" + className
    let needsSelf = methods.Length > 0
    let selfStmt = if needsSelf then [SVar(selfVar, Some EThis)] else []
    let methodStmts =
        methods |> List.map (fun (name, parameters, body) ->
            let rewrittenBody = List.map (rewriteThisStmt selfVar) body
            SExpr(EAssign(
                EProperty(EThis, name),
                EFunction(None, parameters, rewrittenBody)
            ))
        )

    // Handle inheritance: rewrite super() calls and copy parent methods
    let constructorBody' =
        match parentClass with
        | Some parent ->
            // Rewrite super(args) in constructor body to Parent(this, args)
            let rec rewriteSuperExpr expr =
                match expr with
                | ECall(EVar "super", args) ->
                    // super(args) -> Parent(args) — called within child constructor,
                    // the compiler's ThisFunctions mechanism will pass __this automatically
                    ECall(EVar parent, args)
                | EBinary(op, l, r) -> EBinary(op, rewriteSuperExpr l, rewriteSuperExpr r)
                | EUnary(op, e) -> EUnary(op, rewriteSuperExpr e)
                | EProperty(obj, prop) -> EProperty(rewriteSuperExpr obj, prop)
                | EIndex(obj, idx) -> EIndex(rewriteSuperExpr obj, rewriteSuperExpr idx)
                | ECall(fn, args) -> ECall(rewriteSuperExpr fn, List.map rewriteSuperExpr args)
                | EAssign(lhs, rhs) -> EAssign(rewriteSuperExpr lhs, rewriteSuperExpr rhs)
                | ETernary(c, t, e) -> ETernary(rewriteSuperExpr c, rewriteSuperExpr t, rewriteSuperExpr e)
                | _ -> expr
            let rec rewriteSuperStmt stmt =
                match stmt with
                | SExpr e -> SExpr(rewriteSuperExpr e)
                | SVar(n, Some e) -> SVar(n, Some(rewriteSuperExpr e))
                | SLet(n, Some e) -> SLet(n, Some(rewriteSuperExpr e))
                | SConst(n, e) -> SConst(n, rewriteSuperExpr e)
                | SIf(c, t, e) -> SIf(rewriteSuperExpr c, rewriteSuperStmt t, Option.map rewriteSuperStmt e)
                | SReturn(Some e) -> SReturn(Some(rewriteSuperExpr e))
                | SBlock stmts -> SBlock(List.map rewriteSuperStmt stmts)
                | _ -> stmt
            List.map rewriteSuperStmt constructorBody
        | None -> constructorBody

    let fullBody = constructorBody' @ selfStmt @ methodStmts

    // Static methods: emit as standalone functions ClassName$methodName
    // Register for property access rewriting
    if not staticMethods.IsEmpty then
        let methodNames = staticMethods |> List.map (fun (n, _, _) -> n) |> Set.ofList
        state.StaticMethods <- Map.add className methodNames state.StaticMethods
    let staticStmts =
        staticMethods |> List.map (fun (name, parameters, body) ->
            SFunction(className + "$" + name, parameters, body)
        )

    match staticStmts with
    | [] -> SFunction(className, constructorParams, fullBody)
    | _ -> SBlock(SFunction(className, constructorParams, fullBody) :: staticStmts)

let parse (input: string) : Program =
    let tokens = Lexer.tokenize input
    let state = create tokens
    let stmts = manyUntil state TEof (fun state -> parseStmt state)
    stmts
