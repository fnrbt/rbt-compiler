/// JavaScript lexer/tokenizer
module Js.Lang.Lexer

open System
open System.Text

/// Token types
type Token =
    // Literals
    | TNumber of float
    | TString of string
    | TIdent of string
    // Keywords
    | TVar | TLet | TConst | TFunction | TReturn | TIf | TElse | TWhile | TFor | TDo
    | TIn | TOf  // for-in, for-of
    | TTrue | TFalse | TNull | TUndefined | TNew | TThis | TTypeOf
    | TBreak | TContinue | TThrow | TTry | TCatch
    | TSwitch | TCase | TDefault | TFinally
    | TAsync | TAwait  // async/await
    // Operators
    | TPlus | TMinus | TStar | TSlash | TPercent
    | TLt | TGt | TLe | TGe | TEq | TNe | TStrictEq | TStrictNe
    | TAnd | TOr | TNot
    | TBitAnd | TBitOr | TBitXor | TBitNot | TLeftShift | TRightShift
    | TAssign
    // Compound assignment
    | TPlusAssign | TMinusAssign | TStarAssign | TSlashAssign | TPercentAssign
    | TBitAndAssign | TBitOrAssign | TBitXorAssign | TLeftShiftAssign | TRightShiftAssign
    // Increment/Decrement
    | TPlusPlus | TMinusMinus
    // Punctuation
    | TLParen | TRParen | TLBrace | TRBrace | TLBracket | TRBracket
    | TComma | TColon | TSemi | TDot | TQuestion | TArrow
    // End of file
    | TEof

/// Token with position info
type TokenInfo = {
    Token: Token
    Line: int
    Column: int
}

/// Lexer state
type LexerState = {
    Input: string
    mutable Pos: int
    mutable Line: int
    mutable Column: int
}

/// Create lexer state
let create (input: string) =
    { Input = input; Pos = 0; Line = 1; Column = 1 }

/// Check if at end
let private atEnd state =
    state.Pos >= state.Input.Length

/// Peek current character
let private peek state =
    if atEnd state then '\000'
    else state.Input.[state.Pos]

/// Peek next character
let private peekNext state =
    if state.Pos + 1 >= state.Input.Length then '\000'
    else state.Input.[state.Pos + 1]

/// Advance and return current character
let private advance state =
    let c = peek state
    state.Pos <- state.Pos + 1
    if c = '\n' then
        state.Line <- state.Line + 1
        state.Column <- 1
    else
        state.Column <- state.Column + 1
    c

/// Skip whitespace and comments
let private skipWhitespace state =
    let mutable cont = true
    while cont && not (atEnd state) do
        match peek state with
        | ' ' | '\t' | '\r' | '\n' ->
            advance state |> ignore
        | '/' when peekNext state = '/' ->
            // Single-line comment
            advance state |> ignore
            advance state |> ignore
            while not (atEnd state) && peek state <> '\n' do
                advance state |> ignore
        | '/' when peekNext state = '*' ->
            // Multi-line comment
            advance state |> ignore
            advance state |> ignore
            while not (atEnd state) && not (peek state = '*' && peekNext state = '/') do
                advance state |> ignore
            if not (atEnd state) then
                advance state |> ignore  // *
                advance state |> ignore  // /
        | _ -> cont <- false

/// Check if character is digit
let private isDigit c = c >= '0' && c <= '9'

/// Check if character is identifier start
let private isIdentStart c =
    (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') || c = '_' || c = '$'

/// Check if character is identifier part
let private isIdentPart c =
    isIdentStart c || isDigit c

/// Read a number
let private readNumber state =
    let sb = StringBuilder()
    while not (atEnd state) && (isDigit (peek state) || peek state = '.') do
        sb.Append(advance state) |> ignore
    // Handle exponential notation
    if not (atEnd state) && (peek state = 'e' || peek state = 'E') then
        sb.Append(advance state) |> ignore
        if not (atEnd state) && (peek state = '+' || peek state = '-') then
            sb.Append(advance state) |> ignore
        while not (atEnd state) && isDigit (peek state) do
            sb.Append(advance state) |> ignore
    match Double.TryParse(sb.ToString()) with
    | true, n -> TNumber n
    | false, _ -> failwithf "Invalid number: %s" (sb.ToString())

/// Read a string
let private readString state (quote: char) =
    advance state |> ignore  // Opening quote
    let sb = StringBuilder()
    while not (atEnd state) && peek state <> quote do
        let c = advance state
        if c = '\\' && not (atEnd state) then
            let escaped = advance state
            match escaped with
            | 'n' -> sb.Append('\n') |> ignore
            | 'r' -> sb.Append('\r') |> ignore
            | 't' -> sb.Append('\t') |> ignore
            | '\\' -> sb.Append('\\') |> ignore
            | '"' -> sb.Append('"') |> ignore
            | '\'' -> sb.Append('\'') |> ignore
            | _ -> sb.Append(escaped) |> ignore
        else
            sb.Append(c) |> ignore
    if atEnd state then
        failwith "Unterminated string"
    advance state |> ignore  // Closing quote
    TString (sb.ToString())

/// Read an identifier or keyword
let private readIdent state =
    let sb = StringBuilder()
    while not (atEnd state) && isIdentPart (peek state) do
        sb.Append(advance state) |> ignore
    let ident = sb.ToString()
    // Check for keywords
    match ident with
    | "var" -> TVar
    | "let" -> TLet
    | "const" -> TConst
    | "function" -> TFunction
    | "return" -> TReturn
    | "if" -> TIf
    | "else" -> TElse
    | "while" -> TWhile
    | "for" -> TFor
    | "do" -> TDo
    | "in" -> TIn
    | "of" -> TOf
    | "switch" -> TSwitch
    | "case" -> TCase
    | "default" -> TDefault
    | "finally" -> TFinally
    | "true" -> TTrue
    | "false" -> TFalse
    | "null" -> TNull
    | "undefined" -> TUndefined
    | "new" -> TNew
    | "this" -> TThis
    | "typeof" -> TTypeOf
    | "break" -> TBreak
    | "continue" -> TContinue
    | "throw" -> TThrow
    | "try" -> TTry
    | "catch" -> TCatch
    | "async" -> TAsync
    | "await" -> TAwait
    | _ -> TIdent ident

/// Get next token
let nextToken state : TokenInfo =
    skipWhitespace state
    let line = state.Line
    let column = state.Column

    if atEnd state then
        { Token = TEof; Line = line; Column = column }
    else
        let c = peek state
        let token =
            match c with
            | c when isDigit c -> readNumber state
            | c when isIdentStart c -> readIdent state
            | '"' | '\'' -> readString state c
            | '+' ->
                advance state |> ignore
                if peek state = '+' then
                    advance state |> ignore; TPlusPlus
                elif peek state = '=' then
                    advance state |> ignore; TPlusAssign
                else TPlus
            | '-' ->
                advance state |> ignore
                if peek state = '-' then
                    advance state |> ignore; TMinusMinus
                elif peek state = '=' then
                    advance state |> ignore; TMinusAssign
                else TMinus
            | '*' ->
                advance state |> ignore
                if peek state = '=' then
                    advance state |> ignore; TStarAssign
                else TStar
            | '/' ->
                advance state |> ignore
                if peek state = '=' then
                    advance state |> ignore; TSlashAssign
                else TSlash
            | '%' ->
                advance state |> ignore
                if peek state = '=' then
                    advance state |> ignore; TPercentAssign
                else TPercent
            | '~' -> advance state |> ignore; TBitNot
            | '^' ->
                advance state |> ignore
                if peek state = '=' then
                    advance state |> ignore; TBitXorAssign
                else TBitXor
            | '<' ->
                advance state |> ignore
                if peek state = '<' then
                    advance state |> ignore
                    if peek state = '=' then
                        advance state |> ignore; TLeftShiftAssign
                    else TLeftShift
                elif peek state = '=' then
                    advance state |> ignore; TLe
                else TLt
            | '>' ->
                advance state |> ignore
                if peek state = '>' then
                    advance state |> ignore
                    if peek state = '=' then
                        advance state |> ignore; TRightShiftAssign
                    else TRightShift
                elif peek state = '=' then
                    advance state |> ignore; TGe
                else TGt
            | '=' ->
                advance state |> ignore
                if peek state = '=' then
                    advance state |> ignore
                    if peek state = '=' then
                        advance state |> ignore; TStrictEq
                    else TEq
                elif peek state = '>' then
                    advance state |> ignore; TArrow
                else TAssign
            | '!' ->
                advance state |> ignore
                if peek state = '=' then
                    advance state |> ignore
                    if peek state = '=' then
                        advance state |> ignore; TStrictNe
                    else TNe
                else TNot
            | '&' ->
                advance state |> ignore
                if peek state = '&' then
                    advance state |> ignore; TAnd
                elif peek state = '=' then
                    advance state |> ignore; TBitAndAssign
                else TBitAnd
            | '|' ->
                advance state |> ignore
                if peek state = '|' then
                    advance state |> ignore; TOr
                elif peek state = '=' then
                    advance state |> ignore; TBitOrAssign
                else TBitOr
            | '(' -> advance state |> ignore; TLParen
            | ')' -> advance state |> ignore; TRParen
            | '{' -> advance state |> ignore; TLBrace
            | '}' -> advance state |> ignore; TRBrace
            | '[' -> advance state |> ignore; TLBracket
            | ']' -> advance state |> ignore; TRBracket
            | ',' -> advance state |> ignore; TComma
            | ':' -> advance state |> ignore; TColon
            | ';' -> advance state |> ignore; TSemi
            | '.' -> advance state |> ignore; TDot
            | '?' -> advance state |> ignore; TQuestion
            | _ -> failwithf "Unexpected character: %c at line %d, column %d" c line column

        { Token = token; Line = line; Column = column }

/// Tokenize entire input
let tokenize (input: string) : TokenInfo list =
    let state = create input
    let rec loop acc =
        let tok = nextToken state
        if tok.Token = TEof then
            List.rev (tok :: acc)
        else
            loop (tok :: acc)
    loop []
