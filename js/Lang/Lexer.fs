/// JavaScript lexer/tokenizer
module Js.Lang.Lexer

open System
open System.Text

/// Token types
type Token =
    // Literals
    | TNumber of float
    | TBigInt of string
    | TString of string
    | TIdent of string
    // Keywords
    | TVar | TLet | TConst | TFunction | TReturn | TIf | TElse | TWhile | TFor | TDo
    | TIn | TOf  // for-in, for-of
    | TTrue | TFalse | TNull | TUndefined | TNew | TThis | TTypeOf | TVoid
    | TBreak | TContinue | TThrow | TTry | TCatch
    | TSwitch | TCase | TDefault | TFinally
    | TAsync | TAwait  // async/await
    | TYield  // generators
    | TClass | TExtends | TSuper | TStatic  // classes
    | TPrivateIdent of string  // #privateField
    | TInstanceOf | TDelete  // instanceof, delete
    | TImport | TExport | TFrom | TAs  // ES modules
    // Operators
    | TPlus | TMinus | TStar | TSlash | TPercent
    | TLt | TGt | TLe | TGe | TEq | TNe | TStrictEq | TStrictNe
    | TAnd | TOr | TNot
    | TBitAnd | TBitOr | TBitXor | TBitNot | TLeftShift | TRightShift | TUnsignedRightShift
    | TStarStar  // **
    | TAssign
    // Compound assignment
    | TPlusAssign | TMinusAssign | TStarAssign | TSlashAssign | TPercentAssign
    | TBitAndAssign | TBitOrAssign | TBitXorAssign | TLeftShiftAssign | TRightShiftAssign
    | TStarStarAssign | TUnsignedRightShiftAssign  // **=, >>>=
    | TAndAssign | TOrAssign | TQuestionQuestionAssign  // &&=, ||=, ??=
    // Increment/Decrement
    | TPlusPlus | TMinusMinus
    // Punctuation
    | TLParen | TRParen | TLBrace | TRBrace | TLBracket | TRBracket
    | TComma | TColon | TSemi | TDot | TDotDotDot | TQuestion | TQuestionDot | TQuestionQuestion | TArrow
    // Template literals: `hello ${expr} world`
    // Head = "hello " (before first ${), Tail = " world" (after last }), Middle = between
    // NoSub = no interpolation at all (e.g., `hello`)
    | TTemplateHead of string * string    // `hello ${  -> cooked "hello ", raw "hello "
    | TTemplateMiddle of string * string  // } middle ${ -> cooked, raw
    | TTemplateTail of string * string    // } world`  -> cooked, raw
    | TTemplateNoSub of string * string   // `hello`   -> cooked, raw
    // Regex literal
    | TRegex of string * string  // /pattern/flags
    // End of file
    | TEof

/// Token with position info
[<Struct>]
type TokenInfo = {
    Token: Token
    Line: int
    Column: int
    /// UTF-16 index of the token's first character in the input, and the index just
    /// past its last one (function source spans for Function.prototype.toString).
    Offset: int
    EndOffset: int
}

[<Struct>]
type IdentCacheEntry = {
    mutable Hash: int
    mutable Name: string
    mutable Tok: Token
}

/// Lexer state
type LexerState = {
    Input: string
    Limit: int
    mutable Pos: int
    mutable Line: int
    mutable Column: int
    /// Stack of template brace depths. When non-empty, we're inside template interpolations.
    /// Each entry tracks the brace nesting depth for that template level.
    TemplateBraceDepth: System.Collections.Generic.Stack<int>
    mutable IdentCache: IdentCacheEntry[]
}

let private createRange input start finish =
    { Input = input; Limit = finish; Pos = start; Line = 1; Column = 1
      TemplateBraceDepth = System.Collections.Generic.Stack<int>()
      IdentCache = null }

/// Create lexer state
let create (input: string) = createRange input 0 input.Length

/// Check if at end
let private atEnd state =
    state.Pos >= state.Limit

/// Peek current character
let private peek state =
    if atEnd state then '\000'
    else state.Input.[state.Pos]

/// Peek next character
let private peekNext state =
    if state.Pos + 1 >= state.Limit then '\000'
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
    let input = state.Input
    let limit = state.Limit
    let mutable p = state.Pos
    let mutable line = state.Line
    let mutable col = state.Column
    let mutable cont = true
    while cont && p < limit do
        let c = input.[p]
        if c = ' ' || c = '\t' || c = '\r' || c = '\011' || c = '\012' then
            p <- p + 1
            col <- col + 1
        elif c = '\n' then
            p <- p + 1
            line <- line + 1
            col <- 1
        elif c = '/' then
            if p + 1 < limit then
                let c2 = input.[p + 1]
                if c2 = '/' then
                    p <- p + 2
                    col <- col + 2
                    while p < limit && (let ch = input.[p] in ch <> '\n' && ch <> '\r' && ch <> '\u2028' && ch <> '\u2029') do
                        p <- p + 1
                        col <- col + 1
                elif c2 = '*' then
                    p <- p + 2
                    col <- col + 2
                    while p < limit && not (input.[p] = '*' && p + 1 < limit && input.[p + 1] = '/') do
                        let ch = input.[p]
                        p <- p + 1
                        if ch = '\n' then
                            line <- line + 1
                            col <- 1
                        else
                            col <- col + 1
                    if p + 1 < limit then
                        p <- p + 2
                        col <- col + 2
                    elif p < limit then
                        p <- p + 1
                        col <- col + 1
                else
                    cont <- false
            else
                cont <- false
        elif int c > 127 then
            if c = '\u2028' || c = '\u2029' then
                p <- p + 1
                line <- line + 1
                col <- 1
            elif c = '\uFEFF' || Globalization.CharUnicodeInfo.GetUnicodeCategory c = Globalization.UnicodeCategory.SpaceSeparator then
                p <- p + 1
                col <- col + 1
            else
                cont <- false
        else
            cont <- false
    state.Pos <- p
    state.Line <- line
    state.Column <- col

/// Check if character is digit
let private isDigit c = c >= '0' && c <= '9'

/// ID_Start of a code point above U+007F: the letter categories (Lu, Ll, Lt, Lm, Lo) and
/// letter numbers (Nl), plus Other_ID_Start, minus Pattern_Syntax (U+2E2F).
let private isIdStartCodePoint (cp: int) =
    match cp with
    | 0x1885 | 0x1886 | 0x2118 | 0x212E | 0x309B | 0x309C -> true
    | 0x2E2F -> false
    | _ ->
        match Globalization.CharUnicodeInfo.GetUnicodeCategory cp with
        | Globalization.UnicodeCategory.UppercaseLetter
        | Globalization.UnicodeCategory.LowercaseLetter
        | Globalization.UnicodeCategory.TitlecaseLetter
        | Globalization.UnicodeCategory.ModifierLetter
        | Globalization.UnicodeCategory.OtherLetter
        | Globalization.UnicodeCategory.LetterNumber -> true
        // A code point this runtime's Unicode tables do not assign yet (they lag the
        // standard: Unicode 17 letters), except the noncharacters.
        | Globalization.UnicodeCategory.OtherNotAssigned ->
            not ((cp >= 0xFDD0 && cp <= 0xFDEF) || (cp &&& 0xFFFE) = 0xFFFE)
        | _ -> false

/// ID_Continue of a code point above U+007F, and ZWNJ / ZWJ (IdentifierPartChar): ID_Start,
/// the marks (Mn, Mc), decimal digits (Nd), connector punctuation (Pc), Other_ID_Continue.
let private isIdPartCodePoint (cp: int) =
    isIdStartCodePoint cp ||
    match cp with
    | 0x200C | 0x200D | 0x00B7 | 0x0387 | 0x19DA | 0x30FB | 0xFF65 -> true
    | _ when cp >= 0x1369 && cp <= 0x1371 -> true
    | _ ->
        match Globalization.CharUnicodeInfo.GetUnicodeCategory cp with
        | Globalization.UnicodeCategory.NonSpacingMark
        | Globalization.UnicodeCategory.SpacingCombiningMark
        | Globalization.UnicodeCategory.DecimalDigitNumber
        | Globalization.UnicodeCategory.ConnectorPunctuation -> true
        | _ -> false

let private isAsciiIdentStart c =
    (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') || c = '_' || c = '$'

/// IdentifierStartChar / IdentifierPartChar of a code point.
let private isIdStart (cp: int) =
    if cp < 128 then isAsciiIdentStart (char cp) else isIdStartCodePoint cp
let private isIdPart (cp: int) =
    if cp < 128 then isAsciiIdentStart (char cp) || isDigit (char cp) else isIdPartCodePoint cp

/// The code point at the lexer position (a surrogate pair as one) and its UTF-16 length.
let private codePointAt state =
    let c = state.Input.[state.Pos]
    if Char.IsHighSurrogate c && state.Pos + 1 < state.Limit && Char.IsLowSurrogate state.Input.[state.Pos + 1] then
        struct (Char.ConvertToUtf32(c, state.Input.[state.Pos + 1]), 2)
    else struct (int c, 1)

/// Check if character is identifier start
let private isIdentStart c = isIdStart (int c)

/// Check if character is identifier part
let private isIdentPart c = isIdPart (int c)

/// Check if character is hex digit
let private isHexDigit c =
    (c >= '0' && c <= '9') || (c >= 'a' && c <= 'f') || (c >= 'A' && c <= 'F')

/// Parse a hex digit character to its value (0-15), or -1 if not hex
let private hexVal (c: char) =
    if c >= '0' && c <= '9' then int c - int '0'
    elif c >= 'a' && c <= 'f' then int c - int 'a' + 10
    elif c >= 'A' && c <= 'F' then int c - int 'A' + 10
    else -1

/// Digits of a radix, with numeric separators: a `_` only between two digits (`1_000`,
/// not `1__0`, `_1`, `1_` or `0x_1`). Returns whether a separator occurred.
let private readDigits state (isRadixDigit: char -> bool) =
    let mutable separated = false
    let mutable go = true
    while go do
        let c = peek state
        if isRadixDigit c then advance state |> ignore
        elif c = '_' && not (atEnd state) then
            if not (state.Pos > 0 && isRadixDigit state.Input.[state.Pos - 1] && isRadixDigit (peekNext state)) then
                failwith "Invalid numeric separator"
            separated <- true
            advance state |> ignore
        else go <- false
    separated

/// Digits, then at most one '.' and its fraction digits. A second '.' is not part of the
/// literal: `1..toString` is the number `1.` followed by a member access.
let private readDecimalDigits state =
    let mutable separated = readDigits state isDigit
    if peek state = '.' then
        advance state |> ignore
        if peek state = '_' then failwith "Invalid numeric separator"
        separated <- readDigits state isDigit || separated
    separated

let private readExponent state =
    if peek state = 'e' || peek state = 'E' then
        advance state |> ignore
        if peek state = '+' || peek state = '-' then advance state |> ignore
        readDigits state isDigit
    else false

let private isOctalDigit c = c >= '0' && c <= '7'
let private isBinaryDigit c = c = '0' || c = '1'

/// Read a number without building an intermediate string character by character.
let private readNumber state =
    let start = state.Pos
    let finish number =
        if peek state <> 'n' then TNumber number
        else
            let digits = state.Input.Substring(start, state.Pos - start).Replace("_", "")
            let prefixed = digits.Length >= 2 && digits.[0] = '0' && "xXoObB".Contains(digits.[1])
            if (prefixed && digits.Length = 2)
               || (not prefixed && ((digits.Length > 1 && digits.[0] = '0') || not (Seq.forall isDigit digits))) then
                failwithf "Invalid BigInt literal: %sn" digits
            advance state |> ignore
            if isIdentPart (peek state) then failwith "Invalid character after BigInt literal"
            TBigInt digits
    let decimal () =
        let separatedDigits = readDecimalDigits state
        let separatedExponent = readExponent state
        let parsed =
            if separatedDigits || separatedExponent then
                Double.TryParse(state.Input.Substring(start, state.Pos - start).Replace("_", ""),
                                Globalization.NumberStyles.Float, Globalization.CultureInfo.InvariantCulture)
            else Double.TryParse(state.Input.AsSpan(start, state.Pos - start))
        match parsed with
        | true, n -> finish n
        | false, _ ->
            failwithf "Invalid number: %s" (state.Input.Substring(start, state.Pos - start))
    /// A prefixed integer (`0x`, `0o`, `0b`): its digits after the prefix, separators allowed.
    let radixInteger (radix: float) (isRadixDigit: char -> bool) =
        advance state |> ignore  // the prefix letter
        let digitsStart = state.Pos
        readDigits state isRadixDigit |> ignore
        let mutable value = 0.0
        for i = digitsStart to state.Pos - 1 do
            let c = state.Input.[i]
            if c <> '_' then value <- value * radix + float (hexVal c)
        finish value
    if peek state = '0' then
        advance state |> ignore
        if peek state = 'x' || peek state = 'X' then radixInteger 16.0 isHexDigit
        elif peek state = 'o' || peek state = 'O' then radixInteger 8.0 isOctalDigit
        elif peek state = 'b' || peek state = 'B' then radixInteger 2.0 isBinaryDigit
        elif peek state = '_' then failwith "Invalid numeric separator after a leading 0"
        else decimal ()
    else decimal ()

/// Read exactly n hex digits from the input and return the value
let private readHexDigits state n =
    let mutable value = 0
    for _ = 1 to n do
        if atEnd state then failwith "Unexpected end of hex escape"
        let c = advance state
        let d = hexVal c
        if d < 0 then failwithf "Invalid hex digit: %c" c
        value <- value * 16 + d
    value

/// Append a Unicode code point to a StringBuilder, using surrogate pairs if needed
let private appendCodePoint (sb: StringBuilder) (cp: int) =
    if cp <= 0xFFFF then
        sb.Append(char cp) |> ignore
    else
        // Surrogate pair for code points > U+FFFF
        let cp' = cp - 0x10000
        let hi = 0xD800 + (cp' >>> 10)
        let lo = 0xDC00 + (cp' &&& 0x3FF)
        sb.Append(char hi) |> ignore
        sb.Append(char lo) |> ignore

/// Process a unicode/hex escape after the backslash character
let private processEscape state (sb: StringBuilder) (escaped: char) =
    match escaped with
    | 'n' -> sb.Append('\n') |> ignore
    | 'r' -> sb.Append('\r') |> ignore
    | 't' -> sb.Append('\t') |> ignore
    | 'v' -> sb.Append('\011') |> ignore
    | 'f' -> sb.Append('\012') |> ignore
    | 'b' -> sb.Append('\b') |> ignore
    | '0' -> sb.Append('\000') |> ignore
    | '\\' -> sb.Append('\\') |> ignore
    | '"' -> sb.Append('"') |> ignore
    | '\'' -> sb.Append('\'') |> ignore
    | '`' -> sb.Append('`') |> ignore
    | '$' -> sb.Append('$') |> ignore
    | 'x' ->
        // \xHH - 2 hex digits
        let value = readHexDigits state 2
        sb.Append(char value) |> ignore
    | 'u' ->
        if not (atEnd state) && peek state = '{' then
            // \u{XXXXX} - variable length hex
            advance state |> ignore  // consume '{'
            let mutable value = 0
            let mutable digits = 0
            while not (atEnd state) && peek state <> '}' do
                let c = advance state
                let d = hexVal c
                if d < 0 then failwithf "Invalid hex digit in unicode escape: %c" c
                value <- value * 16 + d
                digits <- digits + 1
            if atEnd state then failwith "Unterminated unicode escape"
            if digits = 0 then failwith "Empty unicode escape"
            advance state |> ignore  // consume '}'
            appendCodePoint sb value
        else
            // \uXXXX - exactly 4 hex digits
            let value = readHexDigits state 4
            sb.Append(char value) |> ignore
    | _ -> sb.Append(escaped) |> ignore

/// Read a string
let private readString state (quote: char) =
    advance state |> ignore  // Opening quote
    let contentStart = state.Pos
    let input = state.Input
    let limit = state.Limit
    let mutable p = contentStart
    let mutable line = state.Line
    let mutable col = state.Column
    let mutable hasEscape = false
    let mutable scanning = true
    while scanning && p < limit do
        let c = input.[p]
        if c = quote then
            scanning <- false
        elif c = '\\' then
            hasEscape <- true
            scanning <- false
        else
            if c = '\n' then
                line <- line + 1
                col <- 1
            else
                col <- col + 1
            p <- p + 1
    if not hasEscape then
        if p >= limit then
            failwith "Unterminated string"
        let s = input.Substring(contentStart, p - contentStart)
        state.Pos <- p + 1
        state.Line <- line
        state.Column <- col + 1
        TString s
    else
        let sb = StringBuilder(p - contentStart + 16)
        sb.Append(input, contentStart, p - contentStart) |> ignore
        state.Pos <- p
        state.Line <- line
        state.Column <- col
        while not (atEnd state) && peek state <> quote do
            let c = advance state
            if c = '\\' && not (atEnd state) then
                let escaped = advance state
                processEscape state sb escaped
            else
                sb.Append(c) |> ignore
        if atEnd state then
            failwith "Unterminated string"
        advance state |> ignore  // Closing quote
        TString (sb.ToString())

/// Read a template literal segment (after ` or after })
/// Returns either TTemplateNoSub, TTemplateHead, TTemplateMiddle, or TTemplateTail
let private readTemplateSegment state (isHead: bool) =
    let contentStart = state.Pos
    let input = state.Input
    let limit = state.Limit
    let mutable p = contentStart
    let mutable line = state.Line
    let mutable col = state.Column
    let mutable foundInterp = false
    let mutable hasEscape = false
    let mutable scanning = true
    while scanning && p < limit do
        let c = input.[p]
        if c = '`' then
            scanning <- false
        elif c = '$' && p + 1 < limit && input.[p + 1] = '{' then
            foundInterp <- true
            scanning <- false
        elif c = '\\' then
            hasEscape <- true
            scanning <- false
        else
            if c = '\n' then
                line <- line + 1
                col <- 1
            else
                col <- col + 1
            p <- p + 1
    if not hasEscape then
        let text = input.Substring(contentStart, p - contentStart)
        if foundInterp then
            state.Pos <- p + 2
            state.Line <- line
            state.Column <- col + 2
            state.TemplateBraceDepth.Push(0)
            if isHead then TTemplateHead(text, text)
            else TTemplateMiddle(text, text)
        else
            if p >= limit then failwith "Unterminated template literal"
            state.Pos <- p + 1
            state.Line <- line
            state.Column <- col + 1
            if isHead then TTemplateNoSub(text, text)
            else TTemplateTail(text, text)
    else
        let sb = StringBuilder(p - contentStart + 16)      // cooked (escape-processed)
        let rawSb = StringBuilder(p - contentStart + 16)   // raw (original source text)
        sb.Append(input, contentStart, p - contentStart) |> ignore
        rawSb.Append(input, contentStart, p - contentStart) |> ignore
        state.Pos <- p
        state.Line <- line
        state.Column <- col
        let mutable foundEscapeInterp = false
        while not (atEnd state) && peek state <> '`' && not foundEscapeInterp do
            let c = peek state
            if c = '$' && peekNext state = '{' then
                advance state |> ignore  // $
                advance state |> ignore  // {
                foundEscapeInterp <- true
            elif c = '\\' then
                advance state |> ignore  // backslash
                rawSb.Append('\\') |> ignore
                if not (atEnd state) then
                    let posBeforeEscape = state.Pos
                    let escaped = advance state
                    processEscape state sb escaped
                    // Capture all consumed chars (escape char + any digits) for raw string
                    rawSb.Append(state.Input, posBeforeEscape, state.Pos - posBeforeEscape) |> ignore
            else
                let ch = advance state
                sb.Append(ch) |> ignore
                rawSb.Append(ch) |> ignore
        let text = sb.ToString()
        let rawText = rawSb.ToString()
        if foundEscapeInterp then
            // Push brace depth tracking for this template interpolation
            state.TemplateBraceDepth.Push(0)
            if isHead then TTemplateHead(text, rawText)
            else TTemplateMiddle(text, rawText)
        else
            // Must end with backtick
            if atEnd state then failwith "Unterminated template literal"
            advance state |> ignore  // consume closing `
            if isHead then TTemplateNoSub(text, rawText)
            else TTemplateTail(text, rawText)

let private identToken ident =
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
    | "void" -> TVoid
    | "break" -> TBreak
    | "continue" -> TContinue
    | "throw" -> TThrow
    | "try" -> TTry
    | "catch" -> TCatch
    | "async" -> TAsync
    | "await" -> TAwait
    | "yield" -> TYield
    | "class" -> TClass
    | "extends" -> TExtends
    | "super" -> TSuper
    | "static" -> TStatic
    | "instanceof" -> TInstanceOf
    | "delete" -> TDelete
    | "import" -> TImport
    | "export" -> TExport
    | "from" -> TFrom
    | "as" -> TAs
    | _ -> TIdent ident

// Immutable one-character tokens recur heavily in minified sources. No
// interning table grows with input, and none of these lexemes is a keyword.
let private asciiIdentifiers = Array.init 128 (fun i -> TIdent(string (char i)))

let private asciiIdentPart =
    Array.init 128 (fun i ->
        let c = char i
        (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') || (c >= '0' && c <= '9') || c = '_' || c = '$')

[<Literal>]
let private identCacheSize = 4096
[<Literal>]
let private identCacheMask = 4095

let private internIdentToken (state: LexerState) (span: ReadOnlySpan<char>) (input: string) (start: int) (len: int) : Token =
    let cache = state.IdentCache
    if isNull cache || len > 32 then
        TIdent (input.Substring(start, len))
    else
        let mutable h = 2166136261u
        for i = 0 to len - 1 do
            h <- (h ^^^ uint32 span.[i]) * 16777619u
        let hash = int h
        let slot0 = hash &&& identCacheMask
        let e0 = cache.[slot0]
        if not (isNull e0.Name) && e0.Hash = hash && span.SequenceEqual(e0.Name.AsSpan()) then
            e0.Tok
        else
            let slot1 = (slot0 + 1) &&& identCacheMask
            let e1 = cache.[slot1]
            if not (isNull e1.Name) && e1.Hash = hash && span.SequenceEqual(e1.Name.AsSpan()) then
                e1.Tok
            else
                let name = input.Substring(start, len)
                let tok = TIdent name
                let targetSlot = if isNull e0.Name || not (isNull e1.Name) then slot0 else slot1
                cache.[targetSlot] <- { Hash = hash; Name = name; Tok = tok }
                tok

let private identTokenSpan (state: LexerState) (span: ReadOnlySpan<char>) (input: string) (start: int) (len: int) : Token =
    let c0 = span.[0]
    match len with
    | 2 ->
        let c1 = span.[1]
        if c0 = 'i' then
            if c1 = 'f' then TIf
            elif c1 = 'n' then TIn
            else internIdentToken state span input start len
        elif c0 = 'o' && c1 = 'f' then TOf
        elif c0 = 'd' && c1 = 'o' then TDo
        elif c0 = 'a' && c1 = 's' then TAs
        else internIdentToken state span input start len
    | 3 ->
        match c0 with
        | 'v' when span.SequenceEqual("var".AsSpan()) -> TVar
        | 'l' when span.SequenceEqual("let".AsSpan()) -> TLet
        | 'f' when span.SequenceEqual("for".AsSpan()) -> TFor
        | 'n' when span.SequenceEqual("new".AsSpan()) -> TNew
        | 't' when span.SequenceEqual("try".AsSpan()) -> TTry
        | _ -> internIdentToken state span input start len
    | 4 ->
        match c0 with
        | 't' ->
            if span.SequenceEqual("this".AsSpan()) then TThis
            elif span.SequenceEqual("true".AsSpan()) then TTrue
            else internIdentToken state span input start len
        | 'e' when span.SequenceEqual("else".AsSpan()) -> TElse
        | 'n' when span.SequenceEqual("null".AsSpan()) -> TNull
        | 'v' when span.SequenceEqual("void".AsSpan()) -> TVoid
        | 'c' when span.SequenceEqual("case".AsSpan()) -> TCase
        | 'f' when span.SequenceEqual("from".AsSpan()) -> TFrom
        | _ -> internIdentToken state span input start len
    | 5 ->
        match c0 with
        | 'c' ->
            if span.SequenceEqual("const".AsSpan()) then TConst
            elif span.SequenceEqual("catch".AsSpan()) then TCatch
            elif span.SequenceEqual("class".AsSpan()) then TClass
            else internIdentToken state span input start len
        | 'a' ->
            if span.SequenceEqual("async".AsSpan()) then TAsync
            elif span.SequenceEqual("await".AsSpan()) then TAwait
            else internIdentToken state span input start len
        | 'w' when span.SequenceEqual("while".AsSpan()) -> TWhile
        | 'f' when span.SequenceEqual("false".AsSpan()) -> TFalse
        | 'b' when span.SequenceEqual("break".AsSpan()) -> TBreak
        | 't' when span.SequenceEqual("throw".AsSpan()) -> TThrow
        | 'y' when span.SequenceEqual("yield".AsSpan()) -> TYield
        | 's' when span.SequenceEqual("super".AsSpan()) -> TSuper
        | _ -> internIdentToken state span input start len
    | 6 ->
        match c0 with
        | 's' ->
            if span.SequenceEqual("switch".AsSpan()) then TSwitch
            elif span.SequenceEqual("static".AsSpan()) then TStatic
            else internIdentToken state span input start len
        | 'r' when span.SequenceEqual("return".AsSpan()) -> TReturn
        | 't' when span.SequenceEqual("typeof".AsSpan()) -> TTypeOf
        | 'd' when span.SequenceEqual("delete".AsSpan()) -> TDelete
        | 'i' when span.SequenceEqual("import".AsSpan()) -> TImport
        | 'e' when span.SequenceEqual("export".AsSpan()) -> TExport
        | _ -> internIdentToken state span input start len
    | 7 ->
        match c0 with
        | 'f' when span.SequenceEqual("finally".AsSpan()) -> TFinally
        | 'd' when span.SequenceEqual("default".AsSpan()) -> TDefault
        | 'e' when span.SequenceEqual("extends".AsSpan()) -> TExtends
        | _ -> internIdentToken state span input start len
    | 8 ->
        match c0 with
        | 'f' when span.SequenceEqual("function".AsSpan()) -> TFunction
        | 'c' when span.SequenceEqual("continue".AsSpan()) -> TContinue
        | _ -> internIdentToken state span input start len
    | 9 ->
        if c0 = 'u' && span.SequenceEqual("undefined".AsSpan()) then TUndefined
        else internIdentToken state span input start len
    | 10 ->
        if c0 = 'i' && span.SequenceEqual("instanceof".AsSpan()) then TInstanceOf
        else internIdentToken state span input start len
    | _ -> internIdentToken state span input start len

/// The IdentifierName characters from the lexer position (the first one is an
/// IdentifierStartChar or a backslash): code points with ID_Start (the first) or
/// ID_Continue, and `\u` escapes of such code points. Returns the decoded name and 0 (no
/// escape), 1 (escapes) or 2 (an escape of a code point that is no identifier character).
let private readIdentifierName state =
    let start = state.Pos
    let mutable sb : StringBuilder = null
    let mutable first = true
    let mutable invalid = false
    let mutable go = true
    while go && not (atEnd state) do
        let c = peek state
        if c = '\\' then
            if peekNext state <> 'u' then go <- false
            else
                if isNull sb then
                    sb <- StringBuilder()
                    sb.Append(state.Input, start, state.Pos - start) |> ignore
                advance state |> ignore  // '\'
                advance state |> ignore  // 'u'
                let value =
                    if not (atEnd state) && peek state = '{' then
                        advance state |> ignore  // '{'
                        let mutable value = 0
                        let mutable digits = 0
                        while not (atEnd state) && peek state <> '}' do
                            let c = advance state
                            let d = hexVal c
                            if d < 0 then failwithf "Invalid hex digit in identifier unicode escape: %c" c
                            value <- min 0x110000 (value * 16 + d)
                            digits <- digits + 1
                        if atEnd state then failwith "Unterminated identifier unicode escape"
                        if digits = 0 then failwith "Empty identifier unicode escape"
                        advance state |> ignore  // '}'
                        value
                    else readHexDigits state 4
                // The lexer does not throw here: a regex body lexed as tokens (a misjudged
                // division context) can hold any escape. The name is marked instead.
                if value > 0x10FFFF || not (if first then isIdStart value else isIdPart value) then invalid <- true
                else appendCodePoint sb value
        else
            let struct (cp, width) = codePointAt state
            if (if first then isIdStart cp else isIdPart cp) then
                // Identifier chars cannot contain a newline, so update position/column directly.
                if not (isNull sb) then sb.Append(state.Input, state.Pos, width) |> ignore
                state.Pos <- state.Pos + width
                state.Column <- state.Column + 1
            else go <- false
        first <- false
    if isNull sb then struct (state.Input.Substring(start, state.Pos - start), 0)
    elif invalid then struct ("\\", 2)
    else struct (sb.ToString(), 1)

/// Read an identifier or keyword
let private readIdent state =
    let start = state.Pos
    let input = state.Input
    let limit = state.Limit
    if start < limit && (let first = input.[start] in int first < 128 && first <> '\\') then
        let first = input.[start]
        let mutable p = start + 1
        while p < limit && (let ch = input.[p] in int ch < 128 && asciiIdentPart.[int ch]) do
            p <- p + 1
        if p < limit && (input.[p] = '\\' || int input.[p] >= 128) then
            let struct (name, escaped) = readIdentifierName state
            if escaped = 0 then
                if state.Pos - start = 1 && int input.[start] < asciiIdentifiers.Length then
                    asciiIdentifiers.[int input.[start]]
                else identToken name
            elif escaped = 2 then TIdent name
            else
                match identToken name with
                | TIdent _ | TLet | TAwait | TYield | TStatic | TUndefined as token -> token
                | TAsync | TOf | TFrom | TAs -> TIdent name
                | _ -> TIdent("\\" + name)
        else
            let len = p - start
            state.Pos <- p
            state.Column <- state.Column + len
            if len = 1 then asciiIdentifiers.[int first]
            else identTokenSpan state (input.AsSpan(start, len)) input start len
    else
    let struct (name, escaped) = readIdentifierName state
    if escaped = 0 then
        if state.Pos - start = 1 && int state.Input.[start] < asciiIdentifiers.Length then
            asciiIdentifiers.[int state.Input.[start]]
        else identToken name
    elif escaped = 2 then TIdent name
    else
        // A reserved word spelled with an escape is neither keyword nor identifier, only an
        // IdentifierName (a property name): TIdent with a leading backslash, which tryIdent
        // rejects and tryIdentifierName strips. `await`, `yield`, `let` and `static` keep
        // their tokens, so the parser's checks of them as identifiers (strict code, async
        // and generator bodies) apply; where one is a keyword the parser tests for escapes
        // (isUnescapedWord). The other contextual words (`async`, `of`, `from`, `as`) are
        // plain identifiers: an escape never spells their keyword use.
        match identToken name with
        | TIdent _ | TLet | TAwait | TYield | TStatic | TUndefined as token -> token
        | TAsync | TOf | TFrom | TAs -> TIdent name
        | _ -> TIdent("\\" + name)

let private nextAfterTrivia state : TokenInfo =
    let line = state.Line
    let column = state.Column
    let offset = state.Pos

    if offset >= state.Limit then
        { Token = TEof; Line = line; Column = column; Offset = offset; EndOffset = offset }
    else
        let input = state.Input
        let c = input.[offset]
        let token =
            if isAsciiIdentStart c then
                readIdent state
            elif isDigit c then
                readNumber state
            else
                match c with
                | '(' -> state.Pos <- offset + 1; state.Column <- column + 1; TLParen
                | ')' -> state.Pos <- offset + 1; state.Column <- column + 1; TRParen
                | '{' ->
                    state.Pos <- offset + 1
                    state.Column <- column + 1
                    // Track brace depth inside template interpolations
                    if state.TemplateBraceDepth.Count > 0 then
                        let d = state.TemplateBraceDepth.Pop()
                        state.TemplateBraceDepth.Push(d + 1)
                    TLBrace
                | '}' ->
                    if state.TemplateBraceDepth.Count > 0 && state.TemplateBraceDepth.Peek() = 0 then
                        // End of template interpolation - continue scanning template
                        state.TemplateBraceDepth.Pop() |> ignore
                        state.Pos <- offset + 1
                        state.Column <- column + 1
                        readTemplateSegment state false
                    else
                        state.Pos <- offset + 1
                        state.Column <- column + 1
                        if state.TemplateBraceDepth.Count > 0 then
                            let d = state.TemplateBraceDepth.Pop()
                            state.TemplateBraceDepth.Push(d - 1)
                        TRBrace
                | '[' -> state.Pos <- offset + 1; state.Column <- column + 1; TLBracket
                | ']' -> state.Pos <- offset + 1; state.Column <- column + 1; TRBracket
                | ',' -> state.Pos <- offset + 1; state.Column <- column + 1; TComma
                | ':' -> state.Pos <- offset + 1; state.Column <- column + 1; TColon
                | ';' -> state.Pos <- offset + 1; state.Column <- column + 1; TSemi
                | '~' -> state.Pos <- offset + 1; state.Column <- column + 1; TBitNot
                | '@' -> state.Pos <- offset + 1; state.Column <- column + 1; TIdent("@")
                | '"' | '\'' -> readString state c
                | '`' -> state.Pos <- offset + 1; state.Column <- column + 1; readTemplateSegment state true
                | '=' ->
                    state.Pos <- offset + 1; state.Column <- column + 1
                    if peek state = '=' then
                        advance state |> ignore
                        if peek state = '=' then
                            advance state |> ignore; TStrictEq
                        else TEq
                    elif peek state = '>' then
                        advance state |> ignore; TArrow
                    else TAssign
                | '.' ->
                    state.Pos <- offset + 1; state.Column <- column + 1
                    if peek state = '.' && peekNext state = '.' then
                        advance state |> ignore; advance state |> ignore; TDotDotDot
                    elif not (atEnd state) && isDigit (peek state) then
                        // .1 style numeric literal
                        let separated = readDigits state isDigit
                        let separated = readExponent state || separated
                        let text = state.Input.Substring(offset, state.Pos - offset)
                        let text = if separated then text.Replace("_", "") else text
                        match Double.TryParse(text, System.Globalization.NumberStyles.Float, System.Globalization.CultureInfo.InvariantCulture) with
                        | true, n -> TNumber n
                        | false, _ -> TNumber 0.0
                    else TDot
                | '+' ->
                    state.Pos <- offset + 1; state.Column <- column + 1
                    if peek state = '+' then
                        advance state |> ignore; TPlusPlus
                    elif peek state = '=' then
                        advance state |> ignore; TPlusAssign
                    else TPlus
                | '-' ->
                    state.Pos <- offset + 1; state.Column <- column + 1
                    if peek state = '-' then
                        advance state |> ignore; TMinusMinus
                    elif peek state = '=' then
                        advance state |> ignore; TMinusAssign
                    else TMinus
                | '*' ->
                    state.Pos <- offset + 1; state.Column <- column + 1
                    if peek state = '*' then
                        advance state |> ignore
                        if peek state = '=' then
                            advance state |> ignore; TStarStarAssign
                        else TStarStar
                    elif peek state = '=' then
                        advance state |> ignore; TStarAssign
                    else TStar
                | '/' ->
                    state.Pos <- offset + 1; state.Column <- column + 1
                    if peek state = '=' then
                        advance state |> ignore; TSlashAssign
                    else TSlash
                | '%' ->
                    state.Pos <- offset + 1; state.Column <- column + 1
                    if peek state = '=' then
                        advance state |> ignore; TPercentAssign
                    else TPercent
                | '^' ->
                    state.Pos <- offset + 1; state.Column <- column + 1
                    if peek state = '=' then
                        advance state |> ignore; TBitXorAssign
                    else TBitXor
                | '<' ->
                    state.Pos <- offset + 1; state.Column <- column + 1
                    if peek state = '<' then
                        advance state |> ignore
                        if peek state = '=' then
                            advance state |> ignore; TLeftShiftAssign
                        else TLeftShift
                    elif peek state = '=' then
                        advance state |> ignore; TLe
                    else TLt
                | '>' ->
                    state.Pos <- offset + 1; state.Column <- column + 1
                    if peek state = '>' then
                        advance state |> ignore
                        if peek state = '>' then
                            advance state |> ignore
                            if peek state = '=' then
                                advance state |> ignore; TUnsignedRightShiftAssign
                            else TUnsignedRightShift
                        elif peek state = '=' then
                            advance state |> ignore; TRightShiftAssign
                        else TRightShift
                    elif peek state = '=' then
                        advance state |> ignore; TGe
                    else TGt
                | '!' ->
                    state.Pos <- offset + 1; state.Column <- column + 1
                    if peek state = '=' then
                        advance state |> ignore
                        if peek state = '=' then
                            advance state |> ignore; TStrictNe
                        else TNe
                    else TNot
                | '&' ->
                    state.Pos <- offset + 1; state.Column <- column + 1
                    if peek state = '&' then
                        advance state |> ignore
                        if peek state = '=' then
                            advance state |> ignore; TAndAssign
                        else TAnd
                    elif peek state = '=' then
                        advance state |> ignore; TBitAndAssign
                    else TBitAnd
                | '|' ->
                    state.Pos <- offset + 1; state.Column <- column + 1
                    if peek state = '|' then
                        advance state |> ignore
                        if peek state = '=' then
                            advance state |> ignore; TOrAssign
                        else TOr
                    elif peek state = '=' then
                        advance state |> ignore; TBitOrAssign
                    else TBitOr
                | '?' ->
                    state.Pos <- offset + 1; state.Column <- column + 1
                    if peek state = '?' then
                        advance state |> ignore
                        if peek state = '=' then
                            advance state |> ignore; TQuestionQuestionAssign
                        else TQuestionQuestion
                    elif peek state = '.' && not (isDigit (peekNext state)) then
                        advance state |> ignore; TQuestionDot
                    else TQuestion
                | '\\' ->
                    if peekNext state = 'u' then
                        readIdent state
                    else
                        // Backslash outside strings: usually inside a regex literal that will be re-lexed.
                        // Consume backslash + next char to avoid crashing the lexer pass.
                        advance state |> ignore
                        if not (atEnd state) then advance state |> ignore
                        TIdent("\\")
                | '#' ->
                    state.Pos <- offset + 1; state.Column <- column + 1
                    // PrivateIdentifier: `#` IdentifierName (`#$x`, `#_x`, `#℘`, `#\u{6F}`).
                    if not (atEnd state) &&
                       (isIdentStart (peek state) || (peek state = '\\' && peekNext state = 'u') ||
                        (int (peek state) > 127 && (let struct (cp, _) = codePointAt state in isIdStart cp))) then
                        let struct (name, escaped) = readIdentifierName state
                        if escaped = 2 then failwith "Invalid escape in private name"
                        TPrivateIdent name
                    else
                        TIdent("#")
                | _ when int c > 127 && (let struct (cp, _) = codePointAt state in isIdStart cp) ->
                    readIdent state
                | _ -> failwithf "Unexpected character: %c at line %d, column %d" c line column

        { Token = token; Line = line; Column = column; Offset = offset; EndOffset = state.Pos }

let nextToken state =
    if state.Pos < state.Limit then
        let c = state.Input.[state.Pos]
        if c <= ' ' || c = '/' || c > '\127' then skipWhitespace state
    nextAfterTrivia state

// A brace in a non-Unicode pattern can be literal. Only a complete
// QuantifierPrefix after a lookbehind is an early error.
let private startsRegexQuantifier state =
    match peek state with
    | '*' | '+' | '?' -> true
    | '{' when isDigit (peekNext state) ->
        let mutable i = state.Pos + 2
        while i < state.Limit && isDigit state.Input.[i] do i <- i + 1
        if i < state.Limit && state.Input.[i] = ',' then
            i <- i + 1
            while i < state.Limit && isDigit state.Input.[i] do i <- i + 1
        i < state.Limit && state.Input.[i] = '}'
    | _ -> false

/// Read regex body from current position (called after '/' was consumed as TSlash).
/// The lexer state Pos is pointing at the character after '/'.
/// Reads pattern until unescaped '/', then reads flag characters.
/// Returns TRegex(pattern, flags).
let readRegexBody (state: LexerState) : Token =
    let sb = StringBuilder()
    let mutable inCharClass = false
    let mutable depth = 0
    let mutable lookbehinds = []
    while not (atEnd state) && (peek state <> '/' || inCharClass) do
        let c = advance state
        if c = '\\' && not (atEnd state) then
            sb.Append(c) |> ignore
            sb.Append(advance state) |> ignore
        elif c = '[' then
            inCharClass <- true
            sb.Append(c) |> ignore
        elif c = ']' then
            inCharClass <- false
            sb.Append(c) |> ignore
        else
            if not inCharClass then
                if c = '(' then
                    depth <- depth + 1
                    if peek state = '?' && peekNext state = '<' && state.Pos + 2 < state.Limit &&
                       (state.Input.[state.Pos + 2] = '=' || state.Input.[state.Pos + 2] = '!') then
                        lookbehinds <- depth :: lookbehinds
                elif c = ')' then
                    match lookbehinds with
                    | d :: rest when d = depth ->
                        if startsRegexQuantifier state then failwith "Invalid quantifier after lookbehind assertion"
                        lookbehinds <- rest
                    | _ -> ()
                    depth <- depth - 1
            sb.Append(c) |> ignore
    if atEnd state then
        failwith "Unterminated regex literal"
    if not lookbehinds.IsEmpty then failwith "Unterminated lookbehind assertion"
    advance state |> ignore  // consume closing '/'
    let pattern = sb.ToString()
    // Read flags
    let flags = StringBuilder()
    while not (atEnd state) && (let c = peek state in c >= 'a' && c <= 'z') do
        flags.Append(advance state) |> ignore
    TRegex(pattern, flags.ToString())

/// Check if previous token means '/' should be division (not regex).
let internal isDivisionContext (prevToken: Token) =
    match prevToken with
    | TIdent _ | TNumber _ | TBigInt _ | TString _ | TTrue | TFalse | TNull | TUndefined | TThis
    | TRParen | TRBracket | TPlusPlus | TMinusMinus
    | TRegex _ | TTemplateNoSub _ | TTemplateTail _ -> true
    | _ -> false

let private tokenizeRange input start finish line column : TokenInfo array =
    let state = { createRange input start finish with Line=line; Column=column }
    let mutable prevToken = TEof  // Start with TEof (not after expression)
    // Positions live inline, not in one managed object per token. Keep only the
    // exact-size result; the growable scratch must not retain lexeme strings.
    let pool = System.Buffers.ArrayPool<TokenInfo>.Shared
    let identPool = System.Buffers.ArrayPool<IdentCacheEntry>.Shared
    let mutable buffer = pool.Rent (max 32 (min 65536 ((finish - start) / 2 + 8)))
    let identCache = identPool.Rent identCacheSize
    state.IdentCache <- identCache
    let mutable count = 0
    let mutable keepGoing = true
    try
        while keepGoing do
            if count = buffer.Length then
                let larger = pool.Rent(count * 2)
                Array.Copy(buffer, larger, count)
                pool.Return(buffer, clearArray = true)
                buffer <- larger
            let tok = nextToken state
            let item =
                match tok.Token with
                | TEof -> keepGoing <- false; tok
                | (TSlash | TSlashAssign) as slash when not (isDivisionContext prevToken) ->
                    if slash = TSlashAssign then state.Pos <- state.Pos - 1
                    { tok with Token = readRegexBody state; EndOffset = state.Pos }
                | _ -> tok
            prevToken <- item.Token
            buffer.[count] <- item
            count <- count + 1
        Array.sub buffer 0 count
    finally
        state.IdentCache <- null
        identPool.Return(identCache, clearArray = true)
        pool.Return(buffer, clearArray = true)

let tokenizeArray (input: string) : TokenInfo array =
    tokenizeRange input 0 input.Length 1 1

let tokenize (input: string) : TokenInfo list =
    tokenizeArray input |> Array.toList
