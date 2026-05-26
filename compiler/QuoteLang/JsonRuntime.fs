/// Production QuoteLang JSON object builder.
///
/// The JSON object, method closures, and properties are created from compiled
/// QuoteLang. Publication to globals belongs in a separate registration layer.
module Js.QuoteLang.JsonRuntime

open Microsoft.FSharp.Quotations
module JsHeap = Js.QuoteLang.JsHeap
module JsObjectDef = Js.QuoteLang.JsObjectDef

type JsonBrand = JsonBrand

type JsonParseResult = {
    Ok: bool
    Parsed: JsHeap.Value
    Next: int64
}

let objectQuotation : Expr<JsHeap.Value> =
    <@
        let rec okResult (value: JsHeap.Value) (next: int64) =
            {
                Ok = true
                Parsed = value
                Next = next
            }

        and errorResult (next: int64) =
            {
                Ok = false
                Parsed = JsHeap.undefined()
                Next = next
            }

        and isWhitespace (code: int64) =
            code = 32L || code = 9L || code = 10L || code = 13L

        and skipWhitespace (source: JsHeap.Value) (len: int64) (pos: int64) =
            let mutable i = pos
            let mutable done_ = false
            while i < len && not done_ do
                let code = JsHeap.stringCharCodeAt source i
                if isWhitespace code then
                    i <- i + 1L
                else
                    done_ <- true
            i

        and isDigit (code: int64) =
            code >= 48L && code <= 57L

        and isOneToNine (code: int64) =
            code >= 49L && code <= 57L

        and hexValue (code: int64) =
            if code >= 48L && code <= 57L then
                code - 48L
            elif code >= 65L && code <= 70L then
                code - 55L
            elif code >= 97L && code <= 102L then
                code - 87L
            else
                -1L

        and appendCodeUnit (text: JsHeap.Value) (code: int64) =
            JsHeap.concat text (JsHeap.stringFromCodeUnit code)

        and appendSlice (text: JsHeap.Value) (source: JsHeap.Value) (start: int64) (finish: int64) =
            if finish > start then
                JsHeap.concat text (JsHeap.stringSlice source start (finish - start))
            else
                text

        and parseString (source: JsHeap.Value) (len: int64) (pos: int64) =
            if pos >= len || JsHeap.stringCharCodeAt source pos <> 34L then
                errorResult pos
            else
                let start = pos + 1L
                let mutable i = start
                let mutable out = JsHeap.stringLiteral ""
                let mutable segmentStart = start
                let mutable sawEscape = false
                let mutable ok = true
                let mutable done_ = false
                while ok && not done_ && i < len do
                    let code = JsHeap.stringCharCodeAt source i
                    if code = 34L then
                        if sawEscape then
                            out <- appendSlice out source segmentStart i
                        done_ <- true
                        i <- i + 1L
                    elif code = 92L then
                        sawEscape <- true
                        out <- appendSlice out source segmentStart i
                        if i + 1L >= len then
                            ok <- false
                        else
                            let esc = JsHeap.stringCharCodeAt source (i + 1L)
                            if esc = 34L then
                                out <- appendCodeUnit out 34L
                                i <- i + 2L
                            elif esc = 92L then
                                out <- appendCodeUnit out 92L
                                i <- i + 2L
                            elif esc = 47L then
                                out <- appendCodeUnit out 47L
                                i <- i + 2L
                            elif esc = 98L then
                                out <- appendCodeUnit out 8L
                                i <- i + 2L
                            elif esc = 102L then
                                out <- appendCodeUnit out 12L
                                i <- i + 2L
                            elif esc = 110L then
                                out <- appendCodeUnit out 10L
                                i <- i + 2L
                            elif esc = 114L then
                                out <- appendCodeUnit out 13L
                                i <- i + 2L
                            elif esc = 116L then
                                out <- appendCodeUnit out 9L
                                i <- i + 2L
                            elif esc = 117L then
                                if i + 5L < len then
                                    let h0 = hexValue (JsHeap.stringCharCodeAt source (i + 2L))
                                    let h1 = hexValue (JsHeap.stringCharCodeAt source (i + 3L))
                                    let h2 = hexValue (JsHeap.stringCharCodeAt source (i + 4L))
                                    let h3 = hexValue (JsHeap.stringCharCodeAt source (i + 5L))
                                    if h0 >= 0L && h1 >= 0L && h2 >= 0L && h3 >= 0L then
                                        let ch = (((h0 * 16L) + h1) * 16L + h2) * 16L + h3
                                        out <- appendCodeUnit out ch
                                        i <- i + 6L
                                    else
                                        ok <- false
                                else
                                    ok <- false
                            else
                                ok <- false
                        segmentStart <- i
                    elif code < 32L then
                        ok <- false
                    else
                        i <- i + 1L
                if ok && done_ then
                    if sawEscape then
                        okResult out i
                    else
                        okResult (JsHeap.stringSlice source start ((i - 1L) - start)) i
                else
                    errorResult i

        and consumeLiteral (source: JsHeap.Value) (len: int64) (pos: int64) (literal: JsHeap.Value) =
            let literalLen = JsHeap.stringLength literal
            if pos + literalLen > len then
                -1L
            else
                let mutable i = 0L
                let mutable ok = true
                while ok && i < literalLen do
                    if JsHeap.stringCharCodeAt source (pos + i) = JsHeap.stringCharCodeAt literal i then
                        i <- i + 1L
                    else
                        ok <- false
                if ok then pos + literalLen else -1L

        and parseNumber (source: JsHeap.Value) (len: int64) (pos: int64) =
            let mutable i = pos
            let mutable sign = 1L
            if i < len && JsHeap.stringCharCodeAt source i = 45L then
                sign <- -1L
                i <- i + 1L
            if i >= len then
                errorResult pos
            else
                let first = JsHeap.stringCharCodeAt source i
                let mutable value = 0L
                let mutable hasDigit = false
                let mutable ok = true
                if first = 48L then
                    hasDigit <- true
                    i <- i + 1L
                elif isOneToNine first then
                    while i < len && isDigit (JsHeap.stringCharCodeAt source i) do
                        value <- value * 10L + (JsHeap.stringCharCodeAt source i - 48L)
                        hasDigit <- true
                        i <- i + 1L
                else
                    ok <- false

                if ok && hasDigit && i < len then
                    let marker = JsHeap.stringCharCodeAt source i
                    if marker = 46L || marker = 69L || marker = 101L then
                        ok <- false

                if ok && hasDigit then
                    okResult (JsHeap.int (sign * value)) i
                else
                    errorResult i

        and parseArray (source: JsHeap.Value) (len: int64) (pos: int64) =
            if pos >= len || JsHeap.stringCharCodeAt source pos <> 91L then
                errorResult pos
            else
                let arr = JsHeap.newArray 0L
                let mutable p = skipWhitespace source len (pos + 1L)
                if p < len && JsHeap.stringCharCodeAt source p = 93L then
                    okResult arr (p + 1L)
                else
                    let mutable ok = true
                    let mutable done_ = false
                    while ok && not done_ do
                        let valueResult = parseValue source len p
                        if valueResult.Ok then
                            let item = valueResult.Parsed
                            let next = valueResult.Next
                            JsHeap.arrayPush arr item |> ignore
                            p <- skipWhitespace source len next
                            if p < len && JsHeap.stringCharCodeAt source p = 44L then
                                p <- skipWhitespace source len (p + 1L)
                            elif p < len && JsHeap.stringCharCodeAt source p = 93L then
                                done_ <- true
                                p <- p + 1L
                            else
                                ok <- false
                        else
                            ok <- false
                            p <- valueResult.Next
                    if ok && done_ then okResult arr p else errorResult p

        and parseObject (source: JsHeap.Value) (len: int64) (pos: int64) =
            if pos >= len || JsHeap.stringCharCodeAt source pos <> 123L then
                errorResult pos
            else
                let obj = JsHeap.newObject()
                let mutable p = skipWhitespace source len (pos + 1L)
                if p < len && JsHeap.stringCharCodeAt source p = 125L then
                    okResult obj (p + 1L)
                else
                    let mutable ok = true
                    let mutable done_ = false
                    while ok && not done_ do
                        let keyResult = parseString source len p
                        if keyResult.Ok then
                            let key = keyResult.Parsed
                            p <- skipWhitespace source len keyResult.Next
                            if p < len && JsHeap.stringCharCodeAt source p = 58L then
                                let valueResult = parseValue source len (skipWhitespace source len (p + 1L))
                                if valueResult.Ok then
                                    let value = valueResult.Parsed
                                    let next = valueResult.Next
                                    JsHeap.setByValue obj key value |> ignore
                                    p <- skipWhitespace source len next
                                    if p < len && JsHeap.stringCharCodeAt source p = 44L then
                                        p <- skipWhitespace source len (p + 1L)
                                    elif p < len && JsHeap.stringCharCodeAt source p = 125L then
                                        done_ <- true
                                        p <- p + 1L
                                    else
                                        ok <- false
                                else
                                    ok <- false
                                    p <- valueResult.Next
                            else
                                ok <- false
                        else
                            ok <- false
                            p <- keyResult.Next
                    if ok && done_ then okResult obj p else errorResult p

        and parseValue (source: JsHeap.Value) (len: int64) (pos: int64) =
            let p = skipWhitespace source len pos
            if p >= len then
                errorResult p
            else
                let code = JsHeap.stringCharCodeAt source p
                if code = 34L then
                    parseString source len p
                elif code = 91L then
                    parseArray source len p
                elif code = 123L then
                    parseObject source len p
                elif code = 116L then
                    let next = consumeLiteral source len p (JsHeap.stringLiteral "true")
                    if next >= 0L then okResult (JsHeap.bool true) next else errorResult p
                elif code = 102L then
                    let next = consumeLiteral source len p (JsHeap.stringLiteral "false")
                    if next >= 0L then okResult (JsHeap.bool false) next else errorResult p
                elif code = 110L then
                    let next = consumeLiteral source len p (JsHeap.stringLiteral "null")
                    if next >= 0L then okResult (JsHeap.null_()) next else errorResult p
                elif code = 45L || isDigit code then
                    parseNumber source len p
                else
                    errorResult p

        and parseJson (sourceValue: JsHeap.Value) =
            let source = JsHeap.toString sourceValue
            let len = JsHeap.stringLength source
            let result = parseValue source len 0L
            if result.Ok then
                let next = skipWhitespace source len result.Next
                if next = len then result.Parsed else JsHeap.undefined()
            else
                JsHeap.undefined()

        and quoteString (text: JsHeap.Value) =
            let len = JsHeap.stringLength text
            let mutable out = JsHeap.stringLiteral "\""
            let mutable i = 0L
            while i < len do
                let code = JsHeap.stringCharCodeAt text i
                if code = 34L then
                    out <- JsHeap.concat out (JsHeap.stringLiteral "\\\"")
                elif code = 92L then
                    out <- JsHeap.concat out (JsHeap.stringLiteral "\\\\")
                elif code = 8L then
                    out <- JsHeap.concat out (JsHeap.stringLiteral "\\b")
                elif code = 9L then
                    out <- JsHeap.concat out (JsHeap.stringLiteral "\\t")
                elif code = 10L then
                    out <- JsHeap.concat out (JsHeap.stringLiteral "\\n")
                elif code = 12L then
                    out <- JsHeap.concat out (JsHeap.stringLiteral "\\f")
                elif code = 13L then
                    out <- JsHeap.concat out (JsHeap.stringLiteral "\\r")
                else
                    out <- appendCodeUnit out code
                i <- i + 1L
            JsHeap.concat out (JsHeap.stringLiteral "\"")

        and stringifyArray (value: JsHeap.Value) =
            let len = JsHeap.arrayLength value
            let mutable out = JsHeap.stringLiteral "["
            let mutable i = 0L
            while i < len do
                if i > 0L then
                    out <- JsHeap.concat out (JsHeap.stringLiteral ",")
                let item = stringifyValue (JsHeap.arrayGetIndex value i)
                if JsHeap.kind item = JsHeap.ValueKind.undefined then
                    out <- JsHeap.concat out (JsHeap.stringLiteral "null")
                else
                    out <- JsHeap.concat out item
                i <- i + 1L
            JsHeap.concat out (JsHeap.stringLiteral "]")

        and stringifyObject (value: JsHeap.Value) =
            let keys = JsHeap.ownEnumerableStringKeys value
            let len = JsHeap.arrayLength keys
            let mutable out = JsHeap.stringLiteral "{"
            let mutable first = true
            let mutable i = 0L
            while i < len do
                let key = JsHeap.arrayGetIndex keys i
                let prop = JsHeap.getOwnValueByKey value key
                let propText = stringifyValue prop
                if JsHeap.kind propText <> JsHeap.ValueKind.undefined then
                    if first then
                        first <- false
                    else
                        out <- JsHeap.concat out (JsHeap.stringLiteral ",")
                    out <- JsHeap.concat out (quoteString key)
                    out <- JsHeap.concat out (JsHeap.stringLiteral ":")
                    out <- JsHeap.concat out propText
                i <- i + 1L
            JsHeap.concat out (JsHeap.stringLiteral "}")

        and stringifyValue (value: JsHeap.Value) =
            let kind = JsHeap.kind value
            if kind = JsHeap.ValueKind.undefined || kind = JsHeap.ValueKind.function_ then
                JsHeap.undefined()
            elif kind = JsHeap.ValueKind.null_ then
                JsHeap.stringLiteral "null"
            elif kind = JsHeap.ValueKind.false_ then
                JsHeap.stringLiteral "false"
            elif kind = JsHeap.ValueKind.true_ then
                JsHeap.stringLiteral "true"
            elif kind = JsHeap.ValueKind.number then
                JsHeap.toString value
            elif kind = JsHeap.ValueKind.string then
                quoteString value
            elif kind = JsHeap.ValueKind.array then
                stringifyArray value
            elif kind = JsHeap.ValueKind.object then
                stringifyObject value
            else
                JsHeap.undefined()

        and stringify (arrowThis: JsHeap.Value) (value: JsHeap.Value) =
            stringifyValue value

        and parse (arrowThis: JsHeap.Value) (source: JsHeap.Value) =
            parseJson source

        JsObjectDef.defineDefault<JsonBrand> [
            JsObjectDef.method_ (JsHeap.nameLiteral "stringify") stringify
            JsObjectDef.method_ (JsHeap.nameLiteral "parse") parse
        ]
        |> JsObjectDef.value
    @>
