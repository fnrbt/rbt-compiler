/// Production QuoteLang JSON object builder.
///
/// The JSON object, method closures, and properties are created from compiled
/// QuoteLang. Publication to globals belongs in a separate registration layer.
module Js.QuoteLang.JsonRuntime

open Microsoft.FSharp.Quotations
module JsHeap = Js.QuoteLang.JsHeap
module Float = Js.QuoteLang.Float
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

        /// JSON number: -? (0 | [1-9][0-9]*) (. [0-9]+)? ([eE] [+-]? [0-9]+)?
        and parseNumber (source: JsHeap.Value) (len: int64) (pos: int64) =
            let mutable i = pos
            let mutable negative = false
            let mutable ch = if i < len then JsHeap.stringCharCodeAt source i else -1L
            if ch = 45L then
                negative <- true
                i <- i + 1L
                ch <- if i < len then JsHeap.stringCharCodeAt source i else -1L
            let digitsStart = i
            let mutable value = 0L
            let mutable ok = true
            if ch = 48L then
                i <- i + 1L
                ch <- if i < len then JsHeap.stringCharCodeAt source i else -1L
            elif isOneToNine ch then
                while i < len && isDigit ch do
                    // Kept only while it is exact (at most 15 digits are used below).
                    if i - digitsStart < 15L then
                        value <- value * 10L + (ch - 48L)
                    i <- i + 1L
                    ch <- if i < len then JsHeap.stringCharCodeAt source i else -1L
            else
                ok <- false
            let integerDigits = i - digitsStart
            let mutable plainInteger = true
            if ok && ch = 46L then
                plainInteger <- false
                i <- i + 1L
                let fractionStart = i
                ch <- if i < len then JsHeap.stringCharCodeAt source i else -1L
                while i < len && isDigit ch do
                    i <- i + 1L
                    ch <- if i < len then JsHeap.stringCharCodeAt source i else -1L
                if i = fractionStart then
                    ok <- false
            if ok && (ch = 69L || ch = 101L) then
                plainInteger <- false
                i <- i + 1L
                ch <- if i < len then JsHeap.stringCharCodeAt source i else -1L
                if ch = 43L || ch = 45L then
                    i <- i + 1L
                    ch <- if i < len then JsHeap.stringCharCodeAt source i else -1L
                let exponentStart = i
                while i < len && isDigit ch do
                    i <- i + 1L
                    ch <- if i < len then JsHeap.stringCharCodeAt source i else -1L
                if i = exponentStart then
                    ok <- false
            if not ok then
                errorResult i
            elif plainInteger && integerDigits <= 15L && not (negative && value = 0L) then
                okResult (JsHeap.int (if negative then 0L - value else value)) i
            else
                // A fraction, an exponent, -0 or a long integer: the number parser.
                let parseFloatFn = JsHeap.get (JsHeap.globalThis()) (JsHeap.nameLiteral "parseFloat")
                okResult (JsHeap.call1 parseFloatFn (JsHeap.undefined()) (JsHeap.stringSlice source pos (i - pos))) i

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
            let next = if result.Ok then skipWhitespace source len result.Next else -1L
            if next = len then
                result.Parsed
            else
                // Not a JSON text: SyntaxError.
                let ctor = JsHeap.get (JsHeap.globalThis()) (JsHeap.nameLiteral "SyntaxError")
                let message =
                    if len = 0L then JsHeap.stringLiteral "Unexpected end of JSON input"
                    else JsHeap.stringLiteral "Unexpected token in JSON"
                JsHeap.throwValue (JsHeap.call1 ctor (JsHeap.undefined()) message)

        and hexDigit (value: int64) =
            JsHeap.stringFromCodeUnit (if value < 10L then 48L + value else 87L + value)

        and unicodeEscape (code: int64) =
            JsHeap.concat
                (JsHeap.concat
                    (JsHeap.concat
                        (JsHeap.concat (JsHeap.stringLiteral "\\u") (hexDigit ((code >>> 12) &&& 15L)))
                        (hexDigit ((code >>> 8) &&& 15L)))
                    (hexDigit ((code >>> 4) &&& 15L)))
                (hexDigit (code &&& 15L))

        /// QuoteJSONString: append quoted JSON text directly into `parts` so
        /// nested structures flatten into one `arrayJoinFast` without per-node
        /// intermediate string concatenations.
        and quoteStringInto (parts: JsHeap.Value) (text: JsHeap.Value) =
            let len = JsHeap.stringLength text
            // Most strings need no escape: find the first code unit that does.
            let mutable firstEscape = len
            let mutable scan = 0L
            while scan < firstEscape do
                let code = JsHeap.stringCharCodeAt text scan
                if code < 32L || code = 34L || code = 92L || (code >= 55296L && code <= 57343L) then
                    firstEscape <- scan
                scan <- scan + 1L
            JsHeap.arrayPush parts (JsHeap.stringLiteral "\"") |> ignore
            if firstEscape = len then
                if len > 0L then
                    JsHeap.arrayPush parts text |> ignore
            else
                let mutable runStart = 0L
                let mutable i = firstEscape
                while i < len do
                    let code = JsHeap.stringCharCodeAt text i
                    let mutable escape = JsHeap.undefined()
                    if code = 34L then
                        escape <- JsHeap.stringLiteral "\\\""
                    elif code = 92L then
                        escape <- JsHeap.stringLiteral "\\\\"
                    elif code = 8L then
                        escape <- JsHeap.stringLiteral "\\b"
                    elif code = 9L then
                        escape <- JsHeap.stringLiteral "\\t"
                    elif code = 10L then
                        escape <- JsHeap.stringLiteral "\\n"
                    elif code = 12L then
                        escape <- JsHeap.stringLiteral "\\f"
                    elif code = 13L then
                        escape <- JsHeap.stringLiteral "\\r"
                    elif code < 32L then
                        escape <- unicodeEscape code
                    elif code >= 55296L && code <= 56319L then
                        // A lead surrogate: literal with its trail surrogate, escaped when alone.
                        let next = if i + 1L < len then JsHeap.stringCharCodeAt text (i + 1L) else 0L
                        if next >= 56320L && next <= 57343L then
                            i <- i + 1L
                        else
                            escape <- unicodeEscape code
                    elif code >= 56320L && code <= 57343L then
                        escape <- unicodeEscape code
                    if JsHeap.kind escape <> JsHeap.ValueKind.undefined then
                        if i > runStart then
                            JsHeap.arrayPush parts (JsHeap.stringSlice text runStart (i - runStart)) |> ignore
                        JsHeap.arrayPush parts escape |> ignore
                        runStart <- i + 1L
                    i <- i + 1L
                if len > runStart then
                    JsHeap.arrayPush parts (JsHeap.stringSlice text runStart (len - runStart)) |> ignore
            JsHeap.arrayPush parts (JsHeap.stringLiteral "\"") |> ignore

        and isCallable (value: JsHeap.Value) =
            JsHeap.kind value = JsHeap.ValueKind.function_

        and isObjectLike (value: JsHeap.Value) =
            let kind = JsHeap.kind value
            kind = JsHeap.ValueKind.object || kind = JsHeap.ValueKind.function_ || kind = JsHeap.ValueKind.array

        and isSerializableKind (kind: int64) =
            kind = JsHeap.ValueKind.null_ ||
            kind = JsHeap.ValueKind.false_ ||
            kind = JsHeap.ValueKind.true_ ||
            kind = JsHeap.ValueKind.number ||
            kind = JsHeap.ValueKind.string ||
            kind = JsHeap.ValueKind.array ||
            kind = JsHeap.ValueKind.object

        and unboxPrimitiveWrapper (value: JsHeap.Value) =
            if JsHeap.kind value = JsHeap.ValueKind.object then
                let stored = JsHeap.hiddenGet value JsHeap.HiddenSlot.primitiveValue
                let storedKind = JsHeap.kind stored
                if storedKind = JsHeap.ValueKind.number then JsHeap.coerce_toPrimitive value 1L
                elif storedKind = JsHeap.ValueKind.string then JsHeap.toString value
                elif storedKind = JsHeap.ValueKind.true_ || storedKind = JsHeap.ValueKind.false_ then stored
                else value
            else value

        and jsonTypeError (message: JsHeap.Value) =
            let error =
                JsHeap.newObjectWithPrototype
                    (JsHeap.runtimeContextGet Js.QuoteLang.CoroutineLayout.ContextSlot.typeErrorPrototype)
            JsHeap.defineOwnData error (JsHeap.nameLiteral "message") message |> ignore
            error

        /// The serialisation state is one array: [replacer function, property list, gap, stack, output parts].
        and stateReplacer (state: JsHeap.Value) = JsHeap.arrayGetIndex state 0L
        and statePropertyList (state: JsHeap.Value) = JsHeap.arrayGetIndex state 1L
        and stateGap (state: JsHeap.Value) = JsHeap.arrayGetIndex state 2L
        and stateStack (state: JsHeap.Value) = JsHeap.arrayGetIndex state 3L
        and stateParts (state: JsHeap.Value) = JsHeap.arrayGetIndex state 4L

        and enterValue (state: JsHeap.Value) (value: JsHeap.Value) =
            let stack = stateStack state
            let depth = JsHeap.arrayLength stack
            let mutable i = 0L
            let mutable cyclic = false
            while i < depth && not cyclic do
                // Identity through strictEquals: an array that grew may be reached both
                // through its forwarded old reference and its new one.
                if JsHeap.strictEquals (JsHeap.arrayGetIndex stack i) value = JsHeap.bool true then
                    cyclic <- true
                i <- i + 1L
            if cyclic then
                JsHeap.throwValue (jsonTypeError (JsHeap.stringLiteral "Converting circular structure to JSON"))
            else
                JsHeap.arrayPush stack value

        and leaveValue (state: JsHeap.Value) =
            let stack = stateStack state
            JsHeap.set stack (JsHeap.nameLiteral "length") (JsHeap.int (JsHeap.arrayLength stack - 1L))

        and resolveJsonProperty (holder: JsHeap.Value) (key: JsHeap.Value) (initial: JsHeap.Value) (state: JsHeap.Value) =
            let mutable value = initial
            if isObjectLike value then
                let toJson = JsHeap.getInvokingAccessors value (JsHeap.nameLiteral "toJSON")
                if isCallable toJson then
                    value <- JsHeap.call1 toJson value key
            let replacer = stateReplacer state
            if isCallable replacer then
                value <- JsHeap.call2 replacer holder key value
            unboxPrimitiveWrapper value

        and emitArrayInto (value: JsHeap.Value) (state: JsHeap.Value) (indent: JsHeap.Value) =
            enterValue state value |> ignore
            let parts = stateParts state
            let gap = stateGap state
            let pretty = JsHeap.stringLength gap > 0L
            let inner = if pretty then JsHeap.concat indent gap else indent
            let replacer = stateReplacer state
            let hasReplacer = isCallable replacer
            let len = JsHeap.arrayLength value
            JsHeap.arrayPush parts (JsHeap.stringLiteral "[") |> ignore
            if len > 0L then
                let itemPrefix =
                    if pretty then JsHeap.concat (JsHeap.stringLiteral ",\n") inner
                    else JsHeap.stringLiteral ","
                let mutable i = 0L
                while i < len do
                    if i = 0L then
                        if pretty then
                            JsHeap.arrayPush parts (JsHeap.stringLiteral "\n") |> ignore
                            JsHeap.arrayPush parts inner |> ignore
                    else
                        JsHeap.arrayPush parts itemPrefix |> ignore
                    let rawElem = JsHeap.arrayGetIndex value i
                    let elem =
                        if isObjectLike rawElem then
                            let toJson = JsHeap.getInvokingAccessors rawElem (JsHeap.nameLiteral "toJSON")
                            if isCallable toJson then
                                let keyStr = JsHeap.toString (JsHeap.int i)
                                let afterToJson = JsHeap.call1 toJson rawElem keyStr
                                let finalVal = if hasReplacer then JsHeap.call2 replacer value keyStr afterToJson else afterToJson
                                unboxPrimitiveWrapper finalVal
                            elif hasReplacer then
                                let keyStr = JsHeap.toString (JsHeap.int i)
                                unboxPrimitiveWrapper (JsHeap.call2 replacer value keyStr rawElem)
                            else
                                unboxPrimitiveWrapper rawElem
                        elif hasReplacer then
                            unboxPrimitiveWrapper (JsHeap.call2 replacer value (JsHeap.toString (JsHeap.int i)) rawElem)
                        else
                            rawElem
                    if isSerializableKind (JsHeap.kind elem) then
                        emitResolvedValue elem state inner
                    else
                        JsHeap.arrayPush parts (JsHeap.stringLiteral "null") |> ignore
                    i <- i + 1L
                if pretty then
                    JsHeap.arrayPush parts (JsHeap.stringLiteral "\n") |> ignore
                    JsHeap.arrayPush parts indent |> ignore
            JsHeap.arrayPush parts (JsHeap.stringLiteral "]") |> ignore
            leaveValue state |> ignore

        and emitObjectInto (value: JsHeap.Value) (state: JsHeap.Value) (indent: JsHeap.Value) =
            enterValue state value |> ignore
            let parts = stateParts state
            let gap = stateGap state
            let pretty = JsHeap.stringLength gap > 0L
            let inner = if pretty then JsHeap.concat indent gap else indent
            let propertyList = statePropertyList state
            let keys =
                if JsHeap.kind propertyList = JsHeap.ValueKind.array then propertyList
                else JsHeap.ownEnumerableStringKeys value
            let len = JsHeap.arrayLength keys
            let colon = if pretty then JsHeap.stringLiteral ": " else JsHeap.stringLiteral ":"
            let commaPrefix =
                if pretty then JsHeap.concat (JsHeap.stringLiteral ",\n") inner
                else JsHeap.stringLiteral ","
            JsHeap.arrayPush parts (JsHeap.stringLiteral "{") |> ignore
            let mutable wroteAny = false
            let mutable i = 0L
            while i < len do
                let key = JsHeap.arrayGetIndex keys i
                let propVal = resolveJsonProperty value key (JsHeap.getOwnValueByKey value key) state
                if isSerializableKind (JsHeap.kind propVal) then
                    if wroteAny then
                        JsHeap.arrayPush parts commaPrefix |> ignore
                    elif pretty then
                        JsHeap.arrayPush parts (JsHeap.stringLiteral "\n") |> ignore
                        JsHeap.arrayPush parts inner |> ignore
                    quoteStringInto parts key
                    JsHeap.arrayPush parts colon |> ignore
                    emitResolvedValue propVal state inner
                    wroteAny <- true
                i <- i + 1L
            if wroteAny && pretty then
                JsHeap.arrayPush parts (JsHeap.stringLiteral "\n") |> ignore
                JsHeap.arrayPush parts indent |> ignore
            JsHeap.arrayPush parts (JsHeap.stringLiteral "}") |> ignore
            leaveValue state |> ignore

        and emitResolvedValue (value: JsHeap.Value) (state: JsHeap.Value) (indent: JsHeap.Value) =
            let parts = stateParts state
            let kind = JsHeap.kind value
            if kind = JsHeap.ValueKind.null_ then
                JsHeap.arrayPush parts (JsHeap.stringLiteral "null") |> ignore
            elif kind = JsHeap.ValueKind.false_ then
                JsHeap.arrayPush parts (JsHeap.stringLiteral "false") |> ignore
            elif kind = JsHeap.ValueKind.true_ then
                JsHeap.arrayPush parts (JsHeap.stringLiteral "true") |> ignore
            elif kind = JsHeap.ValueKind.number then
                // NaN and the infinities serialise as null.
                if (JsHeap.float64Bits value &&& 9218868437227405312L) = 9218868437227405312L then
                    JsHeap.arrayPush parts (JsHeap.stringLiteral "null") |> ignore
                else
                    JsHeap.arrayPush parts (JsHeap.toString value) |> ignore
            elif kind = JsHeap.ValueKind.string then
                quoteStringInto parts value
            elif kind = JsHeap.ValueKind.array
                 && not (JsHeap.hiddenGet value JsHeap.HiddenSlot.argumentsObject = JsHeap.int 1L) then
                emitArrayInto value state indent
            else
                emitObjectInto value state indent

        /// The property list of an array replacer: its string and number elements, once each.
        and replacerPropertyList (replacer: JsHeap.Value) =
            let list = JsHeap.newArray 0L
            let len = JsHeap.arrayLength replacer
            let mutable i = 0L
            while i < len do
                let element = JsHeap.arrayGetIndex replacer i
                let kind = JsHeap.kind element
                if kind = JsHeap.ValueKind.string || kind = JsHeap.ValueKind.number || kind = JsHeap.ValueKind.object then
                    let item = JsHeap.toString element
                    let known = JsHeap.arrayLength list
                    let mutable seen = false
                    let mutable j = 0L
                    while j < known do
                        if JsHeap.strictEquals (JsHeap.arrayGetIndex list j) item = JsHeap.bool true then
                            seen <- true
                        j <- j + 1L
                    if not seen then
                        JsHeap.arrayPush list item |> ignore
                i <- i + 1L
            list

        /// The gap of a `space` argument: up to 10 spaces for a number, the first 10
        /// characters of a string, otherwise empty.
        and gapOf (space: JsHeap.Value) =
            let kind = JsHeap.kind space
            if kind = JsHeap.ValueKind.number then
                let bits = JsHeap.float64Bits space
                let expMask = 9218868437227405312L
                let count =
                    if bits < 0L then 0L
                    elif (bits &&& expMask) = expMask then
                        (if (bits &&& 4503599627370495L) <> 0L then 0L else 10L)
                    elif ((bits &&& expMask) >>> 52) >= 1076L then 10L
                    else
                        let requested = Float.toInt bits
                        if requested > 10L then 10L else requested
                let mutable gap = JsHeap.stringLiteral ""
                let mutable i = 0L
                while i < count do
                    gap <- JsHeap.concat gap (JsHeap.stringLiteral " ")
                    i <- i + 1L
                gap
            elif kind = JsHeap.ValueKind.string then
                if JsHeap.stringLength space > 10L then JsHeap.stringSlice space 0L 10L else space
            else
                JsHeap.stringLiteral ""

        and stringify (arrowThis: JsHeap.Value) (value: JsHeap.Value) (replacer: JsHeap.Value) (space: JsHeap.Value) =
            let state = JsHeap.newArray 0L
            let parts = JsHeap.newArray 0L
            JsHeap.arrayPush state (if isCallable replacer then replacer else JsHeap.undefined()) |> ignore
            JsHeap.arrayPush state
                (if JsHeap.kind replacer = JsHeap.ValueKind.array then replacerPropertyList replacer else JsHeap.undefined()) |> ignore
            JsHeap.arrayPush state (gapOf space) |> ignore
            JsHeap.arrayPush state (JsHeap.newArray 0L) |> ignore
            JsHeap.arrayPush state parts |> ignore
            let holder = JsHeap.newObject()
            JsHeap.defineOwnDataByValue holder (JsHeap.stringLiteral "") value |> ignore
            let resolved = resolveJsonProperty holder (JsHeap.stringLiteral "") value state
            if isSerializableKind (JsHeap.kind resolved) then
                emitResolvedValue resolved state (JsHeap.stringLiteral "")
                JsHeap.arrayJoinFast parts (JsHeap.stringLiteral "")
            else
                JsHeap.undefined()

        /// InternalizeJSONProperty: the reviver sees every value, children first.
        and internalize (holder: JsHeap.Value) (key: JsHeap.Value) (reviver: JsHeap.Value) =
            let value = JsHeap.getOwnValueByKey holder key
            let kind = JsHeap.kind value
            if kind = JsHeap.ValueKind.array then
                let len = JsHeap.arrayLength value
                let mutable i = 0L
                while i < len do
                    let element = internalize value (JsHeap.toString (JsHeap.int i)) reviver
                    if JsHeap.kind element = JsHeap.ValueKind.undefined then
                        JsHeap.arraySetHole value i |> ignore
                    else
                        JsHeap.arraySet value i element |> ignore
                    i <- i + 1L
            elif kind = JsHeap.ValueKind.object then
                let keys = JsHeap.ownEnumerableStringKeys value
                let len = JsHeap.arrayLength keys
                let mutable i = 0L
                while i < len do
                    let childKey = JsHeap.arrayGetIndex keys i
                    let element = internalize value childKey reviver
                    if JsHeap.kind element = JsHeap.ValueKind.undefined then
                        let deleter = JsHeap.get (JsHeap.get (JsHeap.globalThis()) (JsHeap.nameLiteral "Reflect")) (JsHeap.nameLiteral "deleteProperty")
                        JsHeap.call2 deleter (JsHeap.undefined()) value childKey |> ignore
                    else
                        JsHeap.setByValue value childKey element |> ignore
                    i <- i + 1L
            JsHeap.call2 reviver holder key value

        and parse (arrowThis: JsHeap.Value) (source: JsHeap.Value) (reviver: JsHeap.Value) =
            let parsed = parseJson source
            if isCallable reviver then
                let root = JsHeap.newObject()
                JsHeap.defineOwnDataByValue root (JsHeap.stringLiteral "") parsed |> ignore
                internalize root (JsHeap.stringLiteral "") reviver
            else
                parsed

        JsObjectDef.defineDefault<JsonBrand> [
            JsObjectDef.method_ (JsHeap.nameLiteral "stringify") stringify
            JsObjectDef.method_ (JsHeap.nameLiteral "parse") parse
        ]
        |> JsObjectDef.value
    @>
