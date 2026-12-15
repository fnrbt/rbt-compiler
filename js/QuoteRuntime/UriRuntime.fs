/// GC-mode QuoteLang URI global functions.
///
/// The JS-visible URI semantics live on the JIT heap and use only opaque
/// JsHeap string operations.
module Js.QuoteLang.UriRuntime

open Microsoft.FSharp.Quotations
module JsHeap = Js.QuoteLang.JsHeap

let uriGlobalsQuotation : Expr<JsHeap.Value> =
    <@
        let rec emptyString () =
            JsHeap.stringLiteral ""

        and percentString () =
            JsHeap.stringLiteral "%"

        and defineGlobal (name: JsHeap.Name) (value: JsHeap.Value) =
            let globalObj = JsHeap.globalThis()
            JsHeap.defineOwnData globalObj name value |> ignore
            JsHeap.setGlobal name value |> ignore
            value

        and hexDigit (n: int64) =
            if n < 10L then
                JsHeap.stringFromCodeUnit (48L + n)
            else
                JsHeap.stringFromCodeUnit (55L + n)

        and hexValue (code: int64) =
            if code >= 48L && code <= 57L then code - 48L
            elif code >= 65L && code <= 70L then code - 55L
            elif code >= 97L && code <= 102L then code - 87L
            else -1L

        and byteToPercent (b: int64) =
            JsHeap.concat
                (JsHeap.concat (percentString()) (hexDigit ((b >>> 4) &&& 15L)))
                (hexDigit (b &&& 15L))

        and appendCodeUnit (out: JsHeap.Value) (code: int64) =
            JsHeap.concat out (JsHeap.stringFromCodeUnit code)

        and isAlphaNum (code: int64) =
            (code >= 65L && code <= 90L)
            || (code >= 97L && code <= 122L)
            || (code >= 48L && code <= 57L)

        and isComponentSafe (code: int64) =
            isAlphaNum code
            || code = 45L
            || code = 95L
            || code = 46L
            || code = 33L
            || code = 126L
            || code = 42L
            || code = 39L
            || code = 40L
            || code = 41L

        and isUriReserved (code: int64) =
            code = 59L
            || code = 47L
            || code = 63L
            || code = 58L
            || code = 64L
            || code = 38L
            || code = 61L
            || code = 43L
            || code = 36L
            || code = 44L
            || code = 35L

        and encodeUtf8CodeUnit (code: int64) =
            if code < 128L then
                byteToPercent code
            elif code < 2048L then
                JsHeap.concat
                    (byteToPercent (192L ||| (code >>> 6)))
                    (byteToPercent (128L ||| (code &&& 63L)))
            else
                JsHeap.concat
                    (JsHeap.concat
                        (byteToPercent (224L ||| (code >>> 12)))
                        (byteToPercent (128L ||| ((code >>> 6) &&& 63L))))
                    (byteToPercent (128L ||| (code &&& 63L)))

        and encodeString (preserveReserved: bool) (str: JsHeap.Value) =
            let len = JsHeap.stringLength str
            let mutable out = emptyString()
            let mutable i = 0L
            while i < len do
                let code = JsHeap.stringCharCodeAt str i
                if isComponentSafe code || (preserveReserved && isUriReserved code) then
                    out <- appendCodeUnit out code
                else
                    out <- JsHeap.concat out (encodeUtf8CodeUnit code)
                i <- i + 1L
            out

        and appendDecodedCodeUnit (out: JsHeap.Value) (code: int64) =
            appendCodeUnit out code

        and decodeString (preserveReserved: bool) (str: JsHeap.Value) =
            let len = JsHeap.stringLength str
            let mutable out = emptyString()
            let mutable i = 0L
            while i < len do
                let code = JsHeap.stringCharCodeAt str i
                if code = 37L && i + 2L < len then
                    let h1 = hexValue (JsHeap.stringCharCodeAt str (i + 1L))
                    let h2 = hexValue (JsHeap.stringCharCodeAt str (i + 2L))
                    if h1 >= 0L && h2 >= 0L then
                        let b0 = h1 * 16L + h2
                        let mutable decoded = b0
                        let mutable width = 3L
                        if (b0 &&& 224L) = 192L && i + 5L < len then
                            let h3 = hexValue (JsHeap.stringCharCodeAt str (i + 4L))
                            let h4 = hexValue (JsHeap.stringCharCodeAt str (i + 5L))
                            if JsHeap.stringCharCodeAt str (i + 3L) = 37L && h3 >= 0L && h4 >= 0L then
                                let b1 = h3 * 16L + h4
                                decoded <- ((b0 &&& 31L) <<< 6) ||| (b1 &&& 63L)
                                width <- 6L
                        elif (b0 &&& 240L) = 224L && i + 8L < len then
                            let h3 = hexValue (JsHeap.stringCharCodeAt str (i + 4L))
                            let h4 = hexValue (JsHeap.stringCharCodeAt str (i + 5L))
                            let h5 = hexValue (JsHeap.stringCharCodeAt str (i + 7L))
                            let h6 = hexValue (JsHeap.stringCharCodeAt str (i + 8L))
                            if JsHeap.stringCharCodeAt str (i + 3L) = 37L
                               && JsHeap.stringCharCodeAt str (i + 6L) = 37L
                               && h3 >= 0L
                               && h4 >= 0L
                               && h5 >= 0L
                               && h6 >= 0L then
                                let b1 = h3 * 16L + h4
                                let b2 = h5 * 16L + h6
                                decoded <- ((b0 &&& 15L) <<< 12) ||| ((b1 &&& 63L) <<< 6) ||| (b2 &&& 63L)
                                width <- 9L
                        if preserveReserved && isUriReserved decoded then
                            out <- JsHeap.concat out (JsHeap.stringSlice str i width)
                        else
                            out <- appendDecodedCodeUnit out decoded
                        i <- i + width
                    else
                        out <- appendCodeUnit out code
                        i <- i + 1L
                else
                    out <- appendCodeUnit out code
                    i <- i + 1L
            out

        and encodeURIComponentFn (_thisArg: JsHeap.Value) (value: JsHeap.Value) =
            encodeString false (JsHeap.toString value)

        and decodeURIComponentFn (_thisArg: JsHeap.Value) (value: JsHeap.Value) =
            decodeString false (JsHeap.toString value)

        and encodeURIFn (_thisArg: JsHeap.Value) (value: JsHeap.Value) =
            encodeString true (JsHeap.toString value)

        and decodeURIFn (_thisArg: JsHeap.Value) (value: JsHeap.Value) =
            decodeString true (JsHeap.toString value)

        and unescapeString (str: JsHeap.Value) =
            let len = JsHeap.stringLength str
            let mutable out = emptyString()
            let mutable i = 0L
            while i < len do
                let code = JsHeap.stringCharCodeAt str i
                if code = 37L && i + 1L < len then
                    let marker = JsHeap.stringCharCodeAt str (i + 1L)
                    if (marker = 117L || marker = 85L) && i + 5L < len then
                        let h1 = hexValue (JsHeap.stringCharCodeAt str (i + 2L))
                        let h2 = hexValue (JsHeap.stringCharCodeAt str (i + 3L))
                        let h3 = hexValue (JsHeap.stringCharCodeAt str (i + 4L))
                        let h4 = hexValue (JsHeap.stringCharCodeAt str (i + 5L))
                        if h1 >= 0L && h2 >= 0L && h3 >= 0L && h4 >= 0L then
                            out <- appendCodeUnit out (((h1 * 16L + h2) * 16L + h3) * 16L + h4)
                            i <- i + 6L
                        else
                            out <- appendCodeUnit out code
                            i <- i + 1L
                    elif i + 2L < len then
                        let h1 = hexValue (JsHeap.stringCharCodeAt str (i + 1L))
                        let h2 = hexValue (JsHeap.stringCharCodeAt str (i + 2L))
                        if h1 >= 0L && h2 >= 0L then
                            out <- appendCodeUnit out (h1 * 16L + h2)
                            i <- i + 3L
                        else
                            out <- appendCodeUnit out code
                            i <- i + 1L
                    else
                        out <- appendCodeUnit out code
                        i <- i + 1L
                else
                    out <- appendCodeUnit out code
                    i <- i + 1L
            out

        and unescapeFn (_thisArg: JsHeap.Value) (value: JsHeap.Value) =
            unescapeString (JsHeap.toString value)

        /// Annex B escape: A-Z a-z 0-9 and @*_+-./ stay; a code unit below 256 becomes %XX,
        /// any other %uXXXX (upper-case hex).
        and escapeString (str: JsHeap.Value) =
            let len = JsHeap.stringLength str
            let mutable out = emptyString()
            let mutable i = 0L
            while i < len do
                let code = JsHeap.stringCharCodeAt str i
                if isAlphaNum code || code = 64L || code = 42L || code = 95L || code = 43L
                   || code = 45L || code = 46L || code = 47L then
                    out <- appendCodeUnit out code
                elif code < 256L then
                    out <- JsHeap.concat out (byteToPercent code)
                else
                    out <-
                        JsHeap.concat
                            (JsHeap.concat (JsHeap.concat out (JsHeap.stringLiteral "%u")) (byteToHex ((code >>> 8) &&& 255L)))
                            (byteToHex (code &&& 255L))
                i <- i + 1L
            out

        and byteToHex (b: int64) =
            JsHeap.concat (hexDigit ((b >>> 4) &&& 15L)) (hexDigit (b &&& 15L))

        and escapeFn (_thisArg: JsHeap.Value) (value: JsHeap.Value) =
            escapeString (JsHeap.toString value)

        defineGlobal
            (JsHeap.nameLiteral "encodeURIComponent")
            (JsHeap.functionValue encodeURIComponentFn (JsHeap.nameLiteral "encodeURIComponent"))
        |> ignore
        defineGlobal
            (JsHeap.nameLiteral "decodeURIComponent")
            (JsHeap.functionValue decodeURIComponentFn (JsHeap.nameLiteral "decodeURIComponent"))
        |> ignore
        defineGlobal
            (JsHeap.nameLiteral "encodeURI")
            (JsHeap.functionValue encodeURIFn (JsHeap.nameLiteral "encodeURI"))
        |> ignore
        defineGlobal
            (JsHeap.nameLiteral "decodeURI")
            (JsHeap.functionValue decodeURIFn (JsHeap.nameLiteral "decodeURI"))
        |> ignore
        defineGlobal
            (JsHeap.nameLiteral "unescape")
            (JsHeap.functionValue unescapeFn (JsHeap.nameLiteral "unescape"))
        |> ignore
        defineGlobal
            (JsHeap.nameLiteral "escape")
            (JsHeap.functionValue escapeFn (JsHeap.nameLiteral "escape"))
        |> ignore
        JsHeap.int 0L
    @>
