/// GC-mode QuoteLang String prototype methods.
///
/// This is intentionally written over opaque JsHeap string operations. The host
/// compiles and enters the installer without decoding JS values or string heap
/// layout for these methods.
module Js.QuoteLang.StringRuntime

open Microsoft.FSharp.Quotations
module Float = Js.QuoteLang.Float
module JsArgs = Js.QuoteLang.JsArgs
module JsHeap = Js.QuoteLang.JsHeap
module JsObjectDef = Js.QuoteLang.JsObjectDef

type StringPrototypeBrand = StringPrototypeBrand
type StringConstructorBrand = StringConstructorBrand
type StringIteratorPrototypeBrand = StringIteratorPrototypeBrand

let private truthyQuotation = <@ fun (value: JsHeap.Value) ->
    let kind = JsHeap.kind value
    if kind = JsHeap.ValueKind.undefined || kind = JsHeap.ValueKind.null_ || value = JsHeap.bool false then false
    elif kind = JsHeap.ValueKind.string then JsHeap.stringLength value <> 0L
    elif kind = JsHeap.ValueKind.number then
        let bits = JsHeap.float64Bits value &&& 9223372036854775807L
        bits <> 0L && bits <= 9218868437227405312L
    elif kind = JsHeap.ValueKind.bigint then JsHeap.bi_float_bits value <> 0L
    else true @>

let private equalAtQuotation = <@ fun (haystack: JsHeap.Value) (needle: JsHeap.Value) (start: int64) ->
    let needleLen = JsHeap.stringLength needle
    let mutable j = 0L
    let mutable same = true
    while j < needleLen && same do
        if JsHeap.stringCharCodeAt haystack (start + j) <> JsHeap.stringCharCodeAt needle j then
            same <- false
        j <- j + 1L
    same @>

// Crochemore–Perrin two-way search: linear time, constant space. For lastIndexOf
// read both strings backwards, keeping the candidate's original UTF-16 index.
let private findFromQuotation = <@ fun (haystack: JsHeap.Value) (needle: JsHeap.Value) (start: int64) (reverse: bool) ->
    let m = JsHeap.stringLength needle
    let last = JsHeap.stringLength haystack - m
    let step = if reverse then -1L else 1L
    let origin = if reverse then m - 1L else 0L
    let mutable pos = if reverse && start > last then last else start
    let mutable result = -1L
    if pos >= 0L && pos <= last then
        if m = 0L then result <- pos
        elif m <= 8L then
            let first = JsHeap.stringCharCodeAt needle 0L
            while pos >= 0L && pos <= last && result < 0L do
                if JsHeap.stringCharCodeAt haystack pos = first && (m = 1L || (%equalAtQuotation) haystack needle pos) then
                    result <- pos
                pos <- pos + step
        else
            // The later of the maximal suffixes under the two alphabet
            // orderings gives the critical cut and the right half's period.
            let mutable cut = 0L
            let mutable period = 1L
            let mutable order = 0L
            while order < 2L do
                let mutable suffix = 0L
                let mutable candidate = 1L
                let mutable offset = 0L
                let mutable p = 1L
                while candidate + offset < m do
                    let a = JsHeap.stringCharCodeAt needle (origin + step * (suffix + offset))
                    let b = JsHeap.stringCharCodeAt needle (origin + step * (candidate + offset))
                    if a = b then
                        offset <- offset + 1L
                        if offset = p then
                            candidate <- candidate + p
                            offset <- 0L
                    elif (if order = 0L then a > b else a < b) then
                        candidate <- candidate + offset + 1L
                        offset <- 0L
                        p <- candidate - suffix
                    else
                        suffix <- candidate
                        candidate <- suffix + 1L
                        offset <- 0L
                        p <- 1L
                if order = 0L || suffix > cut then
                    cut <- suffix
                    period <- p
                order <- order + 1L

            // If the period extends across the cut, remember the overlap
            // after a shift. Otherwise both halves bound the safe shift.
            let mutable prefix = 0L
            while prefix < cut &&
                  JsHeap.stringCharCodeAt needle (origin + step * prefix) = JsHeap.stringCharCodeAt needle (origin + step * (prefix + period)) do
                prefix <- prefix + 1L
            let mutable overlap = 0L
            if prefix = cut then overlap <- m - period
            else period <- if cut > m - cut then cut else m - cut + 1L

            let mutable known = 0L
            while pos >= 0L && pos <= last && result < 0L do
                let mutable j = if known > cut then known else cut
                while j < m &&
                      JsHeap.stringCharCodeAt needle (origin + step * j) = JsHeap.stringCharCodeAt haystack (pos + origin + step * j) do
                    j <- j + 1L
                if j < m then
                    pos <- pos + step * (j - cut + 1L)
                    known <- 0L
                else
                    j <- cut
                    while j > known &&
                          JsHeap.stringCharCodeAt needle (origin + step * (j - 1L)) = JsHeap.stringCharCodeAt haystack (pos + origin + step * (j - 1L)) do
                        j <- j - 1L
                    if j <= known then result <- pos
                    else
                        pos <- pos + step * period
                        known <- overlap
    result @>

let prototypeMethodsQuotation : Expr<JsHeap.Value> =
    <@
        let rec isUndefined (value: JsHeap.Value) =
            JsHeap.kind value = JsHeap.ValueKind.undefined

        and usable (value: JsHeap.Value) =
            let kind = JsHeap.kind value
            kind <> JsHeap.ValueKind.undefined && kind <> JsHeap.ValueKind.null_

        // Float.toInt maps NaN and both infinities to Int64.MinValue. Saturate
        // beyond all valid lengths, preserving the sign for clamped positions.
        and integerBits (nan: int64) (bits: int64) =
            let magnitude = bits &&& 9223372036854775807L
            if magnitude > 9218868437227405312L then nan
            elif (magnitude >>> 52) >= 1076L then
                if bits < 0L then -9007199254740992L else 9007199254740992L
            else Float.toInt bits

        and integerPosition (nan: int64) (value: JsHeap.Value) =
            if JsHeap.isSmi value then JsHeap.intValue value
            else integerBits nan (JsHeap.float64Bits value)

        and toIntegerOr (fallback: int64) (value: JsHeap.Value) =
            if isUndefined value then fallback else integerPosition 0L value

        and clamp (lo: int64) (hi: int64) (value: int64) =
            let mutable result = value
            if result < lo then
                result <- lo
            if result > hi then
                result <- hi
            result

        and stringOf (value: JsHeap.Value) =
            JsHeap.toString value

        and emptyString () =
            JsHeap.stringLiteral ""

        and spaceString () =
            JsHeap.stringLiteral " "

        and charAtIndex (str: JsHeap.Value) (index: int64) =
            JsHeap.stringSlice str index 1L

        and sliceByLength (str: JsHeap.Value) (start: int64) (count: int64) =
            JsHeap.stringSlice str start count

        and isRegex (value: JsHeap.Value) =
            JsHeap.isRegex value = JsHeap.bool true

        and equalAt (haystack: JsHeap.Value) (needle: JsHeap.Value) (start: int64) =
            (%equalAtQuotation) haystack needle start

        and stringAt (thisArg: JsHeap.Value) (indexArg: JsHeap.Value) =
            let str = stringOf thisArg
            let len = JsHeap.stringLength str
            let mutable index = toIntegerOr 0L indexArg
            if index < 0L then
                index <- len + index
            if index < 0L || index >= len then
                JsHeap.undefined()
            else
                charAtIndex str index

        and stringCharAt (thisArg: JsHeap.Value) (indexArg: JsHeap.Value) =
            let str = stringOf thisArg
            let len = JsHeap.stringLength str
            let index = toIntegerOr 0L indexArg
            if index < 0L || index >= len then
                emptyString()
            else
                charAtIndex str index

        and stringCharCodeAt (thisArg: JsHeap.Value) (indexArg: JsHeap.Value) =
            let str = stringOf thisArg
            let len = JsHeap.stringLength str
            let index = toIntegerOr 0L indexArg
            if index < 0L || index >= len then
                JsHeap.numberFromFloat64Bits 9221120237041090560L
            else
                JsHeap.int (JsHeap.stringCharCodeAt str index)

        and requireString (value: JsHeap.Value) =
            if not (usable value) then
                JsHeap.throwValue (typeError (JsHeap.stringLiteral "String method called on null or undefined"))
            else stringOf value

        and stringIsWellFormed (thisArg: JsHeap.Value) =
            JsHeap.str_well_formed (requireString thisArg) (JsHeap.bool false)

        and stringToWellFormed (thisArg: JsHeap.Value) =
            JsHeap.str_well_formed (requireString thisArg) (JsHeap.bool true)

        and stringCodePointAt (thisArg: JsHeap.Value) (indexArg: JsHeap.Value) =
            let str = requireString thisArg
            let len = JsHeap.stringLength str
            let index = toIntegerOr 0L indexArg
            if index < 0L || index >= len then
                JsHeap.undefined()
            else
                JsHeap.method_str_codePointAt str (JsHeap.int index)

        and stringSubstring (thisArg: JsHeap.Value) (startArg: JsHeap.Value) (endArg: JsHeap.Value) =
            let str = stringOf thisArg
            let len = JsHeap.stringLength str
            let mutable start = clamp 0L len (toIntegerOr 0L startArg)
            let mutable finish = clamp 0L len (toIntegerOr len endArg)
            if start > finish then
                let tmp = start
                start <- finish
                finish <- tmp
            sliceByLength str start (finish - start)

        and stringSlice (thisArg: JsHeap.Value) (startArg: JsHeap.Value) (endArg: JsHeap.Value) =
            let str = stringOf thisArg
            let len = JsHeap.stringLength str
            let mutable start = toIntegerOr 0L startArg
            let mutable finish = toIntegerOr len endArg
            if start < 0L then
                start <- len + start
            if finish < 0L then
                finish <- len + finish
            start <- clamp 0L len start
            finish <- clamp 0L len finish
            if finish <= start then
                emptyString()
            else
                sliceByLength str start (finish - start)

        and stringSubstr (thisArg: JsHeap.Value) (startArg: JsHeap.Value) (lengthArg: JsHeap.Value) =
            let str = stringOf thisArg
            let len = JsHeap.stringLength str
            let mutable start = toIntegerOr 0L startArg
            if start < 0L then
                start <- len + start
            start <- clamp 0L len start
            let requested = toIntegerOr (len - start) lengthArg
            let count = clamp 0L (len - start) requested
            sliceByLength str start count

        and findFrom (text: JsHeap.Value) (needle: JsHeap.Value) (start: int64) (reverse: bool) =
            (%findFromQuotation) text needle start reverse

        and stringIndexOf (thisArg: JsHeap.Value) (searchArg: JsHeap.Value) (fromArg: JsHeap.Value) =
            let str = stringOf thisArg
            let needle = stringOf searchArg
            let len = JsHeap.stringLength str
            let start = clamp 0L len (toIntegerOr 0L fromArg)
            JsHeap.int (findFrom str needle start false)

        and stringLastIndexOf (thisArg: JsHeap.Value) (searchArg: JsHeap.Value) (fromArg: JsHeap.Value) =
            let str = stringOf thisArg
            let needle = stringOf searchArg
            let len = JsHeap.stringLength str
            // lastIndexOf alone treats NaN (including undefined) as +Infinity.
            let fromIndex = clamp 0L len (integerPosition len fromArg)
            JsHeap.int (findFrom str needle fromIndex true)

        /// The longest string: its length is the 24 bits above the tag byte of the header.
        and maxStringLength () =
            16777215L

        and throwInvalidStringLength () =
            let ctor = JsHeap.get (JsHeap.globalThis()) (JsHeap.nameLiteral "RangeError")
            JsHeap.throwValue (JsHeap.call1 ctor (JsHeap.undefined()) (JsHeap.stringLiteral "Invalid string length"))

        /// Concatenation of the strings in `parts` (an array), every one copied once.
        and joinParts (parts: JsHeap.Value) =
            JsHeap.arrayJoinFast parts (emptyString())

        /// WhiteSpace and LineTerminator code units (what String.prototype.trim strips).
        and isTrimCode (code: int64) =
            code = 32L || (code >= 9L && code <= 13L) || code = 160L || code = 5760L
            || (code >= 8192L && code <= 8202L) || code = 8232L || code = 8233L
            || code = 8239L || code = 8287L || code = 12288L || code = 65279L

        and stringTrim (thisArg: JsHeap.Value) =
            let str = stringOf thisArg
            let len = JsHeap.stringLength str
            let mutable start = 0L
            while start < len && isTrimCode (JsHeap.stringCharCodeAt str start) do
                start <- start + 1L
            let mutable finish = len
            while finish > start && isTrimCode (JsHeap.stringCharCodeAt str (finish - 1L)) do
                finish <- finish - 1L
            sliceByLength str start (finish - start)

        and stringTrimStart (thisArg: JsHeap.Value) =
            let str = stringOf thisArg
            let len = JsHeap.stringLength str
            let mutable start = 0L
            while start < len && isTrimCode (JsHeap.stringCharCodeAt str start) do
                start <- start + 1L
            sliceByLength str start (len - start)

        and stringTrimEnd (thisArg: JsHeap.Value) =
            let str = stringOf thisArg
            let len = JsHeap.stringLength str
            let mutable finish = len
            while finish > 0L && isTrimCode (JsHeap.stringCharCodeAt str (finish - 1L)) do
                finish <- finish - 1L
            sliceByLength str 0L finish

        /// startsWith / endsWith / includes reject a search value for which IsRegExp is
        /// true (`@@match` decides when it is defined, otherwise being a RegExp does).
        /// A string argument - the usual case - is answered by the one kind test.
        and rejectRegExpSearch (search: JsHeap.Value) (message: JsHeap.Value) =
            let kind = JsHeap.kind search
            let regex = isRegex search
            if regex || kind = JsHeap.ValueKind.object || kind = JsHeap.ValueKind.function_ || kind = JsHeap.ValueKind.array then
                let matchSymbol = intrinsic JsHeap.IteratorIntrinsic.matchSymbol
                let matcher =
                    if isUndefined matchSymbol then JsHeap.undefined() else JsHeap.getByStringInvokingAccessors search matchSymbol
                if (if isUndefined matcher then regex else (%truthyQuotation) matcher) then
                    JsHeap.throwValue (typeError message)
                else
                    JsHeap.undefined()
            else
                JsHeap.undefined()

        and stringStartsWith (thisArg: JsHeap.Value) (searchArg: JsHeap.Value) (positionArg: JsHeap.Value) =
            if JsHeap.kind searchArg <> JsHeap.ValueKind.string then
                rejectRegExpSearch searchArg (JsHeap.stringLiteral "First argument to String.prototype.startsWith must not be a regular expression") |> ignore
            let str = stringOf thisArg
            let needle = stringOf searchArg
            let len = JsHeap.stringLength str
            let needleLen = JsHeap.stringLength needle
            let start = clamp 0L len (toIntegerOr 0L positionArg)
            JsHeap.bool (start + needleLen <= len && equalAt str needle start)

        and stringEndsWith (thisArg: JsHeap.Value) (searchArg: JsHeap.Value) (lengthArg: JsHeap.Value) =
            if JsHeap.kind searchArg <> JsHeap.ValueKind.string then
                rejectRegExpSearch searchArg (JsHeap.stringLiteral "First argument to String.prototype.endsWith must not be a regular expression") |> ignore
            let str = stringOf thisArg
            let needle = stringOf searchArg
            let len = JsHeap.stringLength str
            let needleLen = JsHeap.stringLength needle
            let finish = clamp 0L len (toIntegerOr len lengthArg)
            let start = finish - needleLen
            JsHeap.bool (start >= 0L && equalAt str needle start)

        and stringIncludes (thisArg: JsHeap.Value) (searchArg: JsHeap.Value) (positionArg: JsHeap.Value) =
            if JsHeap.kind searchArg <> JsHeap.ValueKind.string then
                rejectRegExpSearch searchArg (JsHeap.stringLiteral "First argument to String.prototype.includes must not be a regular expression") |> ignore
            let str = stringOf thisArg
            let needle = stringOf searchArg
            let len = JsHeap.stringLength str
            let start = clamp 0L len (toIntegerOr 0L positionArg)
            JsHeap.bool (findFrom str needle start false >= 0L)

        and stringConcat (thisArg: JsHeap.Value) =
            let args = JsArgs.current()
            let argc = JsArgs.count args
            let parts = JsHeap.newArray 0L
            JsHeap.arrayPush parts (stringOf thisArg) |> ignore
            let mutable i = 0L
            while i < argc do
                JsHeap.arrayPush parts (stringOf (JsArgs.at args i)) |> ignore
                i <- i + 1L
            if argc = 0L then JsHeap.arrayGetIndex parts 0L else joinParts parts

        and stringRepeat (thisArg: JsHeap.Value) (countArg: JsHeap.Value) =
            let str = stringOf thisArg
            // Infinity is invalid even for an empty string; a large finite
            // count is not. Keep the original bits without coercing twice.
            let bits = JsHeap.float64Bits countArg
            let repeatCount = integerBits 0L bits
            let len = JsHeap.stringLength str
            if repeatCount < 0L || bits = 9218868437227405312L then
                throwInvalidStringLength ()
            elif repeatCount = 0L || len = 0L then
                emptyString()
            elif repeatCount > maxStringLength () / len then
                throwInvalidStringLength ()
            else
                repeatFill str (repeatCount * len)

        /// `count` code units of `fill` over and over, in one allocation (the result of
        /// appending one code unit at a time was copied at every step).
        and repeatFill (fill: JsHeap.Value) (count: int64) =
            let fillLen = JsHeap.stringLength fill
            if fillLen = 0L || count <= 0L then
                emptyString()
            elif count > maxStringLength () then
                throwInvalidStringLength ()
            else
                JsHeap.stringRepeatFill fill count

        and stringPadStart (thisArg: JsHeap.Value) (targetArg: JsHeap.Value) (fillArg: JsHeap.Value) =
            let str = stringOf thisArg
            let len = JsHeap.stringLength str
            let target = toIntegerOr 0L targetArg
            if target <= len then
                str
            else
                let fill = if isUndefined fillArg then spaceString() else stringOf fillArg
                let pad = repeatFill fill (target - len)
                JsHeap.concat pad str

        and stringPadEnd (thisArg: JsHeap.Value) (targetArg: JsHeap.Value) (fillArg: JsHeap.Value) =
            let str = stringOf thisArg
            let len = JsHeap.stringLength str
            let target = toIntegerOr 0L targetArg
            if target <= len then
                str
            else
                let fill = if isUndefined fillArg then spaceString() else stringOf fillArg
                let pad = repeatFill fill (target - len)
                JsHeap.concat str pad

        and typeError (message: JsHeap.Value) =
            let error =
                JsHeap.newObjectWithPrototype
                    (JsHeap.runtimeContextGet Js.QuoteLang.CoroutineLayout.ContextSlot.typeErrorPrototype)
            JsHeap.defineOwnData error (JsHeap.nameLiteral "message") message |> ignore
            error

        and validateLocaleTag (locale: JsHeap.Value) =
            let kind = JsHeap.kind locale
            if kind <> JsHeap.ValueKind.string && kind <> JsHeap.ValueKind.object
               && kind <> JsHeap.ValueKind.array && kind <> JsHeap.ValueKind.function_ && not (isRegex locale) then
                JsHeap.throwValue (typeError (JsHeap.stringLiteral "Locale must be a string or an object"))
            else
                let text = stringOf locale
                if JsHeap.localeTagIsValid text <> 0L then text
                else
                    let ctor = JsHeap.get (JsHeap.globalThis()) (JsHeap.nameLiteral "RangeError")
                    JsHeap.throwValue (JsHeap.call1 ctor (JsHeap.undefined()) (JsHeap.stringLiteral "Invalid language tag"))

        and firstCaseLocale (locales: JsHeap.Value) =
            if isUndefined locales then JsHeap.undefined()
            elif not (usable locales) then
                JsHeap.throwValue (typeError (JsHeap.stringLiteral "Locales cannot be null"))
            elif JsHeap.kind locales = JsHeap.ValueKind.string then validateLocaleTag locales
            else
                let lengthValue = JsHeap.getInvokingAccessors locales (JsHeap.nameLiteral "length")
                let bits = JsHeap.float64Bits lengthValue
                let exponent = (bits &&& 9218868437227405312L) >>> 52
                let limit = 9007199254740991L
                let length =
                    if bits < 0L || (exponent = 2047L && (bits &&& 4503599627370495L) <> 0L) then 0L
                    elif exponent >= 1076L then limit
                    else Float.toInt bits
                let array = JsHeap.kind locales = JsHeap.ValueKind.array
                let mutable first = JsHeap.undefined()
                let mutable i = 0L
                while i < length do
                    if array && JsHeap.arrayHasIndex locales i then
                        let tag = validateLocaleTag (JsHeap.arrayGetIndex locales i)
                        if isUndefined first then first <- tag
                    else
                        let index =
                            if i <= 268435455L then JsHeap.int i
                            else JsHeap.numberFromFloat64Bits (Float.fromInt i)
                        let key = stringOf index
                        let holder = if array then JsHeap.prototypeOf locales else locales
                        if usable holder && JsHeap.hasByValue holder key = JsHeap.bool true then
                            let item =
                                if array then JsHeap.getFromPrototypeByString holder locales key
                                else JsHeap.getByStringInvokingAccessors locales key
                            let tag = validateLocaleTag item
                            if isUndefined first then first <- tag
                    i <- i + 1L
                first

        and stringCase (thisArg: JsHeap.Value) (locales: JsHeap.Value) (upper: bool) =
            let source = requireString thisArg
            let locale = firstCaseLocale locales
            // Only the root locale has the ASCII fast path (e.g. Turkish i).
            // ICU needs the whole string for contextual mappings such as final sigma.
            let size = JsHeap.stringLength source
            let mutable i = 0L
            if isUndefined locale then
                while i < size && JsHeap.stringCharCodeAt source i < 128L do
                    i <- i + 1L
            if size = 0L then source
            elif i = size then
                if upper then JsHeap.stringAsciiUpper source else JsHeap.stringAsciiLower source
            else
                let len =
                    if upper then JsHeap.stringLocaleUpper source locale (JsHeap.undefined())
                    else JsHeap.stringLocaleLower source locale (JsHeap.undefined())
                if len < 0L || len > maxStringLength() then throwInvalidStringLength()
                elif len = 0L then emptyString()
                else
                    let result = JsHeap.stringAllocate len
                    let written =
                        if upper then JsHeap.stringLocaleUpper source locale result
                        else JsHeap.stringLocaleLower source locale result
                    if written = len then result else throwInvalidStringLength()

        and stringToUpperCase (thisArg: JsHeap.Value) =
            stringCase thisArg (JsHeap.undefined()) true

        and stringToLowerCase (thisArg: JsHeap.Value) =
            stringCase thisArg (JsHeap.undefined()) false

        and stringToLocaleUpperCase (thisArg: JsHeap.Value) (locales: JsHeap.Value) =
            stringCase thisArg locales true

        and stringToLocaleLowerCase (thisArg: JsHeap.Value) (locales: JsHeap.Value) =
            stringCase thisArg locales false

        and stringLocaleCompare (thisArg: JsHeap.Value) (other: JsHeap.Value) =
            if not (usable thisArg) then
                JsHeap.throwValue (typeError (JsHeap.stringLiteral "String.prototype.localeCompare called on null or undefined"))
            else
                let left = stringOf thisArg
                let right = stringOf other
                JsHeap.int (JsHeap.stringCollate left right)

        /// thisStringValue: a string, or a String wrapper's [[StringData]]. The native
        /// toString read any receiver as a string's bytes.
        and thisStringValue (thisArg: JsHeap.Value) =
            if JsHeap.kind thisArg = JsHeap.ValueKind.string then thisArg
            else
                let stored =
                    if JsHeap.kind thisArg = JsHeap.ValueKind.object then
                        JsHeap.hiddenGet thisArg JsHeap.HiddenSlot.primitiveValue
                    else JsHeap.undefined()
                if JsHeap.kind stored = JsHeap.ValueKind.string then stored
                else
                    JsHeap.throwValue
                        (typeError (JsHeap.stringLiteral "String.prototype.toString requires that 'this' be a String"))

        and iteratorIdentity (thisArg: JsHeap.Value) =
            thisArg

        /// The iteration intrinsics array (JsHeap.IteratorIntrinsic), created with
        /// %IteratorPrototype% by whichever runtime module runs first.
        and iteratorIntrinsics () =
            let existing = JsHeap.runtimeContextGet JsHeap.RuntimeContextSlot.iteratorIntrinsics
            if JsHeap.kind existing = JsHeap.ValueKind.array then
                existing
            else
                let created = JsHeap.newArray JsHeap.IteratorIntrinsic.count
                let mutable i = 0L
                while i < JsHeap.IteratorIntrinsic.count do
                    JsHeap.arraySet created i (JsHeap.undefined()) |> ignore
                    i <- i + 1L
                let prototype = JsHeap.newObject()
                JsHeap.defineOwnData prototype (JsHeap.nameLiteral "@@1")
                    (JsHeap.functionValue iteratorIdentity (JsHeap.nameLiteral "[Symbol.iterator]")) |> ignore
                JsHeap.setOwnPropertyFlagsByValue prototype (JsHeap.stringLiteral "@@1") 5L |> ignore
                JsHeap.arraySet created JsHeap.IteratorIntrinsic.iteratorPrototype prototype |> ignore
                JsHeap.runtimeContextSet JsHeap.RuntimeContextSlot.iteratorIntrinsics created |> ignore
                created

        and intrinsic (index: int64) =
            JsHeap.arrayGetIndex (iteratorIntrinsics ()) index

        and iteratorPrototype () =
            intrinsic JsHeap.IteratorIntrinsic.iteratorPrototype

        and iteratorResult (value: JsHeap.Value) (done_: bool) =
            let result = JsHeap.newObject()
            JsHeap.defineOwnData result (JsHeap.nameLiteral "value") value |> ignore
            JsHeap.defineOwnData result (JsHeap.nameLiteral "done") (JsHeap.bool done_) |> ignore
            result

        and iteratorKindOf (iterator: JsHeap.Value) =
            if JsHeap.kind iterator = JsHeap.ValueKind.object then
                let kindValue = JsHeap.hiddenGet iterator JsHeap.HiddenSlot.iteratorKind
                if JsHeap.kind kindValue = JsHeap.ValueKind.number then JsHeap.intValue kindValue else 0L
            else
                0L

        /// String.prototype[Symbol.iterator]: a String Iterator over the code points
        /// of ToString(this).
        and stringIterator (thisArg: JsHeap.Value) =
            if not (usable thisArg) then
                JsHeap.throwValue (typeError (JsHeap.stringLiteral "String.prototype[Symbol.iterator] called on null or undefined"))
            else
                let iterator =
                    JsHeap.newObjectWithPrototype
                        (intrinsic JsHeap.IteratorIntrinsic.stringIteratorPrototype)
                JsHeap.hiddenSet iterator JsHeap.HiddenSlot.iteratorSource (stringOf thisArg) |> ignore
                JsHeap.hiddenSet iterator JsHeap.HiddenSlot.iteratorIndex (JsHeap.int 0L) |> ignore
                JsHeap.hiddenSet iterator JsHeap.HiddenSlot.iteratorKind (JsHeap.int 31L) |> ignore
                iterator

        /// %StringIteratorPrototype%.next: one code point per step (a surrogate pair
        /// is one element, a lone surrogate is yielded alone).
        and stringIteratorNext (thisArg: JsHeap.Value) =
            if iteratorKindOf thisArg <> 31L then
                JsHeap.throwValue (typeError (JsHeap.stringLiteral "next method called on incompatible receiver"))
            else
                let str = JsHeap.hiddenGet thisArg JsHeap.HiddenSlot.iteratorSource
                if JsHeap.kind str <> JsHeap.ValueKind.string then
                    iteratorResult (JsHeap.undefined()) true
                else
                    let index = JsHeap.intValue (JsHeap.hiddenGet thisArg JsHeap.HiddenSlot.iteratorIndex)
                    let len = JsHeap.stringLength str
                    if index < len then
                        let first = JsHeap.stringCharCodeAt str index
                        let units =
                            if first >= 55296L && first <= 56319L && index + 1L < len then
                                let second = JsHeap.stringCharCodeAt str (index + 1L)
                                if second >= 56320L && second <= 57343L then 2L else 1L
                            else
                                1L
                        JsHeap.hiddenSet thisArg JsHeap.HiddenSlot.iteratorIndex (JsHeap.int (index + units)) |> ignore
                        iteratorResult (JsHeap.stringSlice str index units) false
                    else
                        JsHeap.hiddenSet thisArg JsHeap.HiddenSlot.iteratorSource (JsHeap.undefined()) |> ignore
                        iteratorResult (JsHeap.undefined()) true

        and charFromCodeArg (arg: JsHeap.Value) =
            let expMask = 9218868437227405312L
            let bits = JsHeap.float64Bits arg
            let code =
                if (bits &&& expMask) = expMask then
                    0L
                else
                    (Float.toInt bits) &&& 65535L
            JsHeap.stringFromCodeUnit code

        and stringFromCharCode (_thisArg: JsHeap.Value) =
            let args = JsArgs.current()
            let argc = JsArgs.count args
            if argc = 0L then
                emptyString()
            elif argc = 1L then
                charFromCodeArg (JsArgs.at args 0L)
            elif argc = 2L then
                let c0 = charFromCodeArg (JsArgs.at args 0L)
                let c1 = charFromCodeArg (JsArgs.at args 1L)
                JsHeap.concat c0 c1
            elif argc = 3L then
                let c0 = charFromCodeArg (JsArgs.at args 0L)
                let c1 = charFromCodeArg (JsArgs.at args 1L)
                let c2 = charFromCodeArg (JsArgs.at args 2L)
                JsHeap.concat (JsHeap.concat c0 c1) c2
            elif argc = 4L then
                let c0 = charFromCodeArg (JsArgs.at args 0L)
                let c1 = charFromCodeArg (JsArgs.at args 1L)
                let c2 = charFromCodeArg (JsArgs.at args 2L)
                let c3 = charFromCodeArg (JsArgs.at args 3L)
                JsHeap.concat (JsHeap.concat c0 c1) (JsHeap.concat c2 c3)
            else
                let parts = JsHeap.newArray argc
                let mutable i = 0L
                while i < argc do
                    JsHeap.arraySet parts i (charFromCodeArg (JsArgs.at args i)) |> ignore
                    i <- i + 1L
                joinParts parts

        let stringProto = JsHeap.intrinsicStringPrototype()
        if usable stringProto then
            // String(x) converts as the native constructor does (symbols included);
            // `new String(x)` makes the receiver `new` created with String.prototype a
            // wrapper: [[StringData]] and its own length.
            let nativeStringCtor = JsHeap.get (JsHeap.globalThis()) (JsHeap.nameLiteral "String")
            let stringConstructor (thisArg: JsHeap.Value) (value: JsHeap.Value) =
                let text =
                    if JsArgs.count (JsArgs.current()) = 0L then JsHeap.stringLiteral ""
                    else JsHeap.call1 nativeStringCtor (JsHeap.undefined()) value
                if JsHeap.kind thisArg = JsHeap.ValueKind.object
                   && JsHeap.prototypeOf thisArg = JsHeap.intrinsicStringPrototype()
                   && JsHeap.kind (JsHeap.hiddenGet thisArg JsHeap.HiddenSlot.primitiveValue) = JsHeap.ValueKind.undefined then
                    let text = if JsHeap.kind text = JsHeap.ValueKind.string then text else JsHeap.toString text
                    JsHeap.hiddenSet thisArg JsHeap.HiddenSlot.primitiveValue text |> ignore
                    JsObjectDef.ofValue<StringPrototypeBrand> thisArg
                    |> JsObjectDef.defineProperty (JsHeap.nameLiteral "length") (JsHeap.int (JsHeap.stringLength text)) false false false
                    |> ignore
                    thisArg
                else text
            let stringCtor = JsHeap.constructorValue stringConstructor (JsHeap.nameLiteral "String")
            JsObjectDef.ofValue<StringConstructorBrand> stringCtor
            |> JsObjectDef.defineProperty (JsHeap.nameLiteral "prototype") stringProto false false false
            |> ignore
            // The constructor's own static methods (String.raw, fromCodePoint, ...) carry over.
            let statics = JsHeap.ownStringKeys nativeStringCtor
            let mutable si = 0L
            while si < JsHeap.arrayLength statics do
                let key = JsHeap.arrayGet statics si
                let keyText = JsHeap.toString key
                if JsHeap.strictEquals keyText (JsHeap.stringLiteral "prototype") = JsHeap.bool false
                   && JsHeap.strictEquals keyText (JsHeap.stringLiteral "length") = JsHeap.bool false
                   && JsHeap.strictEquals keyText (JsHeap.stringLiteral "name") = JsHeap.bool false then
                    JsHeap.setByValue stringCtor key (JsHeap.getByValue nativeStringCtor key) |> ignore
                si <- si + 1L
            JsHeap.defineOwnData (JsHeap.globalThis()) (JsHeap.nameLiteral "String") stringCtor |> ignore
            JsHeap.setGlobal (JsHeap.nameLiteral "String") stringCtor |> ignore
            JsObjectDef.ofValue<StringPrototypeBrand> stringProto
                |> JsObjectDef.defineProperty (JsHeap.nameLiteral "constructor") stringCtor true false true
                |> JsObjectDef.defineNamedMethod
                    (JsHeap.nameLiteral "toString")
                    (JsHeap.nameLiteral "String.prototype.toString")
                    thisStringValue
                |> JsObjectDef.defineNamedMethod
                    (JsHeap.nameLiteral "valueOf")
                    (JsHeap.nameLiteral "String.prototype.valueOf")
                    thisStringValue
                |> JsObjectDef.defineNamedMethod
                    (JsHeap.nameLiteral "at")
                    (JsHeap.nameLiteral "String.prototype.at")
                    stringAt
                |> JsObjectDef.defineNamedMethod
                    (JsHeap.nameLiteral "charAt")
                    (JsHeap.nameLiteral "String.prototype.charAt")
                    stringCharAt
                |> JsObjectDef.defineNamedMethod
                    (JsHeap.nameLiteral "charCodeAt")
                    (JsHeap.nameLiteral "String.prototype.charCodeAt")
                    stringCharCodeAt
                |> JsObjectDef.defineNamedMethod
                    (JsHeap.nameLiteral "codePointAt")
                    (JsHeap.nameLiteral "String.prototype.codePointAt")
                    stringCodePointAt
                |> JsObjectDef.defineNamedMethod
                    (JsHeap.nameLiteral "isWellFormed")
                    (JsHeap.nameLiteral "String.prototype.isWellFormed")
                    stringIsWellFormed
                |> JsObjectDef.defineNamedMethod
                    (JsHeap.nameLiteral "toWellFormed")
                    (JsHeap.nameLiteral "String.prototype.toWellFormed")
                    stringToWellFormed
                |> JsObjectDef.defineNamedMethod
                    (JsHeap.nameLiteral "substring")
                    (JsHeap.nameLiteral "String.prototype.substring")
                    stringSubstring
                |> JsObjectDef.defineNamedMethod
                    (JsHeap.nameLiteral "slice")
                    (JsHeap.nameLiteral "String.prototype.slice")
                    stringSlice
                |> JsObjectDef.defineNamedMethod
                    (JsHeap.nameLiteral "substr")
                    (JsHeap.nameLiteral "String.prototype.substr")
                    stringSubstr
                |> JsObjectDef.defineNamedMethod
                    (JsHeap.nameLiteral "indexOf")
                    (JsHeap.nameLiteral "String.prototype.indexOf")
                    stringIndexOf
                |> JsObjectDef.defineNamedMethod
                    (JsHeap.nameLiteral "lastIndexOf")
                    (JsHeap.nameLiteral "String.prototype.lastIndexOf")
                    stringLastIndexOf
                |> JsObjectDef.defineNamedMethod
                    (JsHeap.nameLiteral "toUpperCase")
                    (JsHeap.nameLiteral "String.prototype.toUpperCase")
                    stringToUpperCase
                |> JsObjectDef.defineNamedMethod
                    (JsHeap.nameLiteral "toLowerCase")
                    (JsHeap.nameLiteral "String.prototype.toLowerCase")
                    stringToLowerCase
                |> JsObjectDef.defineNamedMethod
                    (JsHeap.nameLiteral "toLocaleUpperCase")
                    (JsHeap.nameLiteral "String.prototype.toLocaleUpperCase")
                    stringToLocaleUpperCase
                |> JsObjectDef.defineNamedMethod
                    (JsHeap.nameLiteral "toLocaleLowerCase")
                    (JsHeap.nameLiteral "String.prototype.toLocaleLowerCase")
                    stringToLocaleLowerCase
                |> JsObjectDef.defineNamedMethod
                    (JsHeap.nameLiteral "localeCompare")
                    (JsHeap.nameLiteral "String.prototype.localeCompare")
                    stringLocaleCompare
                |> JsObjectDef.defineNamedMethod
                    (JsHeap.nameLiteral "trim")
                    (JsHeap.nameLiteral "String.prototype.trim")
                    stringTrim
                |> JsObjectDef.defineNamedMethod
                    (JsHeap.nameLiteral "trimStart")
                    (JsHeap.nameLiteral "String.prototype.trimStart")
                    stringTrimStart
                |> JsObjectDef.defineNamedMethod
                    (JsHeap.nameLiteral "trimLeft")
                    (JsHeap.nameLiteral "String.prototype.trimLeft")
                    stringTrimStart
                |> JsObjectDef.defineNamedMethod
                    (JsHeap.nameLiteral "trimEnd")
                    (JsHeap.nameLiteral "String.prototype.trimEnd")
                    stringTrimEnd
                |> JsObjectDef.defineNamedMethod
                    (JsHeap.nameLiteral "trimRight")
                    (JsHeap.nameLiteral "String.prototype.trimRight")
                    stringTrimEnd
                |> JsObjectDef.defineNamedMethod
                    (JsHeap.nameLiteral "startsWith")
                    (JsHeap.nameLiteral "String.prototype.startsWith")
                    stringStartsWith
                |> JsObjectDef.defineNamedMethod
                    (JsHeap.nameLiteral "endsWith")
                    (JsHeap.nameLiteral "String.prototype.endsWith")
                    stringEndsWith
                |> JsObjectDef.defineNamedMethod
                    (JsHeap.nameLiteral "includes")
                    (JsHeap.nameLiteral "String.prototype.includes")
                    stringIncludes
                |> JsObjectDef.defineNamedMethod
                    (JsHeap.nameLiteral "concat")
                    (JsHeap.nameLiteral "String.prototype.concat")
                    stringConcat
                |> JsObjectDef.defineNamedMethod
                    (JsHeap.nameLiteral "repeat")
                    (JsHeap.nameLiteral "String.prototype.repeat")
                    stringRepeat
                |> JsObjectDef.defineNamedMethod
                    (JsHeap.nameLiteral "padStart")
                    (JsHeap.nameLiteral "String.prototype.padStart")
                    stringPadStart
                |> JsObjectDef.defineNamedMethod
                    (JsHeap.nameLiteral "padEnd")
                    (JsHeap.nameLiteral "String.prototype.padEnd")
                    stringPadEnd
                |> ignore

            // String.prototype[Symbol.iterator] and %StringIteratorPrototype%. The
            // functions installed here are remembered on %IteratorPrototype% so the
            // iteration protocol can tell that string iteration has not been replaced.
            let intrinsics = iteratorIntrinsics ()
            let stringIteratorFn = JsHeap.functionValue stringIterator (JsHeap.nameLiteral "[Symbol.iterator]")
            let stringIteratorNextFn = JsHeap.functionValue stringIteratorNext (JsHeap.nameLiteral "next")
            let stringIteratorProto = JsHeap.newObjectWithPrototype (iteratorPrototype ())
            JsObjectDef.ofValue<StringIteratorPrototypeBrand> stringIteratorProto
                |> JsObjectDef.defineProperty (JsHeap.nameLiteral "next") stringIteratorNextFn true false true
                |> JsObjectDef.defineProperty
                    (JsHeap.nameLiteral "@@3")
                    (JsHeap.stringLiteral "String Iterator")
                    false
                    false
                    true
                |> JsObjectDef.value
                |> ignore
            JsHeap.arraySet intrinsics JsHeap.IteratorIntrinsic.stringIteratorPrototype stringIteratorProto |> ignore
            JsHeap.arraySet intrinsics JsHeap.IteratorIntrinsic.stringIteratorFunction stringIteratorFn |> ignore
            JsHeap.arraySet intrinsics JsHeap.IteratorIntrinsic.stringIteratorNext stringIteratorNextFn |> ignore
            JsObjectDef.ofValue<StringPrototypeBrand> stringProto
                |> JsObjectDef.defineProperty (JsHeap.nameLiteral "@@1") stringIteratorFn true false true
                |> JsObjectDef.value
                |> ignore
            let stringCtor = JsHeap.get (JsHeap.globalThis()) (JsHeap.nameLiteral "String")
            if usable stringCtor then
                JsObjectDef.ofValue<StringConstructorBrand> stringCtor
                    |> JsObjectDef.defineNamedMethod
                        (JsHeap.nameLiteral "fromCharCode")
                        (JsHeap.nameLiteral "String.fromCharCode")
                        stringFromCharCode
                    |> ignore
            stringProto
        else
            JsHeap.undefined()
    @>

/// Installed after the realm's symbols and RegExp.prototype.exec. Capture their
/// identities, not the mutable global bindings. String methods perform GetMethod
/// before ToString; the symbol methods below are also callable on their own.
let regExpMethodsQuotation : Expr<JsHeap.Value> =
    <@
        let globalObj = JsHeap.globalThis()
        let symbols = JsHeap.get globalObj (JsHeap.nameLiteral "Symbol")
        let matchKey = JsHeap.get symbols (JsHeap.nameLiteral "match")
        let matchAllKey = JsHeap.get symbols (JsHeap.nameLiteral "matchAll")
        let replaceKey = JsHeap.get symbols (JsHeap.nameLiteral "replace")
        let searchKey = JsHeap.get symbols (JsHeap.nameLiteral "search")
        let splitKey = JsHeap.get symbols (JsHeap.nameLiteral "split")
        let speciesKey = JsHeap.get symbols (JsHeap.nameLiteral "species")
        let regExpCtor = JsHeap.get globalObj (JsHeap.nameLiteral "RegExp")
        let regExpProto = JsHeap.get regExpCtor (JsHeap.nameLiteral "prototype")
        let builtinExec = JsHeap.get regExpProto (JsHeap.nameLiteral "exec")
        let construct = JsHeap.get (JsHeap.get globalObj (JsHeap.nameLiteral "Reflect")) (JsHeap.nameLiteral "construct")

        let rec typeError (message: JsHeap.Value) =
            let error = JsHeap.newObjectWithPrototype (JsHeap.runtimeContextGet Js.QuoteLang.CoroutineLayout.ContextSlot.typeErrorPrototype)
            JsHeap.defineOwnData error (JsHeap.nameLiteral "message") message |> ignore
            JsHeap.throwValue error

        and nullish (value: JsHeap.Value) =
            value = JsHeap.undefined() || value = JsHeap.null_()

        and callable (value: JsHeap.Value) =
            (%JsHeap.isCallableQuotation) value

        and isRegex (value: JsHeap.Value) =
            JsHeap.isRegex value = JsHeap.bool true

        and isObject (value: JsHeap.Value) =
            let kind = JsHeap.kind value
            kind = JsHeap.ValueKind.object || kind = JsHeap.ValueKind.function_ || kind = JsHeap.ValueKind.array || isRegex value

        and inputString (rx: JsHeap.Value) (input: JsHeap.Value) =
            if isObject rx then JsHeap.toString input
            else typeError (JsHeap.stringLiteral "RegExp method called on non-object")

        and findFrom (text: JsHeap.Value) (needle: JsHeap.Value) (start: int64) =
            (%findFromQuotation) text needle start false

        and hasFlag (flags: JsHeap.Value) (flag: JsHeap.Value) =
            findFrom flags flag 0L >= 0L

        and fullUnicode (flags: JsHeap.Value) =
            hasFlag flags (JsHeap.stringLiteral "u") || hasFlag flags (JsHeap.stringLiteral "v")

        and lengthOf (value: JsHeap.Value) =
            let bits = JsHeap.float64Bits value
            let exponent = (bits >>> 52) &&& 2047L
            if bits < 0L || (exponent = 2047L && bits &&& 4503599627370495L <> 0L) then 0L
            elif exponent >= 1076L then 9007199254740991L
            else Float.toInt bits

        and indexValue (index: int64) =
            if index <= 268435455L then JsHeap.int index
            else JsHeap.numberFromFloat64Bits (Float.fromInt index)

        and advance (str: JsHeap.Value) (pos: int64) (unicode: bool) =
            if unicode && pos + 1L < JsHeap.stringLength str then
                let c = JsHeap.stringCharCodeAt str pos
                if c >= 55296L && c <= 56319L then
                    let d = JsHeap.stringCharCodeAt str (pos + 1L)
                    if d >= 56320L && d <= 57343L then pos + 2L else pos + 1L
                else pos + 1L
            else pos + 1L

        and lastIndex (rx: JsHeap.Value) =
            JsHeap.getInvokingAccessors rx (JsHeap.nameLiteral "lastIndex")

        and setLastIndex (rx: JsHeap.Value) (value: JsHeap.Value) =
            if isRegex rx && JsHeap.obj_integrity_level rx >= 3L then
                typeError (JsHeap.stringLiteral "Cannot assign to read only property 'lastIndex'") |> ignore
            JsHeap.set rx (JsHeap.nameLiteral "lastIndex") value |> ignore

        // RegExpExec: only a branded RegExp can fall back to the builtin. Read
        // exec afresh on each iteration; even looking it up can run user code.
        and execMethod (rx: JsHeap.Value) =
            let fn = JsHeap.getInvokingAccessors rx (JsHeap.nameLiteral "exec")
            if callable fn then fn
            elif isRegex rx then builtinExec
            else typeError (JsHeap.stringLiteral "RegExp exec is not callable")

        and exec (fn: JsHeap.Value) (rx: JsHeap.Value) (str: JsHeap.Value) =
            let result = JsHeap.call1 fn rx str
            if result = JsHeap.null_() || isObject result then result
            else typeError (JsHeap.stringLiteral "RegExp exec must return an object or null")

        and regexTest (rx: JsHeap.Value) (input: JsHeap.Value) =
            let str = inputString rx input
            let fn = execMethod rx
            if fn = builtinExec && isRegex rx then
                if JsHeap.intValue (JsHeap.regexGetFlagsBits rx) &&& 17L <> 0L && JsHeap.obj_integrity_level rx >= 3L then
                    typeError (JsHeap.stringLiteral "Cannot assign to read only property 'lastIndex'")
                else JsHeap.regexTest rx str
            else JsHeap.bool (exec fn rx str <> JsHeap.null_())

        and regexSearch (rx: JsHeap.Value) (input: JsHeap.Value) =
            let str = inputString rx input
            let saved = lastIndex rx
            if JsHeap.sameValue saved (JsHeap.int 0L) <> JsHeap.bool true then setLastIndex rx (JsHeap.int 0L)
            let fn = execMethod rx
            // The native search can elide the match array and both cursor
            // writes only when the lookup left the cursor at zero.
            if fn = builtinExec && isRegex rx && JsHeap.regexGetLastIndex rx = JsHeap.int 0L
               && JsHeap.obj_integrity_level rx < 3L then
                let index = JsHeap.strSearchRegex str rx
                if saved <> JsHeap.int 0L then setLastIndex rx saved
                index
            else
                let result = exec fn rx str
                if JsHeap.sameValue (lastIndex rx) saved <> JsHeap.bool true then setLastIndex rx saved
                if result = JsHeap.null_() then JsHeap.int -1L
                else JsHeap.getInvokingAccessors result (JsHeap.nameLiteral "index")

        and captureAt (result: JsHeap.Value) (i: int64) =
            JsHeap.getByStringInvokingAccessors result (indexValue i)

        // Raw Get returns the accessor marker without invoking a getter. Only
        // a data property containing the original exec permits a whole loop
        // with no observable JS calls and no match-array expandos.
        and nativeGlobal (rx: JsHeap.Value) =
            isRegex rx && JsHeap.regexIsGlobal rx = JsHeap.bool true
            && JsHeap.get rx (JsHeap.nameLiteral "exec") = builtinExec

        and nativeMatches (rx: JsHeap.Value) (str: JsHeap.Value) (unicode: bool) (literal: JsHeap.Value) =
            setLastIndex rx (JsHeap.int 0L)
            let replace = literal <> JsHeap.undefined()
            let mutable parts = JsHeap.null_()
            let mutable start = 0L
            let mutable cursor = 0L
            let len = JsHeap.stringLength str
            while cursor <= len do
                let result = JsHeap.regexExecFrom rx str (JsHeap.int cursor)
                if result = JsHeap.null_() then cursor <- len + 1L
                else
                    let pos = JsHeap.regex_exec_index ()
                    let matched = JsHeap.arrayGetIndex result 0L
                    let size = JsHeap.stringLength matched
                    if parts = JsHeap.null_() then parts <- JsHeap.newArray 0L
                    if replace then
                        if pos > start then JsHeap.arrayPush parts (slice str start pos) |> ignore
                        JsHeap.arrayPush parts literal |> ignore
                        start <- pos + size
                    else JsHeap.arrayPush parts matched |> ignore
                    cursor <- if size = 0L then advance str pos unicode else pos + size
            JsHeap.regexSetLastIndex rx (JsHeap.int 0L) |> ignore
            if not replace then parts
            elif parts = JsHeap.null_() then str
            else
                if start < len then JsHeap.arrayPush parts (slice str start len) |> ignore
                join parts

        // @@match returns the strings. @@replace retains the actual result
        // objects until matching has finished, before calling any replacer.
        and globalMatches (rx: JsHeap.Value) (str: JsHeap.Value) (unicode: bool) (replace: bool) =
            setLastIndex rx (JsHeap.int 0L)
            let mutable results = JsHeap.null_()
            let mutable more = true
            while more do
                let result = exec (execMethod rx) rx str
                if result = JsHeap.null_() then more <- false
                else
                    let matched = JsHeap.toString (captureAt result 0L)
                    if results = JsHeap.null_() then results <- JsHeap.newArray 0L
                    JsHeap.arrayPush results (if replace then result else matched) |> ignore
                    if JsHeap.stringLength matched = 0L then
                        let index = lengthOf (lastIndex rx)
                        setLastIndex rx (indexValue (advance str index unicode))
            results

        and regexMatch (rx: JsHeap.Value) (input: JsHeap.Value) =
            let str = inputString rx input
            let flags = JsHeap.toString (JsHeap.getInvokingAccessors rx (JsHeap.nameLiteral "flags"))
            if not (hasFlag flags (JsHeap.stringLiteral "g")) then exec (execMethod rx) rx str
            elif nativeGlobal rx then nativeMatches rx str (fullUnicode flags) (JsHeap.undefined())
            else globalMatches rx str (fullUnicode flags) false

        and getMethod (target: JsHeap.Value) (key: JsHeap.Value) =
            let fn =
                if nullish target then JsHeap.undefined()
                else JsHeap.getByStringInvokingAccessors target key
            if nullish fn then JsHeap.undefined()
            elif callable fn then fn
            else typeError (JsHeap.stringLiteral "RegExp symbol method is not callable")

        and requireStringReceiver (value: JsHeap.Value) =
            if nullish value then typeError (JsHeap.stringLiteral "String method called on null or undefined") |> ignore

        and requireGlobal (pattern: JsHeap.Value) =
            if isObject pattern then
                let matcher = JsHeap.getByStringInvokingAccessors pattern matchKey
                let regex = if matcher = JsHeap.undefined() then isRegex pattern else (%truthyQuotation) matcher
                if regex then
                    let flags = JsHeap.getInvokingAccessors pattern (JsHeap.nameLiteral "flags")
                    if nullish flags || not (hasFlag (JsHeap.toString flags) (JsHeap.stringLiteral "g")) then
                        typeError (JsHeap.stringLiteral "String method requires a global RegExp") |> ignore

        and dispatchPattern (receiver: JsHeap.Value) (pattern: JsHeap.Value) (key: JsHeap.Value) (all: bool) =
            requireStringReceiver receiver
            if all then requireGlobal pattern
            let fn = getMethod pattern key
            if callable fn then JsHeap.call1 fn pattern receiver
            else
                let str = JsHeap.toString receiver
                let source = if pattern = JsHeap.undefined() then pattern else JsHeap.toString pattern
                let flags = if all then JsHeap.stringLiteral "g" else JsHeap.stringLiteral ""
                let rx = JsHeap.call2 regExpCtor (JsHeap.undefined()) source flags
                let hook = getMethod rx key
                if callable hook then JsHeap.call1 hook rx str
                else typeError (JsHeap.stringLiteral "Missing RegExp symbol method")

        and stringMatch (receiver: JsHeap.Value) (pattern: JsHeap.Value) =
            dispatchPattern receiver pattern matchKey false

        and stringMatchAll (receiver: JsHeap.Value) (pattern: JsHeap.Value) =
            dispatchPattern receiver pattern matchAllKey true

        and stringSearch (receiver: JsHeap.Value) (pattern: JsHeap.Value) =
            dispatchPattern receiver pattern searchKey false

        and replacementValue (value: JsHeap.Value) =
            if callable value then value else JsHeap.toString value

        and join (parts: JsHeap.Value) =
            JsHeap.arrayJoinFast parts (JsHeap.stringLiteral "")

        and slice (str: JsHeap.Value) (start: int64) (finish: int64) =
            if finish > start then JsHeap.stringSlice str start (finish - start)
            else JsHeap.stringLiteral ""

        // GetSubstitution. Captures (when present) have already been coerced,
        // but each $<name> performs its own observable property access.
        and substitution (template: JsHeap.Value) (str: JsHeap.Value) (pos: int64) (matched: JsHeap.Value)
                         (captures: JsHeap.Value) (count: int64) (groups: JsHeap.Value) =
            let dollar = JsHeap.stringLiteral "$"
            let mutable i = findFrom template dollar 0L
            if i < 0L then template
            else
                let parts = JsHeap.newArray 0L
                let len = JsHeap.stringLength template
                let mutable start = 0L
                while i >= 0L && i + 1L < len do
                    let c = JsHeap.stringCharCodeAt template (i + 1L)
                    let mutable finish = i + 2L
                    let mutable value = JsHeap.undefined()
                    let mutable token = true
                    if c = 36L then value <- dollar
                    elif c = 38L then value <- matched
                    elif c = 96L then value <- slice str 0L pos
                    elif c = 39L then value <- slice str (pos + JsHeap.stringLength matched) (JsHeap.stringLength str)
                    elif c = 60L && groups <> JsHeap.undefined() then
                        let close = findFrom template (JsHeap.stringLiteral ">") finish
                        if close < 0L then token <- false
                        else
                            let name = slice template finish close
                            let capture = JsHeap.getByStringInvokingAccessors groups name
                            if capture <> JsHeap.undefined() then value <- JsHeap.toString capture
                            finish <- close + 1L
                    elif c >= 48L && c <= 57L then
                        let mutable n = c - 48L
                        if finish < len then
                            let d = JsHeap.stringCharCodeAt template finish - 48L
                            if d >= 0L && d <= 9L && n * 10L + d <= count then
                                n <- n * 10L + d
                                finish <- finish + 1L
                        if n > 0L && n <= count then value <- JsHeap.arrayGetIndex captures n
                        else token <- false
                    else token <- false
                    if token then
                        if i > start then JsHeap.arrayPush parts (slice template start i) |> ignore
                        if value <> JsHeap.undefined() then JsHeap.arrayPush parts value |> ignore
                        start <- finish
                    i <- findFrom template dollar (if token then finish else i + 1L)
                if start < len then JsHeap.arrayPush parts (slice template start len) |> ignore
                join parts

        and replacement (replacer: JsHeap.Value) (str: JsHeap.Value) (pos: int64) (matched: JsHeap.Value)
                        (result: JsHeap.Value) (count: int64) =
            let functional = callable replacer
            let captures =
                if functional || count > 0L then
                    let args = JsHeap.newArray 0L
                    JsHeap.arrayPush args matched |> ignore
                    let mutable n = 1L
                    while n <= count do
                        let value = captureAt result n
                        JsHeap.arrayPush args (if value = JsHeap.undefined() then value else JsHeap.toString value) |> ignore
                        n <- n + 1L
                    args
                else JsHeap.undefined()
            let groups =
                if result = JsHeap.undefined() then JsHeap.undefined()
                else JsHeap.getInvokingAccessors result (JsHeap.nameLiteral "groups")
            if functional then
                JsHeap.arrayPush captures (JsHeap.int pos) |> ignore
                JsHeap.arrayPush captures str |> ignore
                if groups <> JsHeap.undefined() then JsHeap.arrayPush captures groups |> ignore
                JsHeap.toString (JsHeap.call replacer (JsHeap.undefined()) captures)
            elif groups = JsHeap.null_() then typeError (JsHeap.stringLiteral "RegExp groups cannot be null")
            else substitution replacer str pos matched captures count groups

        and replaceOne (str: JsHeap.Value) (pos: int64) (matched: JsHeap.Value) (text: JsHeap.Value) =
            let suffix = slice str (pos + JsHeap.stringLength matched) (JsHeap.stringLength str)
            JsHeap.concat (JsHeap.concat (slice str 0L pos) text) suffix

        and regexReplace (rx: JsHeap.Value) (input: JsHeap.Value) (value: JsHeap.Value) =
            let str = inputString rx input
            let replacer = replacementValue value
            let flags = JsHeap.toString (JsHeap.getInvokingAccessors rx (JsHeap.nameLiteral "flags"))
            let all = hasFlag flags (JsHeap.stringLiteral "g")
            if all && not (callable replacer) && findFrom replacer (JsHeap.stringLiteral "$") 0L < 0L && nativeGlobal rx then
                nativeMatches rx str (fullUnicode flags) replacer
            else replaceMatches rx str flags all replacer

        and replaceMatches (rx: JsHeap.Value) (str: JsHeap.Value) (flags: JsHeap.Value) (all: bool) (replacer: JsHeap.Value) =
            let matches =
                if all then globalMatches rx str (fullUnicode flags) true
                else exec (execMethod rx) rx str
            if matches = JsHeap.null_() then str
            else
                let len = JsHeap.stringLength str
                let total = if all then JsHeap.arrayLength matches else 1L
                let parts = if total > 1L then JsHeap.newArray 0L else JsHeap.undefined()
                let mutable single = str
                let mutable start = 0L
                let mutable i = 0L
                while i < total do
                    let result = if all then JsHeap.arrayGetIndex matches i else matches
                    let size = lengthOf (JsHeap.getInvokingAccessors result (JsHeap.nameLiteral "length"))
                    let matched = JsHeap.toString (captureAt result 0L)
                    let index = lengthOf (JsHeap.getInvokingAccessors result (JsHeap.nameLiteral "index"))
                    let pos = if index > len then len else index
                    let text = replacement replacer str pos matched result (if size > 0L then size - 1L else 0L)
                    if total = 1L then single <- replaceOne str pos matched text
                    elif pos >= start then
                        JsHeap.arrayPush parts (slice str start pos) |> ignore
                        JsHeap.arrayPush parts text |> ignore
                        start <- pos + JsHeap.stringLength matched
                    i <- i + 1L
                if total = 1L then single
                else
                    if start < len then JsHeap.arrayPush parts (slice str start len) |> ignore
                    join parts

        and dispatchReplace (receiver: JsHeap.Value) (pattern: JsHeap.Value) (value: JsHeap.Value) (all: bool) =
            requireStringReceiver receiver
            if all then requireGlobal pattern
            let fn = getMethod pattern replaceKey
            if callable fn then JsHeap.call2 fn pattern receiver value
            else
                let str = JsHeap.toString receiver
                let search = JsHeap.toString pattern
                let replacer = replacementValue value
                let mutable pos = findFrom str search 0L
                if pos < 0L then str
                elif not all then replaceOne str pos search (replacement replacer str pos search (JsHeap.undefined()) 0L)
                else
                    let size = JsHeap.stringLength search
                    let parts = JsHeap.newArray 0L
                    let mutable start = 0L
                    while pos >= 0L do
                        JsHeap.arrayPush parts (slice str start pos) |> ignore
                        JsHeap.arrayPush parts (replacement replacer str pos search (JsHeap.undefined()) 0L) |> ignore
                        start <- pos + size
                        pos <- findFrom str search (if size = 0L then start + 1L else start)
                    JsHeap.arrayPush parts (slice str start (JsHeap.stringLength str)) |> ignore
                    join parts

        and stringReplace (receiver: JsHeap.Value) (pattern: JsHeap.Value) (value: JsHeap.Value) =
            dispatchReplace receiver pattern value false

        and stringReplaceAll (receiver: JsHeap.Value) (pattern: JsHeap.Value) (value: JsHeap.Value) =
            dispatchReplace receiver pattern value true

        and splitLimit (value: JsHeap.Value) =
            if value = JsHeap.undefined() then 4294967295L
            else
                let bits = JsHeap.float64Bits value
                let exp = (bits >>> 52) &&& 2047L
                if exp = 2047L || exp < 1023L then 0L
                else
                    let m = (bits &&& 4503599627370495L) ||| (1L <<< 52)
                    let e = exp - 1075L
                    let mag =
                        if e >= 64L then 0L
                        elif e >= 0L then m <<< int e
                        else m >>> int (0L - e)
                    (if bits < 0L then 0L - mag else mag) &&& 4294967295L

        and stringSplit (receiver: JsHeap.Value) (separator: JsHeap.Value) (limitArg: JsHeap.Value) =
            requireStringReceiver receiver
            let fn = getMethod separator splitKey
            if callable fn then JsHeap.call2 fn separator receiver limitArg
            else
                let str = JsHeap.toString receiver
                let limit = splitLimit limitArg
                let sep = JsHeap.toString separator
                let result = JsHeap.newArray 0L
                if limit <> 0L then
                    let len = JsHeap.stringLength str
                    let size = JsHeap.stringLength sep
                    if separator = JsHeap.undefined() then JsHeap.arrayPush result str |> ignore
                    elif size = 0L then
                        let mutable i = 0L
                        while i < len && i < limit do
                            JsHeap.arrayPush result (JsHeap.stringSlice str i 1L) |> ignore
                            i <- i + 1L
                    else
                        let mutable start = 0L
                        let mutable pos = findFrom str sep start
                        while pos >= 0L && JsHeap.arrayLength result < limit do
                            JsHeap.arrayPush result (slice str start pos) |> ignore
                            start <- pos + size
                            if JsHeap.arrayLength result < limit then pos <- findFrom str sep start
                        if JsHeap.arrayLength result < limit then JsHeap.arrayPush result (slice str start len) |> ignore
                result

        and splitSpecies (rx: JsHeap.Value) =
            let ctor = JsHeap.getInvokingAccessors rx (JsHeap.nameLiteral "constructor")
            if ctor = JsHeap.undefined() then regExpCtor
            elif not (isObject ctor) then typeError (JsHeap.stringLiteral "RegExp constructor is not an object")
            else
                let species = JsHeap.getByStringInvokingAccessors ctor speciesKey
                if nullish species then regExpCtor
                elif callable species then species
                else typeError (JsHeap.stringLiteral "RegExp species is not a constructor")

        and regexSplit (rx: JsHeap.Value) (input: JsHeap.Value) (limitArg: JsHeap.Value) =
            let str = inputString rx input
            let ctor = splitSpecies rx
            let flags = JsHeap.toString (JsHeap.getInvokingAccessors rx (JsHeap.nameLiteral "flags"))
            let unicode = fullUnicode flags
            let stickyFlags =
                if hasFlag flags (JsHeap.stringLiteral "y") then flags
                else JsHeap.concat flags (JsHeap.stringLiteral "y")
            let splitter =
                if ctor = regExpCtor then JsHeap.call2 ctor (JsHeap.undefined()) rx stickyFlags
                else
                    let args = JsHeap.newArray 2L
                    JsHeap.arraySet args 0L rx |> ignore
                    JsHeap.arraySet args 1L stickyFlags |> ignore
                    JsHeap.call2 construct (JsHeap.undefined()) ctor args
            let limit = splitLimit limitArg
            let pieces = JsHeap.newArray 0L
            if limit > 0L then
                let len = JsHeap.stringLength str
                if len = 0L then
                    if exec (execMethod splitter) splitter str = JsHeap.null_() then JsHeap.arrayPush pieces str |> ignore
                else
                    // A private sticky clone with the intrinsic exec cannot expose
                    // failed probes. Search ahead in the VM rather than calling
                    // back into the JIT once per code unit in that case.
                    let fast = ctor = regExpCtor && not unicode && JsHeap.get regExpProto (JsHeap.nameLiteral "exec") = builtinExec
                    let mutable p = 0L
                    let mutable q = 0L
                    while q < len && JsHeap.arrayLength pieces < limit do
                        let result =
                            if fast then JsHeap.regexExecForSplit splitter str (JsHeap.int q)
                            else
                                setLastIndex splitter (JsHeap.int q)
                                exec (execMethod splitter) splitter str
                        if result = JsHeap.null_() then
                            q <- if fast then len else advance str q unicode
                        else
                            if fast then q <- JsHeap.regex_exec_index ()
                            let finish =
                                if fast then q + JsHeap.stringLength (JsHeap.arrayGetIndex result 0L)
                                else lengthOf (lastIndex splitter)
                            let e = if finish > len then len else finish
                            if q >= len || e = p then q <- advance str q unicode
                            else
                                JsHeap.arrayPush pieces (slice str p q) |> ignore
                                if JsHeap.arrayLength pieces < limit then
                                    let count =
                                        if fast then JsHeap.arrayLength result
                                        else lengthOf (JsHeap.getInvokingAccessors result (JsHeap.nameLiteral "length"))
                                    let mutable i = 1L
                                    while i < count && JsHeap.arrayLength pieces < limit do
                                        let capture = if fast then JsHeap.arrayGetIndex result i else captureAt result i
                                        JsHeap.arrayPush pieces capture |> ignore
                                        i <- i + 1L
                                p <- e
                                q <- e
                    if JsHeap.arrayLength pieces < limit then JsHeap.arrayPush pieces (slice str p len) |> ignore
            pieces

        JsHeap.defineOwnDataWithFlags regExpProto (JsHeap.stringLiteral "test")
            (JsHeap.functionValue regexTest (JsHeap.nameLiteral "RegExp.prototype.test")) 5L |> ignore
        JsHeap.defineOwnDataWithFlags regExpProto (JsHeap.symbolKey matchKey)
            (JsHeap.functionValue regexMatch (JsHeap.nameLiteral "[Symbol.match]")) 5L |> ignore
        JsHeap.defineOwnDataWithFlags regExpProto (JsHeap.symbolKey searchKey)
            (JsHeap.functionValue regexSearch (JsHeap.nameLiteral "[Symbol.search]")) 5L |> ignore
        JsHeap.defineOwnDataWithFlags regExpProto (JsHeap.symbolKey replaceKey)
            (JsHeap.functionValue regexReplace (JsHeap.nameLiteral "[Symbol.replace]")) 5L |> ignore
        JsHeap.defineOwnDataWithFlags regExpProto (JsHeap.symbolKey splitKey)
            (JsHeap.functionValue regexSplit (JsHeap.nameLiteral "[Symbol.split]")) 5L |> ignore
        JsObjectDef.ofValue<StringPrototypeBrand> (JsHeap.intrinsicStringPrototype())
        |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "match") (JsHeap.nameLiteral "String.prototype.match") stringMatch
        |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "matchAll") (JsHeap.nameLiteral "String.prototype.matchAll") stringMatchAll
        |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "search") (JsHeap.nameLiteral "String.prototype.search") stringSearch
        |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "replace") (JsHeap.nameLiteral "String.prototype.replace") stringReplace
        |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "replaceAll") (JsHeap.nameLiteral "String.prototype.replaceAll") stringReplaceAll
        |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "split") (JsHeap.nameLiteral "String.prototype.split") stringSplit
        |> JsObjectDef.value
    @>
