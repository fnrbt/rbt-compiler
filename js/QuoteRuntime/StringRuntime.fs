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

let prototypeMethodsQuotation : Expr<JsHeap.Value> =
    <@
        let rec isUndefined (value: JsHeap.Value) =
            JsHeap.kind value = JsHeap.ValueKind.undefined

        and usable (value: JsHeap.Value) =
            let kind = JsHeap.kind value
            kind <> JsHeap.ValueKind.undefined && kind <> JsHeap.ValueKind.null_

        and truthy (value: JsHeap.Value) =
            if not (usable value) || value = JsHeap.bool false then
                false
            else
                let kind = JsHeap.kind value
                if kind = JsHeap.ValueKind.string then
                    JsHeap.stringLength value <> 0L
                elif kind = JsHeap.ValueKind.number then
                    let bits = JsHeap.float64Bits value
                    let negativeZeroBits = -9223372036854775807L - 1L
                    let expMask = 9218868437227405312L
                    let mantissaMask = 4503599627370495L
                    let isNaN = (bits &&& expMask) = expMask && (bits &&& mantissaMask) <> 0L
                    bits <> 0L && bits <> negativeZeroBits && not isNaN
                else
                    true

        and toIntegerOr (fallback: int64) (value: JsHeap.Value) =
            if isUndefined value then
                fallback
            else
                Float.toInt (JsHeap.float64Bits value)

        and clamp (lo: int64) (hi: int64) (value: int64) =
            let mutable result = value
            if result < lo then
                result <- lo
            if result > hi then
                result <- hi
            result

        and stringOf (value: JsHeap.Value) =
            JsHeap.toString value

        and globalFn (name: JsHeap.Name) =
            JsHeap.get (JsHeap.globalThis()) name

        and emptyString () =
            JsHeap.stringLiteral ""

        and spaceString () =
            JsHeap.stringLiteral " "

        and charAtIndex (str: JsHeap.Value) (index: int64) =
            JsHeap.stringSlice str index 1L

        and sliceByLength (str: JsHeap.Value) (start: int64) (count: int64) =
            JsHeap.stringSlice str start count

        and isCallable (value: JsHeap.Value) =
            JsHeap.kind value = JsHeap.ValueKind.function_

        and isRegex (value: JsHeap.Value) =
            truthy (JsHeap.isRegex value)

        and regexCompile (source: JsHeap.Value) (flags: JsHeap.Value) =
            let compiled = JsHeap.regexCompile source flags
            if compiled = JsHeap.null_() then
                let realm = JsHeap.runtimeContextGet JsHeap.RuntimeContextSlot.iteratorIntrinsics
                let error = JsHeap.newObjectWithPrototype (JsHeap.arrayGet realm JsHeap.IteratorIntrinsic.errorSyntaxPrototype)
                JsHeap.defineOwnData error (JsHeap.nameLiteral "message") (JsHeap.stringLiteral "Invalid regular expression group or assertion") |> ignore
                JsHeap.throwValue error
            else compiled

        and regexFromPattern (pattern: JsHeap.Value) =
            if isRegex pattern then
                pattern
            else
                regexCompile (stringOf pattern) (emptyString())

        and regexIsSticky (regex: JsHeap.Value) =
            JsHeap.intValue (JsHeap.regexGetFlagsBits regex) &&& 16L <> 0L

        and regexIsGlobal (regex: JsHeap.Value) =
            truthy (JsHeap.regexIsGlobal regex)

        and regexSetLastIndex (regex: JsHeap.Value) (index: int64) =
            JsHeap.regexSetLastIndex regex (JsHeap.int index) |> ignore

        and regexExecFrom (regex: JsHeap.Value) (str: JsHeap.Value) (start: int64) =
            JsHeap.regexExecFrom regex str (JsHeap.int start)

        and regexSearch (str: JsHeap.Value) (regex: JsHeap.Value) =
            JsHeap.strSearchRegex str regex

        and regexMatch (str: JsHeap.Value) (regex: JsHeap.Value) =
            if regexIsGlobal regex then JsHeap.strMatchRegex str regex
            else
                let sticky = regexIsSticky regex
                let start = if sticky then JsHeap.regexGetLastIndex regex else JsHeap.int 0L
                let result = (%JsHeap.regexExecResultQuotation) regex str start
                if sticky && result = JsHeap.null_() then regexSetLastIndex regex 0L
                result

        and equalAt (haystack: JsHeap.Value) (needle: JsHeap.Value) (start: int64) =
            let needleLen = JsHeap.stringLength needle
            let mutable j = 0L
            let mutable same = true
            while j < needleLen && same do
                if JsHeap.stringCharCodeAt haystack (start + j) <> JsHeap.stringCharCodeAt needle j then
                    same <- false
                j <- j + 1L
            same

        and findFrom (haystack: JsHeap.Value) (needle: JsHeap.Value) (fromIndex: int64) =
            let len = JsHeap.stringLength haystack
            let needleLen = JsHeap.stringLength needle
            let mutable result = -1L
            if needleLen = 0L then
                result <- clamp 0L len fromIndex
            elif needleLen <= len then
                let mutable i = clamp 0L len fromIndex
                while i + needleLen <= len && result < 0L do
                    if equalAt haystack needle i then
                        result <- i
                    i <- i + 1L
            result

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

        and stringCodePointAt (thisArg: JsHeap.Value) (indexArg: JsHeap.Value) =
            let str = stringOf thisArg
            let len = JsHeap.stringLength str
            let index = toIntegerOr 0L indexArg
            if index < 0L || index >= len then
                JsHeap.undefined()
            else
                JsHeap.int (JsHeap.stringCharCodeAt str index)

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

        and stringIndexOf (thisArg: JsHeap.Value) (searchArg: JsHeap.Value) (fromArg: JsHeap.Value) =
            let str = stringOf thisArg
            let needle = stringOf searchArg
            let len = JsHeap.stringLength str
            let start = clamp 0L len (toIntegerOr 0L fromArg)
            JsHeap.int (findFrom str needle start)

        and stringLastIndexOf (thisArg: JsHeap.Value) (searchArg: JsHeap.Value) (fromArg: JsHeap.Value) =
            let str = stringOf thisArg
            let needle = stringOf searchArg
            let len = JsHeap.stringLength str
            let needleLen = JsHeap.stringLength needle
            let fromIndex = clamp 0L len (toIntegerOr len fromArg)
            let mutable result = -1L
            if needleLen = 0L then
                result <- fromIndex
            elif needleLen <= len then
                let mutable i = if fromIndex > len - needleLen then len - needleLen else fromIndex
                while i >= 0L && result = -1L do
                    if equalAt str needle i then
                        result <- i
                    i <- i - 1L
            JsHeap.int result

        // The result in one allocation. (Appending one code unit at a time copied the text
        // built so far each time: 2.5 s for 150,000 characters.)
        and stringToUpperCase (thisArg: JsHeap.Value) =
            JsHeap.stringAsciiUpper (stringOf thisArg)

        and stringToLowerCase (thisArg: JsHeap.Value) =
            JsHeap.stringAsciiLower (stringOf thisArg)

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
                    if isUndefined matchSymbol then JsHeap.undefined() else JsHeap.getByValue search matchSymbol
                if (if isUndefined matcher then regex else truthy matcher) then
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
            JsHeap.bool (findFrom str needle start >= 0L)

        and callbackReplacement (replacement: JsHeap.Value) (matchArr: JsHeap.Value) (str: JsHeap.Value) (matchPos: int64) =
            let matchLen = JsHeap.arrayLength matchArr
            // Named groups: the groups object is the last argument.
            let groups = JsHeap.get matchArr (JsHeap.nameLiteral "groups")
            let hasGroups = JsHeap.kind groups = JsHeap.ValueKind.object
            let callArgs = JsHeap.newArray (if hasGroups then matchLen + 3L else matchLen + 2L)
            let mutable i = 0L
            while i < matchLen do
                JsHeap.arraySet callArgs i (JsHeap.arrayGetIndex matchArr i) |> ignore
                i <- i + 1L
            JsHeap.arraySet callArgs matchLen (JsHeap.int matchPos) |> ignore
            JsHeap.arraySet callArgs (matchLen + 1L) str |> ignore
            if hasGroups then
                JsHeap.arraySet callArgs (matchLen + 2L) groups |> ignore
            stringOf (JsHeap.call replacement (JsHeap.undefined()) callArgs)

        and templateReplacement (replacement: JsHeap.Value) (matchArr: JsHeap.Value) (str: JsHeap.Value) (matchPos: int64) =
            let template = stringOf replacement
            if findFrom template (JsHeap.stringLiteral "$") 0L < 0L then
                template
            else
                let templateLen = JsHeap.stringLength template
                let fullMatch = JsHeap.arrayGetIndex matchArr 0L
                let matchLen = JsHeap.stringLength fullMatch
                let strLen = JsHeap.stringLength str
                let parts = JsHeap.newArray 0L
                let mutable literalStart = 0L
                let mutable i = 0L
                while i < templateLen do
                    let code = JsHeap.stringCharCodeAt template i
                    if code = 36L && i + 1L < templateLen then
                        let next = JsHeap.stringCharCodeAt template (i + 1L)
                        if next = 36L then
                            if i > literalStart then
                                JsHeap.arrayPush parts (sliceByLength template literalStart (i - literalStart)) |> ignore
                            JsHeap.arrayPush parts (JsHeap.stringLiteral "$") |> ignore
                            i <- i + 2L
                            literalStart <- i
                        elif next = 38L then
                            if i > literalStart then
                                JsHeap.arrayPush parts (sliceByLength template literalStart (i - literalStart)) |> ignore
                            JsHeap.arrayPush parts fullMatch |> ignore
                            i <- i + 2L
                            literalStart <- i
                        elif next = 96L then
                            if i > literalStart then
                                JsHeap.arrayPush parts (sliceByLength template literalStart (i - literalStart)) |> ignore
                            JsHeap.arrayPush parts (sliceByLength str 0L matchPos) |> ignore
                            i <- i + 2L
                            literalStart <- i
                        elif next = 39L then
                            if i > literalStart then
                                JsHeap.arrayPush parts (sliceByLength template literalStart (i - literalStart)) |> ignore
                            let afterStart = matchPos + matchLen
                            JsHeap.arrayPush parts (sliceByLength str afterStart (strLen - afterStart)) |> ignore
                            i <- i + 2L
                            literalStart <- i
                        elif next = 60L && JsHeap.kind (JsHeap.get matchArr (JsHeap.nameLiteral "groups")) = JsHeap.ValueKind.object
                             && findFrom template (JsHeap.stringLiteral ">") (i + 2L) >= 0L then
                            if i > literalStart then
                                JsHeap.arrayPush parts (sliceByLength template literalStart (i - literalStart)) |> ignore
                            // $<name>: the named group's capture ("" when it did not participate).
                            let close = findFrom template (JsHeap.stringLiteral ">") (i + 2L)
                            let name = sliceByLength template (i + 2L) (close - i - 2L)
                            let capture = JsHeap.getByValue (JsHeap.get matchArr (JsHeap.nameLiteral "groups")) name
                            if usable capture then
                                JsHeap.arrayPush parts (stringOf capture) |> ignore
                            i <- close + 1L
                            literalStart <- i
                        elif next >= 49L && next <= 57L then
                            let captureIndex = next - 48L
                            if captureIndex < JsHeap.arrayLength matchArr then
                                if i > literalStart then
                                    JsHeap.arrayPush parts (sliceByLength template literalStart (i - literalStart)) |> ignore
                                let capture = JsHeap.arrayGetIndex matchArr captureIndex
                                if usable capture then
                                    JsHeap.arrayPush parts capture |> ignore
                                i <- i + 2L
                                literalStart <- i
                            else
                                i <- i + 2L
                        else
                            i <- i + 1L
                    else
                        i <- i + 1L
                if templateLen > literalStart then
                    JsHeap.arrayPush parts (sliceByLength template literalStart (templateLen - literalStart)) |> ignore
                joinParts parts

        and replacementText (replacement: JsHeap.Value) (matchArr: JsHeap.Value) (str: JsHeap.Value) (matchPos: int64) =
            if isCallable replacement then
                callbackReplacement replacement matchArr str matchPos
            else
                templateReplacement replacement matchArr str matchPos

        and singleMatchArray (text: JsHeap.Value) =
            let arr = JsHeap.newArray 1L
            JsHeap.arraySet arr 0L text |> ignore
            arr

        and stringReplace (thisArg: JsHeap.Value) =
            let args = JsArgs.current()
            let argc = JsArgs.count args
            let str = stringOf thisArg
            let searchArg = if argc > 0L then JsArgs.at args 0L else JsHeap.undefined()
            let replacementArg = if argc > 1L then JsArgs.at args 1L else JsHeap.undefined()
            replaceIn str searchArg replacementArg

        /// String.prototype.replaceAll: a RegExp search must be global (then it is
        /// `replace`); a string search replaces every occurrence, left to right without
        /// overlap (an empty one matches before every code unit and at the end).
        and stringReplaceAll (thisArg: JsHeap.Value) =
            let args = JsArgs.current()
            let argc = JsArgs.count args
            let str = stringOf thisArg
            let searchArg = if argc > 0L then JsArgs.at args 0L else JsHeap.undefined()
            let replacementArg = if argc > 1L then JsArgs.at args 1L else JsHeap.undefined()
            if isRegex searchArg then
                if regexIsGlobal searchArg then replaceIn str searchArg replacementArg
                else JsHeap.throwValue (typeError (JsHeap.stringLiteral "replaceAll must be called with a global RegExp"))
            else
                let searchText = stringOf searchArg
                let searchLen = JsHeap.stringLength searchText
                let strLen = JsHeap.stringLength str
                let advance = if searchLen = 0L then 1L else searchLen
                let mutable pos = findFrom str searchText 0L
                if pos < 0L then
                    str
                else
                    let parts = JsHeap.newArray 0L
                    let mutable appendStart = 0L
                    while pos >= 0L do
                        JsHeap.arrayPush parts (sliceByLength str appendStart (pos - appendStart)) |> ignore
                        JsHeap.arrayPush parts (replacementText replacementArg (singleMatchArray searchText) str pos) |> ignore
                        appendStart <- pos + searchLen
                        pos <- if pos + advance > strLen then -1L else findFrom str searchText (pos + advance)
                    JsHeap.arrayPush parts (sliceByLength str appendStart (strLen - appendStart)) |> ignore
                    joinParts parts

        and replaceIn (str: JsHeap.Value) (searchArg: JsHeap.Value) (replacementArg: JsHeap.Value) =
            if isRegex searchArg then
                let isGlobalRegex = regexIsGlobal searchArg
                let isStickyRegex = regexIsSticky searchArg
                if isGlobalRegex then
                    regexSetLastIndex searchArg 0L
                let strLen = JsHeap.stringLength str
                let callableReplace = isCallable replacementArg
                let replaceStr = if callableReplace then JsHeap.undefined() else stringOf replacementArg
                let literalReplace = not callableReplace && findFrom replaceStr (JsHeap.stringLiteral "$") 0L < 0L
                // Allocate the parts array lazily on the first match so non-matching
                // replaces allocate nothing, and non-global single matches concat directly.
                let mutable parts = JsHeap.undefined()
                let mutable singleResult = str
                let mutable matchedAny = false
                let mutable searchStart = 0L
                if isStickyRegex && not isGlobalRegex then
                    let index = JsHeap.intValue (JsHeap.regexGetLastIndex searchArg)
                    if index > 0L then searchStart <- index
                let mutable appendStart = 0L
                let mutable doneReplacing = false
                // Named groups give each match a groups object ($<name>, the callback's last argument).
                // Checked lazily on the first match when callback or $-template replacement can observe it.
                let mutable namedChecked = literalReplace
                let mutable named = false
                while not doneReplacing && searchStart <= strLen do
                    let matchArr = regexExecFrom searchArg str searchStart
                    if matchArr = JsHeap.null_() then
                        if isStickyRegex && not isGlobalRegex then regexSetLastIndex searchArg 0L
                        doneReplacing <- true
                    else
                        let fullMatch = JsHeap.arrayGetIndex matchArr 0L
                        let matchLen = JsHeap.stringLength fullMatch
                        // The match's own index: searching for its text again found an earlier
                        // occurrence ("a/b/".replace(/\/$/, "") removed the first slash).
                        let matchPos = JsHeap.regex_exec_index ()
                        if matchPos < 0L then
                            doneReplacing <- true
                        else
                            if not namedChecked then
                                let source = JsHeap.regexGetSource searchArg
                                named <-
                                    JsHeap.kind source = JsHeap.ValueKind.string
                                    && findFrom source (JsHeap.stringLiteral "(?<") 0L >= 0L
                                namedChecked <- true
                            if named then
                                JsHeap.set matchArr (JsHeap.nameLiteral "groups") ((%JsHeap.regexGroupsQuotation) searchArg matchArr) |> ignore
                            let repl =
                                if literalReplace then replaceStr
                                elif callableReplace then callbackReplacement replacementArg matchArr str matchPos
                                else templateReplacement replaceStr matchArr str matchPos
                            if not isGlobalRegex then
                                let prefix = sliceByLength str 0L matchPos
                                let suffixStart = matchPos + matchLen
                                let suffix = sliceByLength str suffixStart (strLen - suffixStart)
                                singleResult <- JsHeap.concat (JsHeap.concat prefix repl) suffix
                                matchedAny <- true
                                doneReplacing <- true
                            else
                                if not matchedAny then
                                    parts <- JsHeap.newArray 0L
                                    matchedAny <- true
                                JsHeap.arrayPush parts (sliceByLength str appendStart (matchPos - appendStart)) |> ignore
                                JsHeap.arrayPush parts repl |> ignore
                                appendStart <- matchPos + matchLen
                                searchStart <- appendStart
                                if matchLen = 0L then
                                    searchStart <- searchStart + 1L
                if isGlobalRegex || (isStickyRegex && searchStart > strLen) then
                    regexSetLastIndex searchArg 0L
                if not matchedAny then
                    str
                elif not isGlobalRegex then
                    singleResult
                else
                    JsHeap.arrayPush parts (sliceByLength str appendStart (strLen - appendStart)) |> ignore
                    joinParts parts
            else
                let searchText = stringOf searchArg
                let pos = findFrom str searchText 0L
                if pos < 0L then
                    str
                else
                    let repl =
                        if isCallable replacementArg then
                            callbackReplacement replacementArg (singleMatchArray searchText) str pos
                        else
                            let replaceStr = stringOf replacementArg
                            if findFrom replaceStr (JsHeap.stringLiteral "$") 0L < 0L then
                                replaceStr
                            else
                                templateReplacement replaceStr (singleMatchArray searchText) str pos
                    JsHeap.concat
                        (JsHeap.concat (sliceByLength str 0L pos) repl)
                        (sliceByLength str (pos + JsHeap.stringLength searchText) (JsHeap.stringLength str - pos - JsHeap.stringLength searchText))

        and stringMatch (thisArg: JsHeap.Value) (patternArg: JsHeap.Value) =
            let str = stringOf thisArg
            regexMatch str (regexFromPattern patternArg)

        and stringSearch (thisArg: JsHeap.Value) (patternArg: JsHeap.Value) =
            let str = stringOf thisArg
            regexSearch str (regexFromPattern patternArg)

        and toUint32 (value: JsHeap.Value) =
            let bits = JsHeap.float64Bits value
            let exp = (bits >>> 52) &&& 0x7FFL
            if exp = 0x7FFL || exp < 1023L then
                0L
            else
                let m = (bits &&& 0x000FFFFFFFFFFFFFL) ||| (1L <<< 52)
                let e = exp - 1075L
                let mag =
                    if e >= 0L then
                        if e >= 64L then 0L else m <<< int e
                    else
                        m >>> int (0L - e)
                let signed = if bits < 0L then 0L - mag else mag
                signed &&& 0xFFFFFFFFL

        and pushSplit (result: JsHeap.Value) (limit: int64) (value: JsHeap.Value) =
            if JsHeap.arrayLength result < limit then
                JsHeap.arrayPush result value |> ignore

        and stringSplit (thisArg: JsHeap.Value) =
            // Capture arguments before any user-visible coercion (toString/valueOf):
            // JsArgs.count/at read the current frame's JS argument buffer.
            let args = JsArgs.current()
            let argc = JsArgs.count args
            let sepArg = if argc > 0L then JsArgs.at args 0L else JsHeap.undefined()
            let limitArg = if argc > 1L then JsArgs.at args 1L else JsHeap.undefined()
            let str = stringOf thisArg
            // ECMA-262 §22.1.3.23: coerce limit via ToUint32 before ToString(separator)
            // so valueOf / toString side-effect order is preserved.
            let limit =
                if argc > 1L && not (isUndefined limitArg) then
                    toUint32 limitArg
                else
                    4294967295L
            if argc > 0L && isRegex sepArg then
                let separator = sepArg
                if limit = 0L then
                    JsHeap.newArray 0L
                else
                    let result = JsHeap.newArray 0L
                    let strLen = JsHeap.stringLength str
                    // ECMA-262 RegExp.prototype[@@split]: `p` is where the last piece ended, `q`
                    // where the next match is looked for. An empty match at `p` only moves `q`
                    // on; a match at the end of the string does not split.
                    if strLen = 0L then
                        if JsHeap.regexExecForSplit separator str (JsHeap.int 0L) = JsHeap.null_() then
                            pushSplit result limit str
                        result
                    else
                        let mutable p = 0L
                        let mutable q = 0L
                        let mutable doneSplitting = false
                        while not doneSplitting && q < strLen && JsHeap.arrayLength result < limit do
                            let matchArr = JsHeap.regexExecForSplit separator str (JsHeap.int q)
                            if matchArr = JsHeap.null_() then
                                doneSplitting <- true
                            else
                                // Where the match starts (read before any other regexp runs).
                                let matchPos = JsHeap.regex_exec_index ()
                                let matchLen = JsHeap.stringLength (JsHeap.arrayGetIndex matchArr 0L)
                                let matchEnd = matchPos + matchLen
                                if matchPos >= strLen then
                                    doneSplitting <- true
                                elif matchEnd = p then
                                    q <- matchPos + 1L
                                else
                                    pushSplit result limit (sliceByLength str p (matchPos - p))
                                    let captures = JsHeap.arrayLength matchArr
                                    let mutable gi = 1L
                                    while gi < captures && JsHeap.arrayLength result < limit do
                                        pushSplit result limit (JsHeap.arrayGetIndex matchArr gi)
                                        gi <- gi + 1L
                                    p <- matchEnd
                                    q <- if matchLen = 0L then matchEnd + 1L else matchEnd
                        if JsHeap.arrayLength result < limit then
                            pushSplit result limit (sliceByLength str p (strLen - p))
                        result
            elif argc = 0L || isUndefined sepArg then
                if limit = 0L then
                    JsHeap.newArray 0L
                else
                    let single = JsHeap.newArray 1L
                    JsHeap.arraySet single 0L str |> ignore
                    single
            else
                let sep = stringOf sepArg
                if limit = 0L then
                    JsHeap.newArray 0L
                else
                    let result = JsHeap.newArray 0L
                    let strLen = JsHeap.stringLength str
                    let sepLen = JsHeap.stringLength sep
                    if sepLen = 0L then
                        let mutable i = 0L
                        while i < strLen && JsHeap.arrayLength result < limit do
                            pushSplit result limit (charAtIndex str i)
                            i <- i + 1L
                        result
                    else
                        let mutable start = 0L
                        let mutable found = findFrom str sep start
                        while found >= 0L && JsHeap.arrayLength result < limit do
                            pushSplit result limit (sliceByLength str start (found - start))
                            start <- found + sepLen
                            if JsHeap.arrayLength result < limit then
                                found <- findFrom str sep start
                        if JsHeap.arrayLength result < limit then
                            pushSplit result limit (sliceByLength str start (strLen - start))
                        result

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
            let count = toIntegerOr 0L countArg
            let repeatCount = if count > 0L then count else 0L
            let len = JsHeap.stringLength str
            if repeatCount = 0L || len = 0L then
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

        and stringLocaleCase (thisArg: JsHeap.Value) (locales: JsHeap.Value) (upper: bool) =
            if not (usable thisArg) || (JsHeap.kind thisArg = JsHeap.ValueKind.other && not (isRegex thisArg)) then
                JsHeap.throwValue (typeError (JsHeap.stringLiteral "String casing requires a string-coercible receiver"))
            else
                let source = stringOf thisArg
                let locale = firstCaseLocale locales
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

        and stringToLocaleUpperCase (thisArg: JsHeap.Value) (locales: JsHeap.Value) =
            stringLocaleCase thisArg locales true

        and stringToLocaleLowerCase (thisArg: JsHeap.Value) (locales: JsHeap.Value) =
            stringLocaleCase thisArg locales false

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

        /// String.prototype.matchAll: delegates to the argument's @@matchAll method;
        /// a non-regexp argument becomes a global regexp first. A regexp argument
        /// without the global flag is a TypeError.
        and stringMatchAll (thisArg: JsHeap.Value) (patternArg: JsHeap.Value) =
            if not (usable thisArg) then
                JsHeap.throwValue (typeError (JsHeap.stringLiteral "String.prototype.matchAll called on null or undefined"))
            elif isRegex patternArg && not (regexIsGlobal patternArg) then
                JsHeap.throwValue (typeError (JsHeap.stringLiteral "String.prototype.matchAll called with a non-global RegExp argument"))
            else
                // Symbol.matchAll is the well-known symbol with id 0: property key "@@0".
                let matcher =
                    if usable patternArg then JsHeap.getInvokingAccessors patternArg (JsHeap.nameLiteral "@@0")
                    else JsHeap.undefined()
                if isCallable matcher then
                    JsHeap.call1 matcher patternArg thisArg
                else
                    let str = stringOf thisArg
                    let source =
                        if isUndefined patternArg then JsHeap.stringLiteral "(?:)" else stringOf patternArg
                    let regex = regexCompile source (JsHeap.stringLiteral "g")
                    JsHeap.call1 (JsHeap.getInvokingAccessors regex (JsHeap.nameLiteral "@@0")) regex str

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
            let stringCtor = JsHeap.functionValue stringConstructor (JsHeap.nameLiteral "String")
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
                    (JsHeap.nameLiteral "replace")
                    (JsHeap.nameLiteral "String.prototype.replace")
                    stringReplace
                |> JsObjectDef.defineNamedMethod
                    (JsHeap.nameLiteral "replaceAll")
                    (JsHeap.nameLiteral "String.prototype.replaceAll")
                    stringReplaceAll
                |> JsObjectDef.defineNamedMethod
                    (JsHeap.nameLiteral "match")
                    (JsHeap.nameLiteral "String.prototype.match")
                    stringMatch
                |> JsObjectDef.defineNamedMethod
                    (JsHeap.nameLiteral "search")
                    (JsHeap.nameLiteral "String.prototype.search")
                    stringSearch
                |> JsObjectDef.defineNamedMethod
                    (JsHeap.nameLiteral "split")
                    (JsHeap.nameLiteral "String.prototype.split")
                    stringSplit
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
                |> JsObjectDef.defineNamedMethod
                    (JsHeap.nameLiteral "matchAll")
                    (JsHeap.nameLiteral "matchAll")
                    stringMatchAll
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
