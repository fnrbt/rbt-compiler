/// GC-mode QuoteLang Date constructor and prototype surface.
///
/// Managed code supplies only a primitive Unix millisecond clock. Date objects,
/// prototype methods, argument coercion, and object state are JIT-owned.
module Js.QuoteLang.DateRuntime

open Microsoft.FSharp.Quotations
module Float = Js.QuoteLang.Float
module HostDate = Js.QuoteLang.HostDate
module JsArgs = Js.QuoteLang.JsArgs
module JsClass = Js.QuoteLang.JsClass
module JsHeap = Js.QuoteLang.JsHeap
module JsObjectDef = Js.QuoteLang.JsObjectDef

type DateBrand = DateBrand

let dateGlobalsQuotation : Expr<JsHeap.Value> =
    <@
        let rec msPerSecond () = 1000L
        and msPerMinute () = 60000L
        and msPerHour () = 3600000L
        and msPerDay () = 86400000L
        and nanBits () = 9221120237041090560L
        and invalidDateSentinel () = -9223372036854775807L - 1L

        and isUndefinedOrNull (value: JsHeap.Value) =
            let kind = JsHeap.kind value
            kind = JsHeap.ValueKind.undefined || kind = JsHeap.ValueKind.null_

        and isUndefined (value: JsHeap.Value) =
            JsHeap.kind value = JsHeap.ValueKind.undefined

        and usable (value: JsHeap.Value) =
            not (isUndefinedOrNull value)

        and isNanBits (bits: int64) =
            let expMask = 9218868437227405312L
            let mantissaMask = 4503599627370495L
            (bits &&& expMask) = expMask && (bits &&& mantissaMask) <> 0L

        and isFiniteBits (bits: int64) =
            let expMask = 9218868437227405312L
            (bits &&& expMask) <> expMask

        and timeClipMs (ms: int64) =
            if ms > 8640000000000000L || ms < -8640000000000000L then invalidDateSentinel() else ms

        and numberFromMs (ms: int64) =
            JsHeap.numberFromFloat64Bits (Float.fromInt ms)

        and nanValue () =
            JsHeap.numberFromFloat64Bits (nanBits())

        and rangeError (message: JsHeap.Value) =
            let ctor = JsHeap.get (JsHeap.globalThis()) (JsHeap.nameLiteral "RangeError")
            JsHeap.call1 ctor (JsHeap.undefined()) message

        and finiteIntOrInvalid (value: JsHeap.Value) (provided: bool) (fallback: int64) =
            if not provided then
                fallback
            else
                let bits = JsHeap.float64Bits value
                if isNanBits bits || not (isFiniteBits bits) then invalidDateSentinel() else Float.toInt bits

        and publish (name: JsHeap.Name) (value: JsHeap.Value) =
            let globalObj = JsHeap.globalThis()
            JsHeap.defineOwnData globalObj name value |> ignore
            JsHeap.setGlobal name value |> ignore
            value

        and objectPrototype () =
            let objectCtor = JsHeap.get (JsHeap.globalThis()) (JsHeap.nameLiteral "Object")
            let proto = JsHeap.get objectCtor (JsHeap.nameLiteral "prototype")
            if usable proto then proto else JsHeap.null_()

        and datePrototype () =
            let dateCtor = JsHeap.get (JsHeap.globalThis()) (JsHeap.nameLiteral "Date")
            let proto = JsHeap.get dateCtor (JsHeap.nameLiteral "prototype")
            if usable proto then proto else JsHeap.null_()

        and isDateReceiver (value: JsHeap.Value) =
            usable value && JsHeap.prototypeOf value = datePrototype()

        and setDateMs (target: JsHeap.Value) (ms: int64) =
            let result = JsObjectDef.ofValue<DateBrand> target |> JsObjectDef.value
            let clipped = if ms = invalidDateSentinel() then invalidDateSentinel() else timeClipMs ms
            let stored = if clipped = invalidDateSentinel() then nanValue() else numberFromMs clipped
            JsHeap.hiddenSet result JsHeap.HiddenSlot.dateMs stored |> ignore
            result

        and dateMs (thisArg: JsHeap.Value) =
            let stored = JsHeap.hiddenGet thisArg JsHeap.HiddenSlot.dateMs
            if JsHeap.kind stored = JsHeap.ValueKind.number then
                let bits = JsHeap.float64Bits stored
                if isNanBits bits || not (isFiniteBits bits) then invalidDateSentinel()
                else Float.toInt bits
            else
                0L

        and dateMsValue (thisArg: JsHeap.Value) =
            let stored = JsHeap.hiddenGet thisArg JsHeap.HiddenSlot.dateMs
            if JsHeap.kind stored = JsHeap.ValueKind.number then stored else numberFromMs 0L

        and floorDiv (a: int64) (b: int64) =
            let q = a / b
            let r = a % b
            if r <> 0L && ((r < 0L && b > 0L) || (r > 0L && b < 0L)) then q - 1L else q

        and floorMod (a: int64) (b: int64) =
            a - (floorDiv a b) * b

        and dayFromMs (ms: int64) =
            floorDiv ms (msPerDay())

        and timeWithinDay (ms: int64) =
            floorMod ms (msPerDay())

        and hourFromMs (ms: int64) =
            timeWithinDay ms / (msPerHour())

        and minuteFromMs (ms: int64) =
            (timeWithinDay ms % (msPerHour())) / (msPerMinute())

        and secondFromMs (ms: int64) =
            (timeWithinDay ms % (msPerMinute())) / (msPerSecond())

        and millisecondFromMs (ms: int64) =
            timeWithinDay ms % (msPerSecond())

        and dayOfWeekFromDay (day: int64) =
            floorMod (day + 4L) 7L

        and civilPartFromDay (day: int64) (part: int64) =
            let z = day + 719468L
            let era = floorDiv z 146097L
            let doe = z - era * 146097L
            let yoe = (doe - doe / 1460L + doe / 36524L - doe / 146096L) / 365L
            let y0 = yoe + era * 400L
            let doy = doe - (365L * yoe + yoe / 4L - yoe / 100L)
            let mp = (5L * doy + 2L) / 153L
            let d = doy - (153L * mp + 2L) / 5L + 1L
            let m = mp + (if mp < 10L then 3L else -9L)
            let y = y0 + (if m <= 2L then 1L else 0L)
            if part = 0L then y
            elif part = 1L then m - 1L
            else d

        and yearFromMs (ms: int64) =
            civilPartFromDay (dayFromMs ms) 0L

        and monthFromMs (ms: int64) =
            civilPartFromDay (dayFromMs ms) 1L

        and dateFromMs (ms: int64) =
            civilPartFromDay (dayFromMs ms) 2L

        and normalizeYear (year: int64) =
            if year >= 0L && year <= 99L then year + 1900L else year

        and makeUtcMillisExact (year: int64) (monthArg: int64) (dayArg: int64) (hourArg: int64) (minuteArg: int64) (secondArg: int64) (msArg: int64) =
            let yearAdj = year + floorDiv monthArg 12L
            let month0 = floorMod monthArg 12L
            let month = month0 + 1L
            let adjustedYear = yearAdj - (if month <= 2L then 1L else 0L)
            let era = floorDiv adjustedYear 400L
            let yoe = adjustedYear - era * 400L
            let mp = month + (if month > 2L then -3L else 9L)
            let doy = (153L * mp + 2L) / 5L + dayArg - 1L
            let doe = yoe * 365L + yoe / 4L - yoe / 100L + doy
            let days = era * 146097L + doe - 719468L
            days * (msPerDay())
            + hourArg * (msPerHour())
            + minuteArg * (msPerMinute())
            + secondArg * (msPerSecond())
            + msArg

        and makeUtcMillis (yearArg: int64) (monthArg: int64) (dayArg: int64) (hourArg: int64) (minuteArg: int64) (secondArg: int64) (msArg: int64) =
            makeUtcMillisExact (normalizeYear yearArg) monthArg dayArg hourArg minuteArg secondArg msArg

        and isLeapYear (year: int64) =
            (floorMod year 4L = 0L && floorMod year 100L <> 0L) || floorMod year 400L = 0L

        and daysInMonth (year: int64) (month: int64) =
            if month = 2L then (if isLeapYear year then 29L else 28L)
            elif month = 4L || month = 6L || month = 9L || month = 11L then 30L
            else 31L

        and digitAt (text: JsHeap.Value) (index: int64) =
            let c = JsHeap.stringCharCodeAt text index
            if c >= 48L && c <= 57L then c - 48L else -1L

        and codeAtOr (text: JsHeap.Value) (index: int64) (fallback: int64) =
            if index < JsHeap.stringLength text then JsHeap.stringCharCodeAt text index else fallback

        and toLowerAscii (c: int64) =
            if c >= 65L && c <= 90L then c + 32L else c

        and isSpace (c: int64) =
            c = 32L || c = 9L || c = 10L || c = 13L

        and isAlpha (c: int64) =
            let lc = toLowerAscii c
            lc >= 97L && lc <= 122L

        and isDigit (c: int64) =
            c >= 48L && c <= 57L

        and skipSpaces (text: JsHeap.Value) (idx: int64) (limit: int64) =
            let mutable i = idx
            while i < limit && isSpace (JsHeap.stringCharCodeAt text i) do
                i <- i + 1L
            i

        and trimEnd (text: JsHeap.Value) (startIdx: int64) (limit: int64) =
            let mutable i = limit
            while i > startIdx && isSpace (JsHeap.stringCharCodeAt text (i - 1L)) do
                i <- i - 1L
            i

        and wordEnd (text: JsHeap.Value) (idx: int64) (limit: int64) =
            let mutable i = idx
            while i < limit && isAlpha (JsHeap.stringCharCodeAt text i) do
                i <- i + 1L
            i

        and digitsEnd (text: JsHeap.Value) (idx: int64) (limit: int64) =
            let mutable i = idx
            while i < limit && isDigit (JsHeap.stringCharCodeAt text i) do
                i <- i + 1L
            i

        and parseUintRange (text: JsHeap.Value) (startIdx: int64) (stopIdx: int64) =
            let count = stopIdx - startIdx
            if count <= 0L || count > 9L then -1L
            else
                let mutable acc = 0L
                let mutable i = startIdx
                let mutable ok = true
                while i < stopIdx && ok do
                    let d = digitAt text i
                    if d < 0L then ok <- false
                    else acc <- acc * 10L + d
                    i <- i + 1L
                if ok then acc else -1L

        and matchWord3 (text: JsHeap.Value) (idx: int64) (a: int64) (b: int64) (c: int64) =
            toLowerAscii (JsHeap.stringCharCodeAt text idx) = a
            && toLowerAscii (JsHeap.stringCharCodeAt text (idx + 1L)) = b
            && toLowerAscii (JsHeap.stringCharCodeAt text (idx + 2L)) = c

        and monthFromWord (text: JsHeap.Value) (startIdx: int64) (stopIdx: int64) =
            if stopIdx - startIdx < 3L then 0L
            elif matchWord3 text startIdx 106L 97L 110L then 1L
            elif matchWord3 text startIdx 102L 101L 98L then 2L
            elif matchWord3 text startIdx 109L 97L 114L then 3L
            elif matchWord3 text startIdx 97L 112L 114L then 4L
            elif matchWord3 text startIdx 109L 97L 121L then 5L
            elif matchWord3 text startIdx 106L 117L 110L then 6L
            elif matchWord3 text startIdx 106L 117L 108L then 7L
            elif matchWord3 text startIdx 97L 117L 103L then 8L
            elif matchWord3 text startIdx 115L 101L 112L then 9L
            elif matchWord3 text startIdx 111L 99L 116L then 10L
            elif matchWord3 text startIdx 110L 111L 118L then 11L
            elif matchWord3 text startIdx 100L 101L 99L then 12L
            else 0L

        and isWeekdayWord (text: JsHeap.Value) (startIdx: int64) (stopIdx: int64) =
            if stopIdx - startIdx < 3L then false
            else
                matchWord3 text startIdx 109L 111L 110L
                || matchWord3 text startIdx 116L 117L 101L
                || matchWord3 text startIdx 119L 101L 100L
                || matchWord3 text startIdx 116L 104L 117L
                || matchWord3 text startIdx 102L 114L 105L
                || matchWord3 text startIdx 115L 97L 116L
                || matchWord3 text startIdx 115L 117L 110L

        and parse2 (text: JsHeap.Value) (index: int64) =
            let a = digitAt text index
            let b = digitAt text (index + 1L)
            if a < 0L || b < 0L then invalidDateSentinel() else a * 10L + b

        and parseGeneralTimezoneMs (text: JsHeap.Value) (startIdx: int64) (limit: int64) =
            let idx = skipSpaces text startIdx limit
            if idx >= limit then
                0L
            elif codeAtOr text idx 0L = 40L then
                if codeAtOr text (limit - 1L) 0L = 41L then 0L else invalidDateSentinel()
            else
                let first = codeAtOr text idx 0L
                if first = 90L || first = 122L then
                    let after = skipSpaces text (idx + 1L) limit
                    if after = limit then 0L
                    elif codeAtOr text after 0L = 40L && codeAtOr text (limit - 1L) 0L = 41L then 0L
                    else invalidDateSentinel()
                else
                    let mutable pos = idx
                    let mutable hadZoneName = false
                    if pos + 3L <= limit && (matchWord3 text pos 103L 109L 116L || matchWord3 text pos 117L 116L 99L) then
                        if pos + 3L = limit || not (isAlpha (JsHeap.stringCharCodeAt text (pos + 3L))) then
                            hadZoneName <- true
                            pos <- skipSpaces text (pos + 3L) limit
                    elif pos + 2L <= limit && toLowerAscii (JsHeap.stringCharCodeAt text pos) = 117L && toLowerAscii (JsHeap.stringCharCodeAt text (pos + 1L)) = 116L then
                        if pos + 2L = limit || not (isAlpha (JsHeap.stringCharCodeAt text (pos + 2L))) then
                            hadZoneName <- true
                            pos <- skipSpaces text (pos + 2L) limit

                    if pos >= limit then
                        if hadZoneName then 0L else invalidDateSentinel()
                    elif codeAtOr text pos 0L = 40L then
                        if hadZoneName && codeAtOr text (limit - 1L) 0L = 41L then 0L else invalidDateSentinel()
                    else
                        let marker = codeAtOr text pos 0L
                        if marker = 43L || marker = 45L then
                            let dStart = pos + 1L
                            let dEnd1 = digitsEnd text dStart limit
                            let dLen1 = dEnd1 - dStart
                            let mutable hours = -1L
                            let mutable minutes = 0L
                            let mutable afterOffset = dEnd1
                            if dLen1 = 4L then
                                hours <- parse2 text dStart
                                minutes <- parse2 text (dStart + 2L)
                            elif dLen1 = 2L then
                                hours <- parse2 text dStart
                                if dEnd1 < limit && codeAtOr text dEnd1 0L = 58L then
                                    let mStart = dEnd1 + 1L
                                    let mEnd = digitsEnd text mStart limit
                                    if mEnd - mStart = 2L then
                                        minutes <- parse2 text mStart
                                        afterOffset <- mEnd
                                    else
                                        hours <- -1L
                            elif dLen1 = 1L && dEnd1 < limit && codeAtOr text dEnd1 0L = 58L then
                                hours <- digitAt text dStart
                                let mStart = dEnd1 + 1L
                                let mEnd = digitsEnd text mStart limit
                                if mEnd - mStart = 2L then
                                    minutes <- parse2 text mStart
                                    afterOffset <- mEnd
                                else
                                    hours <- -1L
                            if hours < 0L || hours > 23L || minutes < 0L || minutes > 59L then
                                invalidDateSentinel()
                            else
                                let tail = skipSpaces text afterOffset limit
                                if tail = limit || (codeAtOr text tail 0L = 40L && codeAtOr text (limit - 1L) 0L = 41L) then
                                    let total = (hours * 60L + minutes) * msPerMinute()
                                    if marker = 43L then total else -total
                                else
                                    invalidDateSentinel()
                        else
                            invalidDateSentinel()

        and parseTimeAndZoneDeltaMs (text: JsHeap.Value) (startIdx: int64) (limit: int64) =
            let idx = skipSpaces text startIdx limit
            if idx >= limit then
                0L
            else
                let hEnd = digitsEnd text idx limit
                let hLen = hEnd - idx
                if (hLen = 1L || hLen = 2L) && hEnd < limit && JsHeap.stringCharCodeAt text hEnd = 58L then
                    let hour = parseUintRange text idx hEnd
                    let mStart = hEnd + 1L
                    let mEnd = digitsEnd text mStart limit
                    let minute = if mEnd - mStart = 2L then parseUintRange text mStart mEnd else -1L
                    let hasSec = mEnd < limit && JsHeap.stringCharCodeAt text mEnd = 58L
                    let sStart = mEnd + 1L
                    let sEnd = if hasSec then digitsEnd text sStart limit else mEnd
                    let second =
                        if not hasSec then 0L
                        elif sEnd - sStart = 2L then parseUintRange text sStart sEnd
                        else -1L
                    let hasFrac = hasSec && sEnd < limit && JsHeap.stringCharCodeAt text sEnd = 46L
                    let fStart = sEnd + 1L
                    let fEnd = if hasFrac then digitsEnd text fStart limit else sEnd
                    let millis =
                        if not hasFrac then 0L
                        elif fEnd = fStart then -1L
                        else
                            let d1 = digitAt text fStart
                            let d2 = if fEnd > fStart + 1L then digitAt text (fStart + 1L) else 0L
                            let d3 = if fEnd > fStart + 2L then digitAt text (fStart + 2L) else 0L
                            d1 * 100L + d2 * 10L + d3
                    let afterTime = if hasFrac then fEnd else sEnd
                    let validTime =
                        ((hour >= 0L && hour <= 23L && minute >= 0L && minute <= 59L && second >= 0L && second <= 59L)
                         || (hour = 24L && minute = 0L && second = 0L && millis = 0L))
                        && millis >= 0L
                    let zoneOffset = parseGeneralTimezoneMs text afterTime limit
                    if not validTime || zoneOffset = invalidDateSentinel() then
                        invalidDateSentinel()
                    else
                        hour * msPerHour() + minute * msPerMinute() + second * msPerSecond() + millis - zoneOffset
                else
                    let zoneOffset = parseGeneralTimezoneMs text idx limit
                    if zoneOffset = invalidDateSentinel() then invalidDateSentinel() else -zoneOffset

        and parseDayMonthYearRestMs (text: JsHeap.Value) (dStart: int64) (dEnd: int64) (limit: int64) =
            let day = parseUintRange text dStart dEnd
            if dEnd - dStart > 2L || day < 1L || day > 31L then
                invalidDateSentinel()
            else
                let mutable mPos = dEnd
                if mPos < limit && codeAtOr text mPos 0L = 45L then mPos <- mPos + 1L
                else mPos <- skipSpaces text mPos limit
                let mEnd = wordEnd text mPos limit
                let month = monthFromWord text mPos mEnd
                if month < 1L || month > 12L then
                    invalidDateSentinel()
                else
                    let mutable yPos = mEnd
                    if yPos < limit && (codeAtOr text yPos 0L = 45L || codeAtOr text yPos 0L = 44L) then yPos <- yPos + 1L
                    yPos <- skipSpaces text yPos limit
                    let yEnd = digitsEnd text yPos limit
                    let yLen = yEnd - yPos
                    if yLen <> 4L && yLen <> 2L then
                        invalidDateSentinel()
                    else
                        let yRaw = parseUintRange text yPos yEnd
                        let year = if yLen = 2L then normalizeYear yRaw else yRaw
                        if day > daysInMonth year month then
                            invalidDateSentinel()
                        else
                            let afterY = if yEnd < limit && codeAtOr text yEnd 0L = 44L then yEnd + 1L else yEnd
                            if afterY < limit && not (isSpace (codeAtOr text afterY 0L)) then
                                invalidDateSentinel()
                            else
                                let delta = parseTimeAndZoneDeltaMs text afterY limit
                                if delta = invalidDateSentinel() then invalidDateSentinel()
                                else makeUtcMillisExact year (month - 1L) day 0L 0L 0L 0L + delta

        and parseMonthDayYearRestMs (text: JsHeap.Value) (mStart: int64) (mEnd: int64) (limit: int64) =
            let month = monthFromWord text mStart mEnd
            if month < 1L || month > 12L then
                invalidDateSentinel()
            else
                let mutable dPos = mEnd
                if dPos < limit && codeAtOr text dPos 0L = 45L then dPos <- dPos + 1L
                else dPos <- skipSpaces text dPos limit
                let dEnd = digitsEnd text dPos limit
                let dLen = dEnd - dPos
                if dLen < 1L || dLen > 2L then
                    invalidDateSentinel()
                else
                    let day = parseUintRange text dPos dEnd
                    if day < 1L || day > 31L then
                        invalidDateSentinel()
                    else
                        let mutable yPos = dEnd
                        if yPos < limit && (codeAtOr text yPos 0L = 44L || codeAtOr text yPos 0L = 45L) then yPos <- yPos + 1L
                        yPos <- skipSpaces text yPos limit
                        let yEnd = digitsEnd text yPos limit
                        let yLen = yEnd - yPos
                        if yLen <> 4L && yLen <> 2L then
                            invalidDateSentinel()
                        else
                            let yRaw = parseUintRange text yPos yEnd
                            let year = if yLen = 2L then normalizeYear yRaw else yRaw
                            if day > daysInMonth year month then
                                invalidDateSentinel()
                            else
                                let afterY = if yEnd < limit && codeAtOr text yEnd 0L = 44L then yEnd + 1L else yEnd
                                if afterY < limit && not (isSpace (codeAtOr text afterY 0L)) then
                                    invalidDateSentinel()
                                else
                                    let delta = parseTimeAndZoneDeltaMs text afterY limit
                                    if delta = invalidDateSentinel() then invalidDateSentinel()
                                    else makeUtcMillisExact year (month - 1L) day 0L 0L 0L 0L + delta

        and parseDateStringMs (value: JsHeap.Value) =
            let text = JsHeap.toString value
            let rawLen = JsHeap.stringLength text
            let startIdx = skipSpaces text 0L rawLen
            let limit = trimEnd text startIdx rawLen
            if startIdx >= limit then
                invalidDateSentinel()
            else
                let firstChar = JsHeap.stringCharCodeAt text startIdx
                if isDigit firstChar then
                    let n1End = digitsEnd text startIdx limit
                    let n1Len = n1End - startIdx
                    let sep1 = codeAtOr text n1End 0L
                    if n1Len = 4L && (n1End = limit || sep1 = 45L || sep1 = 90L || sep1 = 122L) then
                        let year = parseUintRange text startIdx n1End
                        if n1End = limit then
                            makeUtcMillisExact year 0L 1L 0L 0L 0L 0L
                        elif sep1 = 90L || sep1 = 122L then
                            if n1End + 1L = limit then makeUtcMillisExact year 0L 1L 0L 0L 0L 0L else invalidDateSentinel()
                        else
                            let n2Start = n1End + 1L
                            let n2End = digitsEnd text n2Start limit
                            if n2End - n2Start = 2L then
                                let month = parseUintRange text n2Start n2End
                                if month < 1L || month > 12L then
                                    invalidDateSentinel()
                                elif n2End = limit then
                                    makeUtcMillisExact year (month - 1L) 1L 0L 0L 0L 0L
                                else
                                    let sep2 = codeAtOr text n2End 0L
                                    if sep2 = 90L || sep2 = 122L then
                                        if n2End + 1L = limit then makeUtcMillisExact year (month - 1L) 1L 0L 0L 0L 0L else invalidDateSentinel()
                                    elif sep2 = 45L then
                                        let n3Start = n2End + 1L
                                        let n3End = digitsEnd text n3Start limit
                                        if n3End - n3Start = 2L then
                                            let day = parseUintRange text n3Start n3End
                                            if day < 1L || day > daysInMonth year month then
                                                invalidDateSentinel()
                                            elif n3End = limit then
                                                makeUtcMillisExact year (month - 1L) day 0L 0L 0L 0L
                                            else
                                                let sep3 = codeAtOr text n3End 0L
                                                if sep3 = 84L || sep3 = 116L || sep3 = 32L then
                                                    let afterSep = skipSpaces text (n3End + 1L) limit
                                                    let hasIsoTime =
                                                        afterSep < limit && isDigit (JsHeap.stringCharCodeAt text afterSep)
                                                    if (sep3 = 84L || sep3 = 116L) && not hasIsoTime then
                                                        invalidDateSentinel()
                                                    else
                                                        let delta = parseTimeAndZoneDeltaMs text afterSep limit
                                                        if delta = invalidDateSentinel() then invalidDateSentinel()
                                                        else makeUtcMillisExact year (month - 1L) day 0L 0L 0L 0L + delta
                                                elif sep3 = 90L || sep3 = 122L || sep3 = 43L || sep3 = 45L then
                                                    let zoneOffset = parseGeneralTimezoneMs text n3End limit
                                                    if zoneOffset = invalidDateSentinel() then invalidDateSentinel()
                                                    else makeUtcMillisExact year (month - 1L) day 0L 0L 0L 0L - zoneOffset
                                                else
                                                    invalidDateSentinel()
                                        else
                                            invalidDateSentinel()
                                    else
                                        invalidDateSentinel()
                            else
                                invalidDateSentinel()
                    elif n1End < limit && sep1 = 47L then
                        let n2Start = n1End + 1L
                        let n2End = digitsEnd text n2Start limit
                        if n2End > n2Start && n2End < limit && codeAtOr text n2End 0L = 47L then
                            let n3Start = n2End + 1L
                            let n3End = digitsEnd text n3Start limit
                            let n2Len = n2End - n2Start
                            let n3Len = n3End - n3Start
                            if n3Len > 0L then
                                let v1 = parseUintRange text startIdx n1End
                                let v2 = parseUintRange text n2Start n2End
                                let v3 = parseUintRange text n3Start n3End
                                let validShape =
                                    if n1Len = 4L then n2Len <= 2L && n3Len <= 2L
                                    else n1Len <= 2L && n2Len <= 2L && (n3Len = 4L || n3Len = 2L)
                                let year = if n1Len = 4L then v1 elif n3Len = 2L then normalizeYear v3 else v3
                                let month = if n1Len = 4L then v2 else v1
                                let day = if n1Len = 4L then v3 else v2
                                if not validShape || month < 1L || month > 12L || day < 1L || day > daysInMonth year month then
                                    invalidDateSentinel()
                                elif n3End = limit then
                                    makeUtcMillisExact year (month - 1L) day 0L 0L 0L 0L
                                else
                                    let sep3 = codeAtOr text n3End 0L
                                    if isSpace sep3 || sep3 = 44L || sep3 = 84L || sep3 = 116L then
                                        let restStart = if sep3 = 44L || sep3 = 84L || sep3 = 116L then n3End + 1L else n3End
                                        let delta = parseTimeAndZoneDeltaMs text restStart limit
                                        if delta = invalidDateSentinel() then invalidDateSentinel()
                                        else makeUtcMillisExact year (month - 1L) day 0L 0L 0L 0L + delta
                                    else
                                        invalidDateSentinel()
                            else
                                invalidDateSentinel()
                        else
                            invalidDateSentinel()
                    else
                        parseDayMonthYearRestMs text startIdx n1End limit
                elif isAlpha firstChar then
                    let w1End = wordEnd text startIdx limit
                    let mutable pos = startIdx
                    if isWeekdayWord text startIdx w1End then
                        let mutable afterW = w1End
                        if afterW < limit && codeAtOr text afterW 0L = 44L then afterW <- afterW + 1L
                        pos <- skipSpaces text afterW limit
                    if pos >= limit then
                        invalidDateSentinel()
                    else
                        let nextChar = JsHeap.stringCharCodeAt text pos
                        if isDigit nextChar then
                            let dEnd = digitsEnd text pos limit
                            parseDayMonthYearRestMs text pos dEnd limit
                        elif isAlpha nextChar then
                            let mEnd = wordEnd text pos limit
                            parseMonthDayYearRestMs text pos mEnd limit
                        else
                            invalidDateSentinel()
                else
                    invalidDateSentinel()

        and dateMsFromValues
            (argc: int64)
            (arg0: JsHeap.Value)
            (arg1: JsHeap.Value)
            (arg2: JsHeap.Value)
            (arg3: JsHeap.Value)
            (arg4: JsHeap.Value)
            (arg5: JsHeap.Value)
            (arg6: JsHeap.Value)
            =
            if argc = 0L then
                HostDate.nowUnixMs()
            elif argc = 1L then
                if isDateReceiver arg0 then
                    dateMs arg0
                elif JsHeap.kind arg0 = JsHeap.ValueKind.string then
                    parseDateStringMs arg0
                else
                    let bits = JsHeap.float64Bits arg0
                    if isNanBits bits || not (isFiniteBits bits) then invalidDateSentinel()
                    else timeClipMs (Float.toInt bits)
            else
                let y = finiteIntOrInvalid arg0 (argc >= 1L) 1970L
                let mo = finiteIntOrInvalid arg1 (argc >= 2L) 0L
                let d = finiteIntOrInvalid arg2 (argc >= 3L) 1L
                let h = finiteIntOrInvalid arg3 (argc >= 4L) 0L
                let mi = finiteIntOrInvalid arg4 (argc >= 5L) 0L
                let s = finiteIntOrInvalid arg5 (argc >= 6L) 0L
                let milli = finiteIntOrInvalid arg6 (argc >= 7L) 0L
                if y = invalidDateSentinel() || mo = invalidDateSentinel() || d = invalidDateSentinel()
                   || h = invalidDateSentinel() || mi = invalidDateSentinel() || s = invalidDateSentinel()
                   || milli = invalidDateSentinel() then
                    invalidDateSentinel()
                else
                    timeClipMs (makeUtcMillis y mo d h mi s milli)

        and digits2 (n: int64) =
            if n < 10L then
                JsHeap.concat (JsHeap.stringLiteral "0") (JsHeap.toString (JsHeap.int n))
            else
                JsHeap.toString (JsHeap.int n)

        and digits3 (n: int64) =
            if n < 10L then
                JsHeap.concat (JsHeap.stringLiteral "00") (JsHeap.toString (JsHeap.int n))
            elif n < 100L then
                JsHeap.concat (JsHeap.stringLiteral "0") (JsHeap.toString (JsHeap.int n))
            else
                JsHeap.toString (JsHeap.int n)

        and digits4 (n: int64) =
            if n < 10L then
                JsHeap.concat (JsHeap.stringLiteral "000") (JsHeap.toString (JsHeap.int n))
            elif n < 100L then
                JsHeap.concat (JsHeap.stringLiteral "00") (JsHeap.toString (JsHeap.int n))
            elif n < 1000L then
                JsHeap.concat (JsHeap.stringLiteral "0") (JsHeap.toString (JsHeap.int n))
            else
                JsHeap.toString (JsHeap.int n)

        and dateIsoStringFromMs (ms: int64) =
            let y = yearFromMs ms
            let mo = monthFromMs ms + 1L
            let d = dateFromMs ms
            let h = hourFromMs ms
            let mi = minuteFromMs ms
            let s = secondFromMs ms
            let milli = millisecondFromMs ms
            JsHeap.concat
                (JsHeap.concat
                    (JsHeap.concat
                        (JsHeap.concat
                            (JsHeap.concat
                                (JsHeap.concat
                                    (JsHeap.concat
                                        (JsHeap.concat
                                            (JsHeap.concat
                                                (JsHeap.concat
                                                    (JsHeap.concat
                                                        (JsHeap.concat
                                                            (JsHeap.concat (digits4 y) (JsHeap.stringLiteral "-"))
                                                            (digits2 mo))
                                                        (JsHeap.stringLiteral "-"))
                                                    (digits2 d))
                                                (JsHeap.stringLiteral "T"))
                                            (digits2 h))
                                        (JsHeap.stringLiteral ":"))
                                    (digits2 mi))
                                (JsHeap.stringLiteral ":"))
                            (digits2 s))
                        (JsHeap.stringLiteral "."))
                    (digits3 milli))
                (JsHeap.stringLiteral "Z")

        and dateTimeStringFromMs (ms: int64) =
            if ms = invalidDateSentinel() then JsHeap.stringLiteral "Invalid Date"
            else dateIsoStringFromMs ms

        and dateOnlyStringFromMs (ms: int64) =
            if ms = invalidDateSentinel() then JsHeap.stringLiteral "Invalid Date"
            else JsHeap.stringSlice (dateIsoStringFromMs ms) 0L 10L

        and timeOnlyStringFromMs (ms: int64) =
            if ms = invalidDateSentinel() then JsHeap.stringLiteral "Invalid Date"
            else JsHeap.concat (JsHeap.stringSlice (dateIsoStringFromMs ms) 11L 12L) (JsHeap.stringLiteral " GMT+0000")

        and dateConstructor
            (thisArg: JsHeap.Value)
            (arg0: JsHeap.Value)
            (arg1: JsHeap.Value)
            (arg2: JsHeap.Value)
            (arg3: JsHeap.Value)
            (arg4: JsHeap.Value)
            (arg5: JsHeap.Value)
            (arg6: JsHeap.Value)
            =
            if isDateReceiver thisArg then
                let argc = JsArgs.count (JsArgs.current())
                setDateMs thisArg (dateMsFromValues argc arg0 arg1 arg2 arg3 arg4 arg5 arg6)
            else
                dateTimeStringFromMs (HostDate.nowUnixMs())

        and dateNow (_thisArg: JsHeap.Value) =
            numberFromMs (HostDate.nowUnixMs())

        and dateParse (_thisArg: JsHeap.Value) (arg0: JsHeap.Value) =
            let parsed = if isUndefined arg0 then invalidDateSentinel() else parseDateStringMs arg0
            if parsed = invalidDateSentinel() then nanValue() else numberFromMs parsed

        and dateUtc
            (_thisArg: JsHeap.Value)
            (arg0: JsHeap.Value)
            (arg1: JsHeap.Value)
            (arg2: JsHeap.Value)
            (arg3: JsHeap.Value)
            (arg4: JsHeap.Value)
            (arg5: JsHeap.Value)
            (arg6: JsHeap.Value)
            =
            let argc = JsArgs.count (JsArgs.current())
            if argc = 0L then
                nanValue()
            else
                let y = finiteIntOrInvalid arg0 (argc >= 1L) 1970L
                let mo = finiteIntOrInvalid arg1 (argc >= 2L) 0L
                let d = finiteIntOrInvalid arg2 (argc >= 3L) 1L
                let h = finiteIntOrInvalid arg3 (argc >= 4L) 0L
                let mi = finiteIntOrInvalid arg4 (argc >= 5L) 0L
                let s = finiteIntOrInvalid arg5 (argc >= 6L) 0L
                let milli = finiteIntOrInvalid arg6 (argc >= 7L) 0L
                if y = invalidDateSentinel() || mo = invalidDateSentinel() || d = invalidDateSentinel()
                   || h = invalidDateSentinel() || mi = invalidDateSentinel() || s = invalidDateSentinel()
                   || milli = invalidDateSentinel() then
                    nanValue()
                else
                    let clipped = timeClipMs (makeUtcMillis y mo d h mi s milli)
                    if clipped = invalidDateSentinel() then nanValue() else numberFromMs clipped

        and intOrNanFromMs (thisArg: JsHeap.Value) (part: int64) =
            let ms = dateMs thisArg
            if ms = invalidDateSentinel() then nanValue()
            elif part = 0L then JsHeap.int (yearFromMs ms)
            elif part = 1L then JsHeap.int (monthFromMs ms)
            elif part = 2L then JsHeap.int (dateFromMs ms)
            elif part = 3L then JsHeap.int (hourFromMs ms)
            elif part = 4L then JsHeap.int (minuteFromMs ms)
            elif part = 5L then JsHeap.int (secondFromMs ms)
            elif part = 6L then JsHeap.int (millisecondFromMs ms)
            else JsHeap.int (dayOfWeekFromDay (dayFromMs ms))

        and getTime (thisArg: JsHeap.Value) =
            dateMsValue thisArg

        and getFullYear (thisArg: JsHeap.Value) =
            intOrNanFromMs thisArg 0L

        and getMonth (thisArg: JsHeap.Value) =
            intOrNanFromMs thisArg 1L

        and getDate (thisArg: JsHeap.Value) =
            intOrNanFromMs thisArg 2L

        and getHours (thisArg: JsHeap.Value) =
            intOrNanFromMs thisArg 3L

        and getMinutes (thisArg: JsHeap.Value) =
            intOrNanFromMs thisArg 4L

        and getSeconds (thisArg: JsHeap.Value) =
            intOrNanFromMs thisArg 5L

        and getMilliseconds (thisArg: JsHeap.Value) =
            intOrNanFromMs thisArg 6L

        and getDay (thisArg: JsHeap.Value) =
            intOrNanFromMs thisArg 7L

        and getTimezoneOffset (thisArg: JsHeap.Value) =
            if dateMs thisArg = invalidDateSentinel() then nanValue() else JsHeap.int 0L

        and toISOString (thisArg: JsHeap.Value) =
            let ms = dateMs thisArg
            if ms = invalidDateSentinel() then
                JsHeap.throwValue (rangeError (JsHeap.stringLiteral "Invalid time value"))
            else
                dateIsoStringFromMs ms

        and toDateString (thisArg: JsHeap.Value) =
            dateOnlyStringFromMs (dateMs thisArg)

        and toTimeString (thisArg: JsHeap.Value) =
            timeOnlyStringFromMs (dateMs thisArg)

        and toString (thisArg: JsHeap.Value) =
            dateTimeStringFromMs (dateMs thisArg)

        and toJSON (thisArg: JsHeap.Value) =
            if dateMs thisArg = invalidDateSentinel() then JsHeap.null_()
            else toISOString thisArg

        /// Date.prototype[Symbol.toPrimitive]: a Date converts to its string unless a
        /// number is asked for (so `date + 1` concatenates and `date - 1` subtracts).
        and dateToPrimitive (thisArg: JsHeap.Value) (hint: JsHeap.Value) =
            if JsHeap.kind hint = JsHeap.ValueKind.string
               && JsHeap.strictEquals hint (JsHeap.stringLiteral "number") = JsHeap.bool true then
                getTime thisArg
            else
                toString thisArg

        and toLocaleFormatted (thisArg: JsHeap.Value) (locales: JsHeap.Value) (options: JsHeap.Value) (mode: int64) =
            let ms = dateMs thisArg
            if ms = invalidDateSentinel() then
                JsHeap.stringLiteral "Invalid Date"
            else
                let intl = JsHeap.get (JsHeap.globalThis()) (JsHeap.nameLiteral "Intl")
                let dtfCtor = if usable intl then JsHeap.get intl (JsHeap.nameLiteral "DateTimeFormat") else JsHeap.undefined()
                if JsHeap.kind dtfCtor = JsHeap.ValueKind.function_ then
                    let effOpts =
                        if usable options then options
                        else
                            let d = JsHeap.newObject()
                            if mode = 0L || mode = 2L then
                                JsHeap.set d (JsHeap.nameLiteral "year") (JsHeap.stringLiteral "numeric") |> ignore
                                JsHeap.set d (JsHeap.nameLiteral "month") (JsHeap.stringLiteral "numeric") |> ignore
                                JsHeap.set d (JsHeap.nameLiteral "day") (JsHeap.stringLiteral "numeric") |> ignore
                            if mode = 1L || mode = 2L then
                                JsHeap.set d (JsHeap.nameLiteral "hour") (JsHeap.stringLiteral "numeric") |> ignore
                                JsHeap.set d (JsHeap.nameLiteral "minute") (JsHeap.stringLiteral "2-digit") |> ignore
                                JsHeap.set d (JsHeap.nameLiteral "second") (JsHeap.stringLiteral "2-digit") |> ignore
                            d
                    let fmt = JsHeap.call2 dtfCtor intl locales effOpts
                    let fmtFn = JsHeap.get fmt (JsHeap.nameLiteral "format")
                    if JsHeap.kind fmtFn = JsHeap.ValueKind.function_ then JsHeap.call1 fmtFn fmt thisArg
                    else dateTimeStringFromMs ms
                elif mode = 0L then toDateString thisArg
                elif mode = 1L then toTimeString thisArg
                else dateTimeStringFromMs ms

        and toLocaleDateString (thisArg: JsHeap.Value) (locales: JsHeap.Value) (options: JsHeap.Value) =
            toLocaleFormatted thisArg locales options 0L

        and toLocaleTimeString (thisArg: JsHeap.Value) (locales: JsHeap.Value) (options: JsHeap.Value) =
            toLocaleFormatted thisArg locales options 1L

        and toLocaleString (thisArg: JsHeap.Value) (locales: JsHeap.Value) (options: JsHeap.Value) =
            toLocaleFormatted thisArg locales options 2L

        and setTime (thisArg: JsHeap.Value) (arg0: JsHeap.Value) =
            let bits = JsHeap.float64Bits arg0
            if isNanBits bits || not (isFiniteBits bits) then
                setDateMs thisArg (invalidDateSentinel()) |> ignore
                nanValue()
            else
                let next = timeClipMs (Float.toInt bits)
                setDateMs thisArg next |> ignore
                if next = invalidDateSentinel() then nanValue() else numberFromMs next

        and setDateParts (thisArg: JsHeap.Value) (y: int64) (mo: int64) (d: int64) (h: int64) (mi: int64) (s: int64) (milli: int64) =
            if y = invalidDateSentinel() || mo = invalidDateSentinel() || d = invalidDateSentinel()
               || h = invalidDateSentinel() || mi = invalidDateSentinel() || s = invalidDateSentinel()
               || milli = invalidDateSentinel() then
                setDateMs thisArg (invalidDateSentinel()) |> ignore
                nanValue()
            else
                let next = timeClipMs (makeUtcMillisExact y mo d h mi s milli)
                setDateMs thisArg next |> ignore
                if next = invalidDateSentinel() then nanValue() else numberFromMs next

        and setFullYear (thisArg: JsHeap.Value) (arg0: JsHeap.Value) (arg1: JsHeap.Value) (arg2: JsHeap.Value) =
            let rawCurrent = dateMs thisArg
            let current = if rawCurrent = invalidDateSentinel() then 0L else rawCurrent
            let y = finiteIntOrInvalid arg0 true 0L
            let mo = if isUndefined arg1 then monthFromMs current else finiteIntOrInvalid arg1 true 0L
            let d = if isUndefined arg2 then dateFromMs current else finiteIntOrInvalid arg2 true 0L
            setDateParts thisArg y mo d (hourFromMs current) (minuteFromMs current) (secondFromMs current) (millisecondFromMs current)

        and setMonth (thisArg: JsHeap.Value) (arg0: JsHeap.Value) (arg1: JsHeap.Value) =
            let current = dateMs thisArg
            if current = invalidDateSentinel() then
                nanValue()
            else
                let mo = finiteIntOrInvalid arg0 true 0L
                let d = if isUndefined arg1 then dateFromMs current else finiteIntOrInvalid arg1 true 0L
                setDateParts thisArg (yearFromMs current) mo d (hourFromMs current) (minuteFromMs current) (secondFromMs current) (millisecondFromMs current)

        and setDate (thisArg: JsHeap.Value) (arg0: JsHeap.Value) =
            let current = dateMs thisArg
            if current = invalidDateSentinel() then
                nanValue()
            else
                let d = finiteIntOrInvalid arg0 true 0L
                setDateParts thisArg (yearFromMs current) (monthFromMs current) d (hourFromMs current) (minuteFromMs current) (secondFromMs current) (millisecondFromMs current)

        and setHours (thisArg: JsHeap.Value) (arg0: JsHeap.Value) (arg1: JsHeap.Value) (arg2: JsHeap.Value) (arg3: JsHeap.Value) =
            let current = dateMs thisArg
            if current = invalidDateSentinel() then
                nanValue()
            else
                let h = finiteIntOrInvalid arg0 true 0L
                let mi = if isUndefined arg1 then minuteFromMs current else finiteIntOrInvalid arg1 true 0L
                let s = if isUndefined arg2 then secondFromMs current else finiteIntOrInvalid arg2 true 0L
                let milli = if isUndefined arg3 then millisecondFromMs current else finiteIntOrInvalid arg3 true 0L
                setDateParts thisArg (yearFromMs current) (monthFromMs current) (dateFromMs current) h mi s milli

        and setMinutes (thisArg: JsHeap.Value) (arg0: JsHeap.Value) (arg1: JsHeap.Value) (arg2: JsHeap.Value) =
            let current = dateMs thisArg
            if current = invalidDateSentinel() then
                nanValue()
            else
                let mi = finiteIntOrInvalid arg0 true 0L
                let s = if isUndefined arg1 then secondFromMs current else finiteIntOrInvalid arg1 true 0L
                let milli = if isUndefined arg2 then millisecondFromMs current else finiteIntOrInvalid arg2 true 0L
                setDateParts thisArg (yearFromMs current) (monthFromMs current) (dateFromMs current) (hourFromMs current) mi s milli

        and setSeconds (thisArg: JsHeap.Value) (arg0: JsHeap.Value) (arg1: JsHeap.Value) =
            let current = dateMs thisArg
            if current = invalidDateSentinel() then
                nanValue()
            else
                let s = finiteIntOrInvalid arg0 true 0L
                let milli = if isUndefined arg1 then millisecondFromMs current else finiteIntOrInvalid arg1 true 0L
                setDateParts thisArg (yearFromMs current) (monthFromMs current) (dateFromMs current) (hourFromMs current) (minuteFromMs current) s milli

        and setMilliseconds (thisArg: JsHeap.Value) (arg0: JsHeap.Value) =
            let current = dateMs thisArg
            if current = invalidDateSentinel() then
                nanValue()
            else
                let milli = finiteIntOrInvalid arg0 true 0L
                setDateParts thisArg (yearFromMs current) (monthFromMs current) (dateFromMs current) (hourFromMs current) (minuteFromMs current) (secondFromMs current) milli

        let dateClass =
            JsClass.defineNamedClass<DateBrand, _>
                (JsHeap.nameLiteral "Date")
                (JsHeap.nameLiteral "Date")
                dateConstructor
                (objectPrototype())
            |> JsClass.defineNamedClassMethod (JsHeap.nameLiteral "getTime") (JsHeap.nameLiteral "Date.prototype.getTime") getTime
            |> JsClass.defineNamedClassMethod (JsHeap.nameLiteral "valueOf") (JsHeap.nameLiteral "Date.prototype.valueOf") getTime
            |> JsClass.defineNamedClassMethod (JsHeap.nameLiteral "@@2") (JsHeap.nameLiteral "[Symbol.toPrimitive]") dateToPrimitive
            |> JsClass.defineNamedClassMethod (JsHeap.nameLiteral "getFullYear") (JsHeap.nameLiteral "Date.prototype.getFullYear") getFullYear
            |> JsClass.defineNamedClassMethod (JsHeap.nameLiteral "getMonth") (JsHeap.nameLiteral "Date.prototype.getMonth") getMonth
            |> JsClass.defineNamedClassMethod (JsHeap.nameLiteral "getDate") (JsHeap.nameLiteral "Date.prototype.getDate") getDate
            |> JsClass.defineNamedClassMethod (JsHeap.nameLiteral "getHours") (JsHeap.nameLiteral "Date.prototype.getHours") getHours
            |> JsClass.defineNamedClassMethod (JsHeap.nameLiteral "getMinutes") (JsHeap.nameLiteral "Date.prototype.getMinutes") getMinutes
            |> JsClass.defineNamedClassMethod (JsHeap.nameLiteral "getSeconds") (JsHeap.nameLiteral "Date.prototype.getSeconds") getSeconds
            |> JsClass.defineNamedClassMethod (JsHeap.nameLiteral "getMilliseconds") (JsHeap.nameLiteral "Date.prototype.getMilliseconds") getMilliseconds
            |> JsClass.defineNamedClassMethod (JsHeap.nameLiteral "getDay") (JsHeap.nameLiteral "Date.prototype.getDay") getDay
            |> JsClass.defineNamedClassMethod (JsHeap.nameLiteral "getTimezoneOffset") (JsHeap.nameLiteral "Date.prototype.getTimezoneOffset") getTimezoneOffset
            |> JsClass.defineNamedClassMethod (JsHeap.nameLiteral "getUTCFullYear") (JsHeap.nameLiteral "Date.prototype.getUTCFullYear") getFullYear
            |> JsClass.defineNamedClassMethod (JsHeap.nameLiteral "getUTCMonth") (JsHeap.nameLiteral "Date.prototype.getUTCMonth") getMonth
            |> JsClass.defineNamedClassMethod (JsHeap.nameLiteral "getUTCDate") (JsHeap.nameLiteral "Date.prototype.getUTCDate") getDate
            |> JsClass.defineNamedClassMethod (JsHeap.nameLiteral "getUTCHours") (JsHeap.nameLiteral "Date.prototype.getUTCHours") getHours
            |> JsClass.defineNamedClassMethod (JsHeap.nameLiteral "getUTCMinutes") (JsHeap.nameLiteral "Date.prototype.getUTCMinutes") getMinutes
            |> JsClass.defineNamedClassMethod (JsHeap.nameLiteral "getUTCSeconds") (JsHeap.nameLiteral "Date.prototype.getUTCSeconds") getSeconds
            |> JsClass.defineNamedClassMethod (JsHeap.nameLiteral "getUTCMilliseconds") (JsHeap.nameLiteral "Date.prototype.getUTCMilliseconds") getMilliseconds
            |> JsClass.defineNamedClassMethod (JsHeap.nameLiteral "getUTCDay") (JsHeap.nameLiteral "Date.prototype.getUTCDay") getDay
            |> JsClass.defineNamedClassMethod (JsHeap.nameLiteral "toISOString") (JsHeap.nameLiteral "Date.prototype.toISOString") toISOString
            |> JsClass.defineNamedClassMethod (JsHeap.nameLiteral "toUTCString") (JsHeap.nameLiteral "Date.prototype.toUTCString") toString
            |> JsClass.defineNamedClassMethod (JsHeap.nameLiteral "toGMTString") (JsHeap.nameLiteral "Date.prototype.toGMTString") toString
            |> JsClass.defineNamedClassMethod (JsHeap.nameLiteral "toString") (JsHeap.nameLiteral "Date.prototype.toString") toString
            |> JsClass.defineNamedClassMethod (JsHeap.nameLiteral "toDateString") (JsHeap.nameLiteral "Date.prototype.toDateString") toDateString
            |> JsClass.defineNamedClassMethod (JsHeap.nameLiteral "toTimeString") (JsHeap.nameLiteral "Date.prototype.toTimeString") toTimeString
            |> JsClass.defineNamedClassMethod (JsHeap.nameLiteral "toJSON") (JsHeap.nameLiteral "Date.prototype.toJSON") toJSON
            |> JsClass.defineNamedClassMethod (JsHeap.nameLiteral "toLocaleDateString") (JsHeap.nameLiteral "Date.prototype.toLocaleDateString") toLocaleDateString
            |> JsClass.defineNamedClassMethod (JsHeap.nameLiteral "toLocaleTimeString") (JsHeap.nameLiteral "Date.prototype.toLocaleTimeString") toLocaleTimeString
            |> JsClass.defineNamedClassMethod (JsHeap.nameLiteral "toLocaleString") (JsHeap.nameLiteral "Date.prototype.toLocaleString") toLocaleString
            |> JsClass.defineNamedClassMethod (JsHeap.nameLiteral "setTime") (JsHeap.nameLiteral "Date.prototype.setTime") setTime
            |> JsClass.defineNamedClassMethod (JsHeap.nameLiteral "setFullYear") (JsHeap.nameLiteral "Date.prototype.setFullYear") setFullYear
            |> JsClass.defineNamedClassMethod (JsHeap.nameLiteral "setMonth") (JsHeap.nameLiteral "Date.prototype.setMonth") setMonth
            |> JsClass.defineNamedClassMethod (JsHeap.nameLiteral "setDate") (JsHeap.nameLiteral "Date.prototype.setDate") setDate
            |> JsClass.defineNamedClassMethod (JsHeap.nameLiteral "setHours") (JsHeap.nameLiteral "Date.prototype.setHours") setHours
            |> JsClass.defineNamedClassMethod (JsHeap.nameLiteral "setMinutes") (JsHeap.nameLiteral "Date.prototype.setMinutes") setMinutes
            |> JsClass.defineNamedClassMethod (JsHeap.nameLiteral "setSeconds") (JsHeap.nameLiteral "Date.prototype.setSeconds") setSeconds
            |> JsClass.defineNamedClassMethod (JsHeap.nameLiteral "setMilliseconds") (JsHeap.nameLiteral "Date.prototype.setMilliseconds") setMilliseconds
            |> JsClass.defineNamedClassMethod (JsHeap.nameLiteral "setUTCFullYear") (JsHeap.nameLiteral "Date.prototype.setUTCFullYear") setFullYear
            |> JsClass.defineNamedClassMethod (JsHeap.nameLiteral "setUTCMonth") (JsHeap.nameLiteral "Date.prototype.setUTCMonth") setMonth
            |> JsClass.defineNamedClassMethod (JsHeap.nameLiteral "setUTCDate") (JsHeap.nameLiteral "Date.prototype.setUTCDate") setDate
            |> JsClass.defineNamedClassMethod (JsHeap.nameLiteral "setUTCHours") (JsHeap.nameLiteral "Date.prototype.setUTCHours") setHours
            |> JsClass.defineNamedClassMethod (JsHeap.nameLiteral "setUTCMinutes") (JsHeap.nameLiteral "Date.prototype.setUTCMinutes") setMinutes
            |> JsClass.defineNamedClassMethod (JsHeap.nameLiteral "setUTCSeconds") (JsHeap.nameLiteral "Date.prototype.setUTCSeconds") setSeconds
            |> JsClass.defineNamedClassMethod (JsHeap.nameLiteral "setUTCMilliseconds") (JsHeap.nameLiteral "Date.prototype.setUTCMilliseconds") setMilliseconds
            |> JsClass.defineNamedStaticMethod (JsHeap.nameLiteral "now") (JsHeap.nameLiteral "Date.now") dateNow
            |> JsClass.defineNamedStaticMethod (JsHeap.nameLiteral "parse") (JsHeap.nameLiteral "Date.parse") dateParse
            |> JsClass.defineNamedStaticMethod (JsHeap.nameLiteral "UTC") (JsHeap.nameLiteral "Date.UTC") dateUtc

        publish (JsHeap.nameLiteral "Date") (JsClass.classConstructor dateClass)
    @>
