/// GC-mode QuoteLang Date constructor and prototype surface.
///
/// Managed code supplies only a primitive Unix millisecond clock. Date objects,
/// prototype methods, argument coercion, and object state are JIT-owned.
module Js.QuoteLang.DateRuntime

open Microsoft.FSharp.Quotations
module Float = Js.QuoteLang.Float
module HostDate = Js.QuoteLang.HostDate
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
            let maxTimeMs = 8640000000000000L
            if ms = invalidDateSentinel() || ms > maxTimeMs || ms < -maxTimeMs then
                invalidDateSentinel()
            else
                ms

        and finiteIntOrInvalid (value: JsHeap.Value) (nullToFallback: bool) (fallback: int64) =
            if isUndefined value then
                invalidDateSentinel()
            elif JsHeap.kind value = JsHeap.ValueKind.null_ then
                if nullToFallback then fallback else invalidDateSentinel()
            else
                let bits = JsHeap.float64Bits value
                if isNanBits bits || not (isFiniteBits bits) then
                    invalidDateSentinel()
                else
                    Float.toInt bits

        and numberFromMs (ms: int64) =
            JsHeap.numberFromFloat64Bits (Float.fromInt ms)

        and nanValue () =
            JsHeap.numberFromFloat64Bits (nanBits())

        and intFromNumberOr (fallback: int64) (value: JsHeap.Value) =
            if isUndefinedOrNull value then
                fallback
            else
                let bits = JsHeap.float64Bits value
                if isNanBits bits then fallback else Float.toInt bits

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
            JsHeap.hiddenSet result JsHeap.HiddenSlot.dateMs (numberFromMs ms) |> ignore
            result

        and dateMs (thisArg: JsHeap.Value) =
            let stored = JsHeap.hiddenGet thisArg JsHeap.HiddenSlot.dateMs
            if JsHeap.kind stored = JsHeap.ValueKind.number then
                Float.toInt (JsHeap.float64Bits stored)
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

        and makeUtcMillisExact (yearArg: int64) (monthArg: int64) (dayArg: int64) (hourArg: int64) (minuteArg: int64) (secondArg: int64) (msArg: int64) =
            let year = yearArg + floorDiv monthArg 12L
            let month0 = floorMod monthArg 12L
            let month = month0 + 1L
            let adjustedYear = year - (if month <= 2L then 1L else 0L)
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

        and digitAt (text: JsHeap.Value) (index: int64) =
            let c = JsHeap.stringCharCodeAt text index
            if c >= 48L && c <= 57L then c - 48L else -1L

        and codeAtOr (text: JsHeap.Value) (index: int64) (fallback: int64) =
            if index < JsHeap.stringLength text then JsHeap.stringCharCodeAt text index else fallback

        and parse2 (text: JsHeap.Value) (index: int64) =
            let a = digitAt text index
            let b = digitAt text (index + 1L)
            if a < 0L || b < 0L then invalidDateSentinel() else a * 10L + b

        and parse3 (text: JsHeap.Value) (index: int64) =
            let a = digitAt text index
            let b = digitAt text (index + 1L)
            let c = digitAt text (index + 2L)
            if a < 0L || b < 0L || c < 0L then invalidDateSentinel() else a * 100L + b * 10L + c

        and parse4 (text: JsHeap.Value) (index: int64) =
            let a = digitAt text index
            let b = digitAt text (index + 1L)
            let c = digitAt text (index + 2L)
            let d = digitAt text (index + 3L)
            if a < 0L || b < 0L || c < 0L || d < 0L then invalidDateSentinel()
            else ((a * 10L + b) * 10L + c) * 10L + d

        and fractionDigitsEnd (text: JsHeap.Value) (index: int64) =
            if index < JsHeap.stringLength text && digitAt text index >= 0L then fractionDigitsEnd text (index + 1L) else index

        and parseTimezoneOffsetMs (text: JsHeap.Value) (index: int64) =
            let len = JsHeap.stringLength text
            if index >= len then
                0L
            else
                let marker = codeAtOr text index 0L
                if marker = 90L then
                    0L
                elif (marker = 43L || marker = 45L) && index + 2L < len then
                    // +HH:MM, +HHMM or +HH
                    let hours = parse2 text (index + 1L)
                    let minutes =
                        if index + 3L >= len then 0L
                        elif codeAtOr text (index + 3L) 0L = 58L then parse2 text (index + 4L)
                        else parse2 text (index + 3L)
                    if hours = invalidDateSentinel() || minutes = invalidDateSentinel()
                       || hours > 23L || minutes > 59L then
                        invalidDateSentinel()
                    else
                        let total = (hours * 60L + minutes) * msPerMinute()
                        if marker = 43L then total else -total
                else
                    0L

        and parseIsoDateMs (value: JsHeap.Value) =
            let text = JsHeap.toString value
            let len = JsHeap.stringLength text
            if len < 10L || codeAtOr text 4L 0L <> 45L || codeAtOr text 7L 0L <> 45L then
                invalidDateSentinel()
            else
                let year = parse4 text 0L
                let month = parse2 text 5L
                let day = parse2 text 8L
                if year = invalidDateSentinel() || month = invalidDateSentinel() || day = invalidDateSentinel() then
                    invalidDateSentinel()
                else
                    // THH:MM, then :SS, then a fraction of any length (milliseconds from its first
                    // three digits), then the zone.
                    let hasTime = len >= 16L && (codeAtOr text 10L 0L = 84L || codeAtOr text 10L 0L = 32L)
                                  && codeAtOr text 13L 0L = 58L
                    let hasSeconds = hasTime && len >= 19L && codeAtOr text 16L 0L = 58L
                    let hour = if hasTime then parse2 text 11L else 0L
                    let minute = if hasTime then parse2 text 14L else 0L
                    let second = if hasSeconds then parse2 text 17L else 0L
                    let hasFraction = hasSeconds && len >= 21L && codeAtOr text 19L 0L = 46L && digitAt text 20L >= 0L
                    let fractionEnd = if hasFraction then fractionDigitsEnd text 20L else 0L
                    let millis =
                        if hasFraction then
                            let d1 = digitAt text 20L
                            let d2 = if fractionEnd > 21L then digitAt text 21L else 0L
                            let d3 = if fractionEnd > 22L then digitAt text 22L else 0L
                            d1 * 100L + d2 * 10L + d3
                        else
                            0L
                    let zoneIndex =
                        if hasFraction then fractionEnd
                        elif hasSeconds then 19L
                        elif hasTime then 16L
                        else 10L
                    let zoneOffset = parseTimezoneOffsetMs text zoneIndex
                    if month < 1L || month > 12L || day < 1L || day > 31L
                       || hour = invalidDateSentinel() || minute = invalidDateSentinel()
                       || second = invalidDateSentinel() || millis = invalidDateSentinel()
                       || zoneOffset = invalidDateSentinel() then
                        invalidDateSentinel()
                    else
                        makeUtcMillis year (month - 1L) day hour minute second millis - zoneOffset

        and dateMsFromValues
            (arg0: JsHeap.Value)
            (arg1: JsHeap.Value)
            (arg2: JsHeap.Value)
            (arg3: JsHeap.Value)
            (arg4: JsHeap.Value)
            (arg5: JsHeap.Value)
            (arg6: JsHeap.Value)
            =
            if isUndefined arg0 && isUndefined arg1 then
                HostDate.nowUnixMs()
            elif isUndefined arg1 then
                if JsHeap.kind arg0 = JsHeap.ValueKind.string then
                    let parsed = parseIsoDateMs arg0
                    if parsed = invalidDateSentinel() then 0L else parsed
                else
                    intFromNumberOr 0L arg0
            else
                makeUtcMillis
                    (intFromNumberOr 1970L arg0)
                    (intFromNumberOr 0L arg1)
                    (intFromNumberOr 1L arg2)
                    (intFromNumberOr 0L arg3)
                    (intFromNumberOr 0L arg4)
                    (intFromNumberOr 0L arg5)
                    (intFromNumberOr 0L arg6)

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
            dateIsoStringFromMs ms

        and dateOnlyStringFromMs (ms: int64) =
            JsHeap.stringSlice (dateIsoStringFromMs ms) 0L 10L

        and timeOnlyStringFromMs (ms: int64) =
            JsHeap.concat (JsHeap.stringSlice (dateIsoStringFromMs ms) 11L 12L) (JsHeap.stringLiteral " GMT+0000")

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
                setDateMs thisArg (dateMsFromValues arg0 arg1 arg2 arg3 arg4 arg5 arg6)
            else
                dateTimeStringFromMs (HostDate.nowUnixMs())

        and dateNow (_thisArg: JsHeap.Value) =
            numberFromMs (HostDate.nowUnixMs())

        and dateParse (_thisArg: JsHeap.Value) (arg0: JsHeap.Value) =
            let parsed = if isUndefined arg0 then invalidDateSentinel() else parseIsoDateMs arg0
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
            if isUndefined arg0 then
                nanValue()
            else
                numberFromMs
                    (makeUtcMillis
                        (intFromNumberOr 1970L arg0)
                        (intFromNumberOr 0L arg1)
                        (intFromNumberOr 1L arg2)
                        (intFromNumberOr 0L arg3)
                        (intFromNumberOr 0L arg4)
                        (intFromNumberOr 0L arg5)
                        (intFromNumberOr 0L arg6))

        and getTime (thisArg: JsHeap.Value) =
            dateMsValue thisArg

        and getFullYear (thisArg: JsHeap.Value) =
            JsHeap.int (yearFromMs (dateMs thisArg))

        and getMonth (thisArg: JsHeap.Value) =
            JsHeap.int (monthFromMs (dateMs thisArg))

        and getDate (thisArg: JsHeap.Value) =
            JsHeap.int (dateFromMs (dateMs thisArg))

        and getHours (thisArg: JsHeap.Value) =
            JsHeap.int (hourFromMs (dateMs thisArg))

        and getMinutes (thisArg: JsHeap.Value) =
            JsHeap.int (minuteFromMs (dateMs thisArg))

        and getSeconds (thisArg: JsHeap.Value) =
            JsHeap.int (secondFromMs (dateMs thisArg))

        and getMilliseconds (thisArg: JsHeap.Value) =
            JsHeap.int (millisecondFromMs (dateMs thisArg))

        and getDay (thisArg: JsHeap.Value) =
            JsHeap.int (dayOfWeekFromDay (dayFromMs (dateMs thisArg)))

        and getTimezoneOffset (_thisArg: JsHeap.Value) =
            JsHeap.int 0L

        and toISOString (thisArg: JsHeap.Value) =
            dateIsoStringFromMs (dateMs thisArg)

        and toDateString (thisArg: JsHeap.Value) =
            dateOnlyStringFromMs (dateMs thisArg)

        and toTimeString (thisArg: JsHeap.Value) =
            timeOnlyStringFromMs (dateMs thisArg)

        and toString (thisArg: JsHeap.Value) =
            dateTimeStringFromMs (dateMs thisArg)

        and toJSON (thisArg: JsHeap.Value) =
            toISOString thisArg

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
            |> JsClass.defineNamedStaticMethod (JsHeap.nameLiteral "now") (JsHeap.nameLiteral "Date.now") dateNow
            |> JsClass.defineNamedStaticMethod (JsHeap.nameLiteral "parse") (JsHeap.nameLiteral "Date.parse") dateParse
            |> JsClass.defineNamedStaticMethod (JsHeap.nameLiteral "UTC") (JsHeap.nameLiteral "Date.UTC") dateUtc

        publish (JsHeap.nameLiteral "Date") (JsClass.classConstructor dateClass)
    @>
