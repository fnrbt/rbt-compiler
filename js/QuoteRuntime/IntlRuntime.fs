/// Minimal JIT-owned Intl surface for browser code.
///
/// This intentionally starts with the pieces common page code expects during
/// bootstrap: DateTimeFormat.resolvedOptions(), NumberFormat.format(), and
/// supportedLocalesOf(). Formatting is simple but deterministic and keeps the
/// object graph on the JS heap. PluralRules, ListFormat and RelativeTimeFormat follow
/// the English (CLDR "en") rules whatever the locale.
module Js.QuoteLang.IntlRuntime

open Microsoft.FSharp.Quotations
module Float = Js.QuoteLang.Float
module JsClass = Js.QuoteLang.JsClass
module JsHeap = Js.QuoteLang.JsHeap
module JsObjectDef = Js.QuoteLang.JsObjectDef

type IntlBrand = IntlBrand
type DateTimeFormatBrand = DateTimeFormatBrand
type DateTimeFormatOptionsBrand = DateTimeFormatOptionsBrand
type NumberFormatBrand = NumberFormatBrand
type NumberFormatOptionsBrand = NumberFormatOptionsBrand
type DisplayNamesBrand = DisplayNamesBrand
type DisplayNamesOptionsBrand = DisplayNamesOptionsBrand
type SupportedLocalesBrand = SupportedLocalesBrand
type PluralRulesBrand = PluralRulesBrand
type PluralRulesOptionsBrand = PluralRulesOptionsBrand
type ListFormatBrand = ListFormatBrand
type RelativeTimeFormatBrand = RelativeTimeFormatBrand
type CollatorBrand = CollatorBrand
type CollatorOptionsBrand = CollatorOptionsBrand
type DurationFormatBrand = DurationFormatBrand
type DurationFormatOptionsBrand = DurationFormatOptionsBrand

let intlGlobalsQuotation : Expr<JsHeap.Value> =
    <@
        let rec usable (value: JsHeap.Value) =
            let kind = JsHeap.kind value
            kind <> JsHeap.ValueKind.undefined && kind <> JsHeap.ValueKind.null_

        and isObjectLike (value: JsHeap.Value) =
            let kind = JsHeap.kind value
            kind = JsHeap.ValueKind.object || kind = JsHeap.ValueKind.array || kind = JsHeap.ValueKind.function_

        and objectPrototype () =
            let objectCtor = JsHeap.get (JsHeap.globalThis()) (JsHeap.nameLiteral "Object")
            let proto = JsHeap.get objectCtor (JsHeap.nameLiteral "prototype")
            if usable proto then proto else JsHeap.null_()

        and intlObject () =
            let existing = JsHeap.get (JsHeap.globalThis()) (JsHeap.nameLiteral "Intl")
            if usable existing then existing else JsHeap.undefined()

        and prototypeFor (ctorName: JsHeap.Name) =
            let intl = intlObject()
            let ctor = JsHeap.get intl ctorName
            let proto = JsHeap.get ctor (JsHeap.nameLiteral "prototype")
            if usable proto then proto else objectPrototype()

        and constructorTarget (thisArg: JsHeap.Value) (ctorName: JsHeap.Name) =
            let proto = prototypeFor ctorName
            if isObjectLike thisArg && JsHeap.prototypeOf thisArg = proto then
                thisArg
            else
                JsHeap.newObjectWithPrototype proto

        and firstLocale (locales: JsHeap.Value) =
            let kind = JsHeap.kind locales
            if kind = JsHeap.ValueKind.string then
                JsHeap.toString locales
            elif kind = JsHeap.ValueKind.array && JsHeap.arrayLength locales > 0L then
                let first = JsHeap.arrayGetIndex locales 0L
                if usable first then JsHeap.toString first else JsHeap.stringLiteral "en-US"
            else
                JsHeap.stringLiteral "en-US"

        and clampIntegerDigits (value: JsHeap.Value) =
            if not (usable value) then
                1L
            else
                let raw = Float.toInt (JsHeap.float64Bits value)
                if raw < 1L then 1L
                elif raw > 21L then 21L
                else raw

        and storeLocale (target: JsHeap.Value) (locales: JsHeap.Value) =
            JsHeap.set target (JsHeap.nameLiteral "__locale") (firstLocale locales) |> ignore
            target

        and storedLocale (target: JsHeap.Value) =
            let locale = JsHeap.get target (JsHeap.nameLiteral "__locale")
            if usable locale then locale else JsHeap.stringLiteral "en-US"

        and isFunction (value: JsHeap.Value) =
            JsHeap.kind value = JsHeap.ValueKind.function_

        and sameString (left: JsHeap.Value) (right: JsHeap.Value) =
            JsHeap.kind (JsHeap.strictEquals left right) = JsHeap.ValueKind.true_

        and dtfOptStr (options: JsHeap.Value) (name: JsHeap.Name) =
            if usable options then
                let v = JsHeap.get options name
                if usable v then JsHeap.toString v else JsHeap.undefined()
            else JsHeap.undefined()

        and dtfCopyOpt (target: JsHeap.Value) (options: JsHeap.Value) (dst: JsHeap.Name) (src: JsHeap.Name) =
            let v = dtfOptStr options src
            if usable v then JsHeap.set target dst v |> ignore

        and dtfResolveStyle (options: JsHeap.Value) (target: JsHeap.Value) =
            let dStyle = dtfOptStr options (JsHeap.nameLiteral "dateStyle")
            if usable dStyle then
                if sameString dStyle (JsHeap.stringLiteral "full") then
                    JsHeap.set target (JsHeap.nameLiteral "__weekday") (JsHeap.stringLiteral "long") |> ignore
                    JsHeap.set target (JsHeap.nameLiteral "__month") (JsHeap.stringLiteral "long") |> ignore
                    JsHeap.set target (JsHeap.nameLiteral "__day") (JsHeap.stringLiteral "numeric") |> ignore
                    JsHeap.set target (JsHeap.nameLiteral "__year") (JsHeap.stringLiteral "numeric") |> ignore
                elif sameString dStyle (JsHeap.stringLiteral "long") then
                    JsHeap.set target (JsHeap.nameLiteral "__month") (JsHeap.stringLiteral "long") |> ignore
                    JsHeap.set target (JsHeap.nameLiteral "__day") (JsHeap.stringLiteral "numeric") |> ignore
                    JsHeap.set target (JsHeap.nameLiteral "__year") (JsHeap.stringLiteral "numeric") |> ignore
                elif sameString dStyle (JsHeap.stringLiteral "medium") then
                    JsHeap.set target (JsHeap.nameLiteral "__month") (JsHeap.stringLiteral "short") |> ignore
                    JsHeap.set target (JsHeap.nameLiteral "__day") (JsHeap.stringLiteral "numeric") |> ignore
                    JsHeap.set target (JsHeap.nameLiteral "__year") (JsHeap.stringLiteral "numeric") |> ignore
                elif sameString dStyle (JsHeap.stringLiteral "short") then
                    JsHeap.set target (JsHeap.nameLiteral "__month") (JsHeap.stringLiteral "numeric") |> ignore
                    JsHeap.set target (JsHeap.nameLiteral "__day") (JsHeap.stringLiteral "numeric") |> ignore
                    JsHeap.set target (JsHeap.nameLiteral "__year") (JsHeap.stringLiteral "2-digit") |> ignore
            let tStyle = dtfOptStr options (JsHeap.nameLiteral "timeStyle")
            if usable tStyle then
                JsHeap.set target (JsHeap.nameLiteral "__hour") (JsHeap.stringLiteral "numeric") |> ignore
                JsHeap.set target (JsHeap.nameLiteral "__minute") (JsHeap.stringLiteral "2-digit") |> ignore
                if not (sameString tStyle (JsHeap.stringLiteral "short")) then
                    JsHeap.set target (JsHeap.nameLiteral "__second") (JsHeap.stringLiteral "2-digit") |> ignore

        and dateTimeFormatConstructor (thisArg: JsHeap.Value) (locales: JsHeap.Value) (options: JsHeap.Value) =
            let target = constructorTarget thisArg (JsHeap.nameLiteral "DateTimeFormat")
            storeLocale target locales |> ignore
            let tz = dtfOptStr options (JsHeap.nameLiteral "timeZone")
            JsHeap.set target (JsHeap.nameLiteral "__timeZone") (if usable tz then tz else JsHeap.stringLiteral "UTC") |> ignore
            dtfCopyOpt target options (JsHeap.nameLiteral "__weekday") (JsHeap.nameLiteral "weekday")
            dtfCopyOpt target options (JsHeap.nameLiteral "__year") (JsHeap.nameLiteral "year")
            dtfCopyOpt target options (JsHeap.nameLiteral "__month") (JsHeap.nameLiteral "month")
            dtfCopyOpt target options (JsHeap.nameLiteral "__day") (JsHeap.nameLiteral "day")
            dtfCopyOpt target options (JsHeap.nameLiteral "__hour") (JsHeap.nameLiteral "hour")
            dtfCopyOpt target options (JsHeap.nameLiteral "__minute") (JsHeap.nameLiteral "minute")
            dtfCopyOpt target options (JsHeap.nameLiteral "__second") (JsHeap.nameLiteral "second")
            dtfCopyOpt target options (JsHeap.nameLiteral "__timeZoneName") (JsHeap.nameLiteral "timeZoneName")
            if usable options then
                let h12 = JsHeap.get options (JsHeap.nameLiteral "hour12")
                if JsHeap.kind h12 = JsHeap.ValueKind.false_ then
                    JsHeap.set target (JsHeap.nameLiteral "__hour12") (JsHeap.bool false) |> ignore
                elif JsHeap.kind h12 = JsHeap.ValueKind.true_ then
                    JsHeap.set target (JsHeap.nameLiteral "__hour12") (JsHeap.bool true) |> ignore
            dtfResolveStyle options target
            target

        and dateTimeFormatResolvedOptions (thisArg: JsHeap.Value) =
            let tz = JsHeap.get thisArg (JsHeap.nameLiteral "__timeZone")
            let opts =
                JsObjectDef.defineDefault<DateTimeFormatOptionsBrand> [
                    JsObjectDef.data (JsHeap.nameLiteral "locale") (storedLocale thisArg)
                    JsObjectDef.data (JsHeap.nameLiteral "calendar") (JsHeap.stringLiteral "gregory")
                    JsObjectDef.data (JsHeap.nameLiteral "numberingSystem") (JsHeap.stringLiteral "latn")
                    JsObjectDef.data (JsHeap.nameLiteral "timeZone") (if usable tz then tz else JsHeap.stringLiteral "UTC")
                ]
                |> JsObjectDef.value
            let copyResolved (dst: JsHeap.Name) (src: JsHeap.Name) =
                let v = JsHeap.get thisArg src
                if usable v then JsHeap.set opts dst v |> ignore
            copyResolved (JsHeap.nameLiteral "weekday") (JsHeap.nameLiteral "__weekday")
            copyResolved (JsHeap.nameLiteral "year") (JsHeap.nameLiteral "__year")
            copyResolved (JsHeap.nameLiteral "month") (JsHeap.nameLiteral "__month")
            copyResolved (JsHeap.nameLiteral "day") (JsHeap.nameLiteral "__day")
            copyResolved (JsHeap.nameLiteral "hour") (JsHeap.nameLiteral "__hour")
            copyResolved (JsHeap.nameLiteral "minute") (JsHeap.nameLiteral "__minute")
            copyResolved (JsHeap.nameLiteral "second") (JsHeap.nameLiteral "__second")
            opts

        and floorDivI64 (a: int64) (b: int64) =
            if a >= 0L then a / b
            else -(((-a) + b - 1L) / b)

        and pad2 (n: int64) =
            let s = JsHeap.toString (JsHeap.numberFromFloat64Bits (Float.fromInt n))
            if n < 10L && n >= 0L then JsHeap.concat (JsHeap.stringLiteral "0") s else s

        and numStr (n: int64) =
            JsHeap.toString (JsHeap.numberFromFloat64Bits (Float.fromInt n))

        and weekdayShortName (dow: int64) =
            if dow = 0L then JsHeap.stringLiteral "Sun"
            elif dow = 1L then JsHeap.stringLiteral "Mon"
            elif dow = 2L then JsHeap.stringLiteral "Tue"
            elif dow = 3L then JsHeap.stringLiteral "Wed"
            elif dow = 4L then JsHeap.stringLiteral "Thu"
            elif dow = 5L then JsHeap.stringLiteral "Fri"
            else JsHeap.stringLiteral "Sat"

        and weekdayLongName (dow: int64) =
            if dow = 0L then JsHeap.stringLiteral "Sunday"
            elif dow = 1L then JsHeap.stringLiteral "Monday"
            elif dow = 2L then JsHeap.stringLiteral "Tuesday"
            elif dow = 3L then JsHeap.stringLiteral "Wednesday"
            elif dow = 4L then JsHeap.stringLiteral "Thursday"
            elif dow = 5L then JsHeap.stringLiteral "Friday"
            else JsHeap.stringLiteral "Saturday"

        and monthShortName (m: int64) =
            if m = 1L then JsHeap.stringLiteral "Jan"
            elif m = 2L then JsHeap.stringLiteral "Feb"
            elif m = 3L then JsHeap.stringLiteral "Mar"
            elif m = 4L then JsHeap.stringLiteral "Apr"
            elif m = 5L then JsHeap.stringLiteral "May"
            elif m = 6L then JsHeap.stringLiteral "Jun"
            elif m = 7L then JsHeap.stringLiteral "Jul"
            elif m = 8L then JsHeap.stringLiteral "Aug"
            elif m = 9L then JsHeap.stringLiteral "Sep"
            elif m = 10L then JsHeap.stringLiteral "Oct"
            elif m = 11L then JsHeap.stringLiteral "Nov"
            else JsHeap.stringLiteral "Dec"

        and monthLongName (m: int64) =
            if m = 1L then JsHeap.stringLiteral "January"
            elif m = 2L then JsHeap.stringLiteral "February"
            elif m = 3L then JsHeap.stringLiteral "March"
            elif m = 4L then JsHeap.stringLiteral "April"
            elif m = 5L then JsHeap.stringLiteral "May"
            elif m = 6L then JsHeap.stringLiteral "June"
            elif m = 7L then JsHeap.stringLiteral "July"
            elif m = 8L then JsHeap.stringLiteral "August"
            elif m = 9L then JsHeap.stringLiteral "September"
            elif m = 10L then JsHeap.stringLiteral "October"
            elif m = 11L then JsHeap.stringLiteral "November"
            else JsHeap.stringLiteral "December"

        and timeZoneOffsetHours (tz: JsHeap.Value) =
            if not (usable tz) then 0L
            elif sameString tz (JsHeap.stringLiteral "America/New_York") || sameString tz (JsHeap.stringLiteral "US/Eastern") || sameString tz (JsHeap.stringLiteral "America/Toronto") then -5L
            elif sameString tz (JsHeap.stringLiteral "America/Chicago") || sameString tz (JsHeap.stringLiteral "US/Central") || sameString tz (JsHeap.stringLiteral "America/Winnipeg") then -6L
            elif sameString tz (JsHeap.stringLiteral "America/Denver") || sameString tz (JsHeap.stringLiteral "US/Mountain") || sameString tz (JsHeap.stringLiteral "America/Edmonton") then -7L
            elif sameString tz (JsHeap.stringLiteral "America/Los_Angeles") || sameString tz (JsHeap.stringLiteral "US/Pacific") || sameString tz (JsHeap.stringLiteral "America/Vancouver") then -8L
            elif sameString tz (JsHeap.stringLiteral "Europe/Berlin") || sameString tz (JsHeap.stringLiteral "Europe/Paris") then 1L
            elif sameString tz (JsHeap.stringLiteral "Asia/Tokyo") then 9L
            else 0L

        and extractEpochMs (value: JsHeap.Value) =
            let msBits =
                if JsHeap.kind value = JsHeap.ValueKind.undefined then
                    let dateCtor = JsHeap.get (JsHeap.globalThis()) (JsHeap.nameLiteral "Date")
                    let nowFn = JsHeap.get dateCtor (JsHeap.nameLiteral "now")
                    if isFunction nowFn then JsHeap.float64Bits (JsHeap.call0 nowFn dateCtor)
                    else Float.fromInt 0L
                elif isObjectLike value then
                    let getTimeFn = JsHeap.get value (JsHeap.nameLiteral "getTime")
                    if isFunction getTimeFn then JsHeap.float64Bits (JsHeap.call0 getTimeFn value)
                    else JsHeap.float64Bits value
                else
                    JsHeap.float64Bits value
            Float.toInt msBits

        and isUsDstUtcMs (epochMs: int64) (stdOffsetHrs: int64) =
            // Approximate US DST window (March..Nov) using standard-time month/day/weekday
            let shifted = epochMs + stdOffsetHrs * 3600000L
            let dayIdx = floorDivI64 shifted 86400000L
            let z = dayIdx + 719468L
            let era = (if z >= 0L then z else z - 146096L) / 146097L
            let doe = z - era * 146097L
            let yoe = (doe - doe / 1460L + doe / 36524L - doe / 146096L) / 365L
            let doy = doe - (365L * yoe + yoe / 4L - yoe / 100L)
            let mp = (5L * doy + 2L) / 153L
            let d = doy - (153L * mp + 2L) / 5L + 1L
            let m = mp + (if mp < 10L then 3L else -9L)
            let dowRaw = (dayIdx + 4L) % 7L
            let dow = if dowRaw < 0L then dowRaw + 7L else dowRaw
            if m > 3L && m < 11L then true
            elif m = 3L then
                // Second Sunday in March: d - dow >= 8
                let firstSundayOrBefore = d - dow
                firstSundayOrBefore > 7L
            elif m = 11L then
                // Before first Sunday in November: d - dow <= 0
                let prevSunday = d - dow
                prevSunday <= 0L
            else false

        and dateTimeFormatFormat (thisArg: JsHeap.Value) (value: JsHeap.Value) =
            let rawMs = extractEpochMs value
            let tz = JsHeap.get thisArg (JsHeap.nameLiteral "__timeZone")
            let stdOff = timeZoneOffsetHours tz
            let effectiveOff =
                if stdOff <= -5L && stdOff >= -8L && isUsDstUtcMs rawMs stdOff then stdOff + 1L
                else stdOff
            let adjustedMs = rawMs + effectiveOff * 3600000L
            let msPerDay = 86400000L
            let dayIdx = floorDivI64 adjustedMs msPerDay
            let remMs = adjustedMs - dayIdx * msPerDay
            let dowRaw = (dayIdx + 4L) % 7L
            let dow = if dowRaw < 0L then dowRaw + 7L else dowRaw
            let z = dayIdx + 719468L
            let era = (if z >= 0L then z else z - 146096L) / 146097L
            let doe = z - era * 146097L
            let yoe = (doe - doe / 1460L + doe / 36524L - doe / 146096L) / 365L
            let y0 = yoe + era * 400L
            let doy = doe - (365L * yoe + yoe / 4L - yoe / 100L)
            let mp = (5L * doy + 2L) / 153L
            let day = doy - (153L * mp + 2L) / 5L + 1L
            let month = mp + (if mp < 10L then 3L else -9L)
            let year = y0 + (if month <= 2L then 1L else 0L)
            let hour = remMs / 3600000L
            let minute = (remMs % 3600000L) / 60000L
            let second = (remMs % 60000L) / 1000L

            let optWeekday = JsHeap.get thisArg (JsHeap.nameLiteral "__weekday")
            let mutable optYear = JsHeap.get thisArg (JsHeap.nameLiteral "__year")
            let mutable optMonth = JsHeap.get thisArg (JsHeap.nameLiteral "__month")
            let mutable optDay = JsHeap.get thisArg (JsHeap.nameLiteral "__day")
            let optHour = JsHeap.get thisArg (JsHeap.nameLiteral "__hour")
            let optMinute = JsHeap.get thisArg (JsHeap.nameLiteral "__minute")
            let optSecond = JsHeap.get thisArg (JsHeap.nameLiteral "__second")

            if not (usable optWeekday) && not (usable optYear) && not (usable optMonth) && not (usable optDay)
               && not (usable optHour) && not (usable optMinute) && not (usable optSecond) then
                optYear <- JsHeap.stringLiteral "numeric"
                optMonth <- JsHeap.stringLiteral "numeric"
                optDay <- JsHeap.stringLiteral "numeric"

            let wordMonth =
                usable optMonth &&
                (sameString optMonth (JsHeap.stringLiteral "long")
                 || sameString optMonth (JsHeap.stringLiteral "short")
                 || sameString optMonth (JsHeap.stringLiteral "narrow"))

            let monthText =
                if not (usable optMonth) then JsHeap.stringLiteral ""
                elif sameString optMonth (JsHeap.stringLiteral "long") then monthLongName month
                elif sameString optMonth (JsHeap.stringLiteral "short") then monthShortName month
                elif sameString optMonth (JsHeap.stringLiteral "narrow") then JsHeap.stringSlice (monthShortName month) 0L 1L
                elif sameString optMonth (JsHeap.stringLiteral "2-digit") then pad2 month
                else numStr month

            let dayText =
                if not (usable optDay) then JsHeap.stringLiteral ""
                elif sameString optDay (JsHeap.stringLiteral "2-digit") then pad2 day
                else numStr day

            let yearText =
                if not (usable optYear) then JsHeap.stringLiteral ""
                elif sameString optYear (JsHeap.stringLiteral "2-digit") then pad2 (year % 100L)
                else numStr year

            let weekdayText =
                if not (usable optWeekday) then JsHeap.stringLiteral ""
                elif sameString optWeekday (JsHeap.stringLiteral "long") then weekdayLongName dow
                elif sameString optWeekday (JsHeap.stringLiteral "narrow") then JsHeap.stringSlice (weekdayShortName dow) 0L 1L
                else weekdayShortName dow

            let loc = storedLocale thisArg
            let isIsoLocale =
                (JsHeap.stringLength loc >= 5L
                 && (sameString (JsHeap.stringSlice loc 0L 5L) (JsHeap.stringLiteral "en-CA")
                     || sameString (JsHeap.stringSlice loc 0L 5L) (JsHeap.stringLiteral "en-ca")
                     || sameString (JsHeap.stringSlice loc 0L 5L) (JsHeap.stringLiteral "sv-SE")
                     || sameString (JsHeap.stringSlice loc 0L 5L) (JsHeap.stringLiteral "sv-se")))
                || (JsHeap.stringLength loc >= 2L && sameString (JsHeap.stringSlice loc 0L 2L) (JsHeap.stringLiteral "sv"))

            let mutable datePart = JsHeap.stringLiteral ""
            if wordMonth then
                let mutable md = monthText
                if usable optDay then
                    md <- JsHeap.concat md (JsHeap.concat (JsHeap.stringLiteral " ") dayText)
                if usable optYear then
                    md <- JsHeap.concat md (JsHeap.concat (JsHeap.stringLiteral ", ") yearText)
                if usable optWeekday then
                    datePart <- JsHeap.concat weekdayText (JsHeap.concat (JsHeap.stringLiteral ", ") md)
                else
                    datePart <- md
            elif isIsoLocale then
                let mutable numDate = JsHeap.stringLiteral ""
                if usable optYear then numDate <- yearText
                if usable optMonth then
                    numDate <- if JsHeap.stringLength numDate > 0L then JsHeap.concat numDate (JsHeap.concat (JsHeap.stringLiteral "-") monthText) else monthText
                if usable optDay then
                    numDate <- if JsHeap.stringLength numDate > 0L then JsHeap.concat numDate (JsHeap.concat (JsHeap.stringLiteral "-") dayText) else dayText
                if usable optWeekday then
                    datePart <-
                        if JsHeap.stringLength numDate > 0L then JsHeap.concat weekdayText (JsHeap.concat (JsHeap.stringLiteral ", ") numDate)
                        else weekdayText
                else
                    datePart <- numDate
            else
                let mutable numDate = JsHeap.stringLiteral ""
                if usable optMonth then numDate <- monthText
                if usable optDay then
                    numDate <- if JsHeap.stringLength numDate > 0L then JsHeap.concat numDate (JsHeap.concat (JsHeap.stringLiteral "/") dayText) else dayText
                if usable optYear then
                    numDate <- if JsHeap.stringLength numDate > 0L then JsHeap.concat numDate (JsHeap.concat (JsHeap.stringLiteral "/") yearText) else yearText
                if usable optWeekday then
                    datePart <-
                        if JsHeap.stringLength numDate > 0L then JsHeap.concat weekdayText (JsHeap.concat (JsHeap.stringLiteral ", ") numDate)
                        else weekdayText
                else
                    datePart <- numDate

            let tzNameOpt = JsHeap.get thisArg (JsHeap.nameLiteral "__timeZoneName")
            let tzSuffix =
                if not (usable tzNameOpt) then JsHeap.stringLiteral ""
                else
                    let abbr =
                        if effectiveOff = -4L then JsHeap.stringLiteral "EDT"
                        elif effectiveOff = -5L then
                            if stdOff = -5L then JsHeap.stringLiteral "EST" else JsHeap.stringLiteral "CDT"
                        elif effectiveOff = -6L then
                            if stdOff = -6L then JsHeap.stringLiteral "CST" else JsHeap.stringLiteral "MDT"
                        elif effectiveOff = -7L then
                            if stdOff = -7L then JsHeap.stringLiteral "MST" else JsHeap.stringLiteral "PDT"
                        elif effectiveOff = -8L then JsHeap.stringLiteral "PST"
                        else JsHeap.stringLiteral "UTC"
                    JsHeap.concat (JsHeap.stringLiteral " ") abbr

            let hasTime = usable optHour || usable optMinute || usable optSecond
            if not hasTime then
                if JsHeap.stringLength tzSuffix > 0L && JsHeap.stringLength datePart > 0L then
                    JsHeap.concat datePart tzSuffix
                else datePart
            else
                let h12Flag = JsHeap.get thisArg (JsHeap.nameLiteral "__hour12")
                let use12 = JsHeap.kind h12Flag <> JsHeap.ValueKind.false_
                let mutable hVal = hour
                let ampm =
                    if not use12 then JsHeap.stringLiteral ""
                    elif hour >= 12L then
                        hVal <- if hour > 12L then hour - 12L else 12L
                        JsHeap.stringLiteral " PM"
                    else
                        hVal <- if hour = 0L then 12L else hour
                        JsHeap.stringLiteral " AM"
                let mutable timePart = JsHeap.stringLiteral ""
                if usable optHour then
                    timePart <- if sameString optHour (JsHeap.stringLiteral "2-digit") then pad2 hVal else numStr hVal
                if usable optMinute then
                    timePart <- if JsHeap.stringLength timePart > 0L then JsHeap.concat timePart (JsHeap.concat (JsHeap.stringLiteral ":") (pad2 minute)) else pad2 minute
                if usable optSecond then
                    timePart <- if JsHeap.stringLength timePart > 0L then JsHeap.concat timePart (JsHeap.concat (JsHeap.stringLiteral ":") (pad2 second)) else pad2 second
                timePart <- JsHeap.concat timePart (JsHeap.concat ampm tzSuffix)
                if JsHeap.stringLength datePart > 0L then JsHeap.concat datePart (JsHeap.concat (JsHeap.stringLiteral ", ") timePart)
                else timePart

        and numberFormatConstructor (thisArg: JsHeap.Value) (locales: JsHeap.Value) (options: JsHeap.Value) =
            let target = constructorTarget thisArg (JsHeap.nameLiteral "NumberFormat")
            storeLocale target locales |> ignore
            let style = optionString options (JsHeap.nameLiteral "style") (JsHeap.stringLiteral "decimal")
            JsHeap.set target (JsHeap.nameLiteral "__style") style |> ignore
            let isPercent = sameString style (JsHeap.stringLiteral "percent")
            let minDigits =
                if usable options then
                    clampIntegerDigits (JsHeap.get options (JsHeap.nameLiteral "minimumIntegerDigits"))
                else
                    1L
            JsHeap.set target (JsHeap.nameLiteral "__minimumIntegerDigits") (JsHeap.int minDigits) |> ignore
            let fractionOption (name: JsHeap.Name) (fallback: int64) =
                if usable options then
                    let value = JsHeap.get options name
                    if usable value then
                        let raw = Float.toInt (JsHeap.float64Bits value)
                        if raw < 0L then 0L elif raw > 20L then 20L else raw
                    else fallback
                else fallback
            let minFraction = fractionOption (JsHeap.nameLiteral "minimumFractionDigits") 0L
            let defaultMaxFraction = if isPercent then 0L else 3L
            let maxFraction =
                let m = fractionOption (JsHeap.nameLiteral "maximumFractionDigits") defaultMaxFraction
                if m < minFraction then minFraction else m
            JsHeap.set target (JsHeap.nameLiteral "__minimumFractionDigits") (JsHeap.int minFraction) |> ignore
            JsHeap.set target (JsHeap.nameLiteral "__maximumFractionDigits") (JsHeap.int maxFraction) |> ignore
            let grouping =
                if usable options then
                    let value = JsHeap.get options (JsHeap.nameLiteral "useGrouping")
                    not (JsHeap.kind value = JsHeap.ValueKind.false_)
                else true
            JsHeap.set target (JsHeap.nameLiteral "__useGrouping") (JsHeap.bool grouping) |> ignore
            let notation = optionString options (JsHeap.nameLiteral "notation") (JsHeap.stringLiteral "standard")
            JsHeap.set target (JsHeap.nameLiteral "__notation") notation |> ignore
            let compactDisplay = optionString options (JsHeap.nameLiteral "compactDisplay") (JsHeap.stringLiteral "short")
            JsHeap.set target (JsHeap.nameLiteral "__compactDisplay") compactDisplay |> ignore
            let hasMaxFraction =
                usable options && usable (JsHeap.get options (JsHeap.nameLiteral "maximumFractionDigits"))
            JsHeap.set target (JsHeap.nameLiteral "__hasMaxFraction") (JsHeap.bool hasMaxFraction) |> ignore
            target

        and storedInt (thisArg: JsHeap.Value) (name: JsHeap.Name) (fallback: int64) =
            let value = JsHeap.get thisArg name
            if usable value then Float.toInt (JsHeap.float64Bits value) else fallback

        and isTrue (value: JsHeap.Value) = JsHeap.kind value = JsHeap.ValueKind.true_

        // "1234567" -> "1,234,567"
        and groupDigits (digits: JsHeap.Value) =
            let length = JsHeap.stringLength digits
            let mutable out = JsHeap.stringLiteral ""
            let mutable i = 0L
            while i < length do
                if i > 0L && (length - i) % 3L = 0L then
                    out <- JsHeap.concat out (JsHeap.stringLiteral ",")
                out <- JsHeap.concat out (JsHeap.stringSlice digits i 1L)
                i <- i + 1L
            out

        // A number's shortest text has an exponent, NaN or Infinity in it: formatted as it is.
        and isPlainDecimal (text: JsHeap.Value) =
            let length = JsHeap.stringLength text
            let mutable plain = true
            let mutable i = 0L
            while i < length do
                let c = JsHeap.stringSlice text i 1L
                if sameString c (JsHeap.stringLiteral "e") || sameString c (JsHeap.stringLiteral "N")
                   || sameString c (JsHeap.stringLiteral "I") then
                    plain <- false
                i <- i + 1L
            plain

        and minimumIntegerDigits (thisArg: JsHeap.Value) =
            let value = JsHeap.get thisArg (JsHeap.nameLiteral "__minimumIntegerDigits")
            if usable value then
                let raw = Float.toInt (JsHeap.float64Bits value)
                if raw < 1L then 1L elif raw > 21L then 21L else raw
            else
                1L

        and padInteger (text: JsHeap.Value) (minDigits: int64) =
            let mutable out = text
            while JsHeap.stringLength out < minDigits do
                out <- JsHeap.concat (JsHeap.stringLiteral "0") out
            out

        // Rounded half up to maximumFractionDigits (at most 3), trailing zeros kept down to
        // minimumFractionDigits, the integer part grouped in threes (useGrouping).
        and numberFormatFormat (thisArg: JsHeap.Value) (value: JsHeap.Value) =
            let bits = JsHeap.float64Bits value
            let plain = JsHeap.toString (JsHeap.numberFromFloat64Bits bits)
            let zero = Float.fromInt 0L
            let negative = Float.cmp bits zero < 0L
            let absBits = if negative then Float.sub zero bits else bits
            let million = Float.fromInt 1000000L
            let limit = Float.mul million (Float.fromInt 1000000000L)
            if not (isPlainDecimal plain) || Float.cmp absBits limit > 0L then plain
            else
                let storedMaxFraction = storedInt thisArg (JsHeap.nameLiteral "__maximumFractionDigits") 3L
                let minFraction = storedInt thisArg (JsHeap.nameLiteral "__minimumFractionDigits") 0L
                let style =
                    let s = JsHeap.get thisArg (JsHeap.nameLiteral "__style")
                    if usable s then s else JsHeap.stringLiteral "decimal"
                let isPercent = sameString style (JsHeap.stringLiteral "percent")
                let workAbsBits = if isPercent then Float.mul absBits (Float.fromInt 100L) else absBits
                let half = Float.div (Float.fromInt 1L) (Float.fromInt 2L)
                let notation = JsHeap.get thisArg (JsHeap.nameLiteral "__notation")
                let isCompact = sameString notation (JsHeap.stringLiteral "compact")
                let formatFraction (fraction: int64) (effMaxFraction: int64) =
                    let mutable fractionText =
                        if effMaxFraction = 0L then JsHeap.stringLiteral ""
                        else padInteger (JsHeap.toString (JsHeap.int fraction)) effMaxFraction
                    while JsHeap.stringLength fractionText < minFraction do
                        fractionText <- JsHeap.concat fractionText (JsHeap.stringLiteral "0")
                    let mutable keep = JsHeap.stringLength fractionText
                    while keep > minFraction && sameString (JsHeap.stringSlice fractionText (keep - 1L) 1L) (JsHeap.stringLiteral "0") do
                        keep <- keep - 1L
                    fractionText <- JsHeap.stringSlice fractionText 0L keep
                    if keep = 0L then JsHeap.stringLiteral ""
                    else JsHeap.concat (JsHeap.stringLiteral ".") fractionText
                if isCompact then
                    let t12 = Float.mul million million
                    let t9 = Float.mul (Float.fromInt 1000L) million
                    let t6 = million
                    let t3 = Float.fromInt 1000L
                    let mutable tier =
                        if Float.cmp workAbsBits t12 >= 0L then 4L
                        elif Float.cmp workAbsBits t9 >= 0L then 3L
                        elif Float.cmp workAbsBits t6 >= 0L then 2L
                        elif Float.cmp workAbsBits t3 >= 0L then 1L
                        else 0L
                    let scaledVal =
                        if tier = 4L then Float.div workAbsBits t12
                        elif tier = 3L then Float.div workAbsBits t9
                        elif tier = 2L then Float.div workAbsBits t6
                        elif tier = 1L then Float.div workAbsBits t3
                        else workAbsBits
                    let hasMaxFraction = isTrue (JsHeap.get thisArg (JsHeap.nameLiteral "__hasMaxFraction"))
                    let effMaxFraction0 =
                        if hasMaxFraction then storedMaxFraction
                        elif tier = 0L then 3L
                        elif Float.cmp scaledVal (Float.fromInt 10L) >= 0L then 0L
                        else 1L
                    let effMaxFraction = if effMaxFraction0 < minFraction then minFraction else effMaxFraction0
                    let effFrac = if effMaxFraction > 9L then 9L else effMaxFraction
                    let mutable scale = 1L
                    let mutable si = 0L
                    while si < effFrac do
                        scale <- scale * 10L
                        si <- si + 1L
                    let mutable integerPart = Float.toInt scaledVal
                    let fracBits = Float.sub scaledVal (Float.fromInt integerPart)
                    let mutable fraction = Float.toInt (Float.add (Float.mul fracBits (Float.fromInt scale)) half)
                    if fraction >= scale then
                        fraction <- 0L
                        integerPart <- integerPart + 1L
                    if integerPart >= 1000L && tier < 4L then
                        tier <- tier + 1L
                        integerPart <- 1L
                        fraction <- 0L
                    let digits = padInteger (JsHeap.toString (JsHeap.int integerPart)) (minimumIntegerDigits thisArg)
                    let grouped =
                        if tier = 0L && isTrue (JsHeap.get thisArg (JsHeap.nameLiteral "__useGrouping")) then groupDigits digits else digits
                    let fracPart = formatFraction fraction effFrac
                    let compactDisplay = JsHeap.get thisArg (JsHeap.nameLiteral "__compactDisplay")
                    let isLong = sameString compactDisplay (JsHeap.stringLiteral "long")
                    let suffix =
                        if tier = 4L then (if isLong then JsHeap.stringLiteral " trillion" else JsHeap.stringLiteral "T")
                        elif tier = 3L then (if isLong then JsHeap.stringLiteral " billion" else JsHeap.stringLiteral "B")
                        elif tier = 2L then (if isLong then JsHeap.stringLiteral " million" else JsHeap.stringLiteral "M")
                        elif tier = 1L then (if isLong then JsHeap.stringLiteral " thousand" else JsHeap.stringLiteral "K")
                        else JsHeap.stringLiteral ""
                    let body0 = JsHeap.concat (JsHeap.concat grouped fracPart) suffix
                    let body = if isPercent then JsHeap.concat body0 (JsHeap.stringLiteral "%") else body0
                    if negative then JsHeap.concat (JsHeap.stringLiteral "-") body else body
                else
                    let maxFraction = storedMaxFraction
                    let effFrac = if maxFraction > 9L then 9L else maxFraction
                    let mutable scale = 1L
                    let mutable si = 0L
                    while si < effFrac do
                        scale <- scale * 10L
                        si <- si + 1L
                    let mutable hi = Float.toInt (Float.div workAbsBits million)
                    let loBits0 = Float.sub workAbsBits (Float.mul (Float.fromInt hi) million)
                    let loBits = if Float.cmp loBits0 zero < 0L then zero else loBits0
                    let mutable loInt = Float.toInt loBits
                    let fracBits = Float.sub loBits (Float.fromInt loInt)
                    let mutable fraction = Float.toInt (Float.add (Float.mul fracBits (Float.fromInt scale)) half)
                    if fraction >= scale then
                        fraction <- 0L
                        loInt <- loInt + 1L
                    if loInt >= 1000000L then
                        hi <- hi + 1L
                        loInt <- loInt - 1000000L
                    let rawDigits =
                        if hi = 0L then JsHeap.toString (JsHeap.int loInt)
                        else JsHeap.concat (JsHeap.toString (JsHeap.int hi)) (padInteger (JsHeap.toString (JsHeap.int loInt)) 6L)
                    let digits = padInteger rawDigits (minimumIntegerDigits thisArg)
                    let grouped =
                        if isTrue (JsHeap.get thisArg (JsHeap.nameLiteral "__useGrouping")) then groupDigits digits else digits
                    let body0 = JsHeap.concat grouped (formatFraction fraction effFrac)
                    let body = if isPercent then JsHeap.concat body0 (JsHeap.stringLiteral "%") else body0
                    if negative then JsHeap.concat (JsHeap.stringLiteral "-") body else body

        and throwIntlError (ctorName: JsHeap.Name) (msg: JsHeap.Value) =
            let ctor = JsHeap.get (JsHeap.globalThis()) ctorName
            let err =
                if isFunction ctor then JsHeap.call1 ctor (JsHeap.undefined()) msg
                else msg
            JsHeap.throwValue err

        and displayNamesConstructor (thisArg: JsHeap.Value) (locales: JsHeap.Value) (options: JsHeap.Value) =
            if not (isObjectLike options) then
                throwIntlError (JsHeap.nameLiteral "TypeError") (JsHeap.stringLiteral "Intl.DisplayNames requires an options object with a 'type' property") |> ignore
            let target = constructorTarget thisArg (JsHeap.nameLiteral "DisplayNames")
            storeLocale target locales |> ignore
            let dnTypeRaw = JsHeap.get options (JsHeap.nameLiteral "type")
            if not (usable dnTypeRaw) then
                throwIntlError (JsHeap.nameLiteral "TypeError") (JsHeap.stringLiteral "Intl.DisplayNames options.type is required") |> ignore
            let dnType = JsHeap.toString dnTypeRaw
            if not (sameString dnType (JsHeap.stringLiteral "language")
                    || sameString dnType (JsHeap.stringLiteral "region")
                    || sameString dnType (JsHeap.stringLiteral "script")
                    || sameString dnType (JsHeap.stringLiteral "currency")
                    || sameString dnType (JsHeap.stringLiteral "calendar")
                    || sameString dnType (JsHeap.stringLiteral "dateTimeField")) then
                throwIntlError (JsHeap.nameLiteral "RangeError") (JsHeap.concat (JsHeap.stringLiteral "Invalid DisplayNames type: ") dnType) |> ignore
            JsHeap.set target (JsHeap.nameLiteral "__type") dnType |> ignore
            JsHeap.set target (JsHeap.nameLiteral "__style")
                (optionString options (JsHeap.nameLiteral "style") (JsHeap.stringLiteral "long")) |> ignore
            JsHeap.set target (JsHeap.nameLiteral "__fallback")
                (optionString options (JsHeap.nameLiteral "fallback") (JsHeap.stringLiteral "code")) |> ignore
            target

        and findMappedDisplayName (table: JsHeap.Value) (code: JsHeap.Value) =
            let needle = JsHeap.concat (JsHeap.concat (JsHeap.stringLiteral "|") code) (JsHeap.stringLiteral "=")
            let idxFn = JsHeap.get table (JsHeap.nameLiteral "indexOf")
            let idx = Float.toInt (JsHeap.float64Bits (JsHeap.call1 idxFn table needle))
            if idx < 0L then JsHeap.undefined()
            else
                let valStart = idx + JsHeap.stringLength needle
                let nextBar = Float.toInt (JsHeap.float64Bits (JsHeap.call2 idxFn table (JsHeap.stringLiteral "|") (JsHeap.int valStart)))
                let valEnd = if nextBar < 0L then JsHeap.stringLength table else nextBar
                JsHeap.stringSlice table valStart (valEnd - valStart)

        and primarySubtagLower (codeStr: JsHeap.Value) =
            let idxFn = JsHeap.get codeStr (JsHeap.nameLiteral "indexOf")
            let dashIdx = Float.toInt (JsHeap.float64Bits (JsHeap.call1 idxFn codeStr (JsHeap.stringLiteral "-")))
            let underIdx = Float.toInt (JsHeap.float64Bits (JsHeap.call1 idxFn codeStr (JsHeap.stringLiteral "_")))
            let cut =
                if dashIdx >= 0L && underIdx >= 0L then (if dashIdx < underIdx then dashIdx else underIdx)
                elif dashIdx >= 0L then dashIdx
                else underIdx
            let tagPart = if cut >= 0L then JsHeap.stringSlice codeStr 0L cut else codeStr
            JsHeap.call0 (JsHeap.get tagPart (JsHeap.nameLiteral "toLowerCase")) tagPart

        and displayNamesOf (thisArg: JsHeap.Value) (codeArg: JsHeap.Value) =
            let codeStr = JsHeap.toString codeArg
            let dnType = JsHeap.get thisArg (JsHeap.nameLiteral "__type")
            let fallback = JsHeap.get thisArg (JsHeap.nameLiteral "__fallback")
            let resolved =
                if sameString dnType (JsHeap.stringLiteral "language") then
                    let langTable = JsHeap.stringLiteral "|en=English|es=Spanish|fr=French|de=German|it=Italian|pt=Portuguese|nl=Dutch|sv=Swedish|no=Norwegian|nb=Norwegian|nn=Norwegian Nynorsk|da=Danish|fi=Finnish|pl=Polish|ru=Russian|ja=Japanese|ko=Korean|zh=Chinese|ar=Arabic|tr=Turkish|cs=Czech|el=Greek|he=Hebrew|hi=Hindi|th=Thai|vi=Vietnamese|id=Indonesian|uk=Ukrainian|ro=Romanian|hu=Hungarian|bg=Bulgarian|hr=Croatian|sk=Slovak|sl=Slovenian|et=Estonian|lv=Latvian|lt=Lithuanian|is=Icelandic|ms=Malay|ta=Tamil|te=Telugu|bn=Bengali|ur=Urdu|fa=Persian|sw=Swahili|"
                    findMappedDisplayName langTable (primarySubtagLower codeStr)
                elif sameString dnType (JsHeap.stringLiteral "region") then
                    let regTable = JsHeap.stringLiteral "|US=United States|GB=United Kingdom|UK=United Kingdom|CA=Canada|AU=Australia|DE=Germany|FR=France|ES=Spain|IT=Italy|PT=Portugal|NL=Netherlands|BE=Belgium|CH=Switzerland|AT=Austria|SE=Sweden|NO=Norway|DK=Denmark|FI=Finland|PL=Poland|CZ=Czechia|IE=Ireland|NZ=New Zealand|JP=Japan|CN=China|TW=Taiwan|HK=Hong Kong|KR=South Korea|IN=India|SG=Singapore|BR=Brazil|MX=Mexico|AR=Argentina|CL=Chile|CO=Colombia|ZA=South Africa|AE=United Arab Emirates|SA=Saudi Arabia|IL=Israel|TR=Türkiye|UA=Ukraine|"
                    let upper = JsHeap.call0 (JsHeap.get codeStr (JsHeap.nameLiteral "toUpperCase")) codeStr
                    findMappedDisplayName regTable upper
                elif sameString dnType (JsHeap.stringLiteral "currency") then
                    let curTable = JsHeap.stringLiteral "|USD=US Dollar|EUR=Euro|GBP=British Pound|JPY=Japanese Yen|CAD=Canadian Dollar|AUD=Australian Dollar|CHF=Swiss Franc|SEK=Swedish Krona|NOK=Norwegian Krone|DKK=Danish Krone|NZD=New Zealand Dollar|CNY=Chinese Yuan|HKD=Hong Kong Dollar|SGD=Singapore Dollar|KRW=South Korean Won|INR=Indian Rupee|BRL=Brazilian Real|MXN=Mexican Peso|PLN=Polish Zloty|"
                    let upper = JsHeap.call0 (JsHeap.get codeStr (JsHeap.nameLiteral "toUpperCase")) codeStr
                    findMappedDisplayName curTable upper
                else
                    JsHeap.undefined()
            if usable resolved then resolved
            elif sameString fallback (JsHeap.stringLiteral "none") then JsHeap.undefined()
            else codeStr

        and displayNamesResolvedOptions (thisArg: JsHeap.Value) =
            JsObjectDef.defineDefault<DisplayNamesOptionsBrand> [
                JsObjectDef.data (JsHeap.nameLiteral "locale") (storedLocale thisArg)
                JsObjectDef.data (JsHeap.nameLiteral "type") (JsHeap.get thisArg (JsHeap.nameLiteral "__type"))
                JsObjectDef.data (JsHeap.nameLiteral "style") (JsHeap.get thisArg (JsHeap.nameLiteral "__style"))
                JsObjectDef.data (JsHeap.nameLiteral "fallback") (JsHeap.get thisArg (JsHeap.nameLiteral "__fallback"))
            ]
            |> JsObjectDef.value

        and optionString (options: JsHeap.Value) (name: JsHeap.Name) (fallback: JsHeap.Value) =
            if usable options then
                let value = JsHeap.get options name
                if usable value then JsHeap.toString value else fallback
            else fallback

        and pluralRulesConstructor (thisArg: JsHeap.Value) (locales: JsHeap.Value) (options: JsHeap.Value) =
            let target = constructorTarget thisArg (JsHeap.nameLiteral "PluralRules")
            storeLocale target locales |> ignore
            JsHeap.set target (JsHeap.nameLiteral "__type")
                (optionString options (JsHeap.nameLiteral "type") (JsHeap.stringLiteral "cardinal")) |> ignore
            let minFraction =
                if usable options then
                    let value = JsHeap.get options (JsHeap.nameLiteral "minimumFractionDigits")
                    if usable value then
                        let raw = Float.toInt (JsHeap.float64Bits value)
                        if raw < 0L then 0L elif raw > 20L then 20L else raw
                    else 0L
                else 0L
            JsHeap.set target (JsHeap.nameLiteral "__minimumFractionDigits") (JsHeap.int minFraction) |> ignore
            JsHeap.set target (JsHeap.nameLiteral "__trailingZeroDisplay")
                (optionString options (JsHeap.nameLiteral "trailingZeroDisplay") (JsHeap.stringLiteral "auto")) |> ignore
            target

        and stringHasFraction (text: JsHeap.Value) =
            let length = JsHeap.stringLength text
            let mutable i = 0L
            let mutable found = false
            while i < length - 1L && not found do
                if sameString (JsHeap.stringSlice text i 1L) (JsHeap.stringLiteral ".") then
                    found <- true
                i <- i + 1L
            found

        // English: cardinal "one" for 1 (no fraction), else "other"; ordinal one / two / few
        // for 1, 2, 3 (not 11, 12, 13) in the last digit, else "other".
        and pluralCategory (ordinal: bool) (value: JsHeap.Value) =
            let bits = JsHeap.float64Bits value
            let n = Float.toInt bits
            let isInteger = Float.cmp (Float.fromInt n) bits = 0L
            let a = if n < 0L then -n else n
            if not isInteger then JsHeap.stringLiteral "other"
            elif not ordinal then
                if a = 1L then JsHeap.stringLiteral "one" else JsHeap.stringLiteral "other"
            else
                let last = a % 10L
                let lastTwo = a % 100L
                if last = 1L && lastTwo <> 11L then JsHeap.stringLiteral "one"
                elif last = 2L && lastTwo <> 12L then JsHeap.stringLiteral "two"
                elif last = 3L && lastTwo <> 13L then JsHeap.stringLiteral "few"
                else JsHeap.stringLiteral "other"

        and pluralRulesIsOrdinal (thisArg: JsHeap.Value) =
            sameString (JsHeap.get thisArg (JsHeap.nameLiteral "__type")) (JsHeap.stringLiteral "ordinal")

        and pluralRulesSelect (thisArg: JsHeap.Value) (value: JsHeap.Value) =
            let ordinal = pluralRulesIsOrdinal thisArg
            if ordinal then
                pluralCategory true value
            else
                let stripZero = sameString (JsHeap.get thisArg (JsHeap.nameLiteral "__trailingZeroDisplay")) (JsHeap.stringLiteral "stripToMinimum")
                let minFrac = storedInt thisArg (JsHeap.nameLiteral "__minimumFractionDigits") 0L
                if (minFrac > 0L && not stripZero)
                   || (JsHeap.kind value = JsHeap.ValueKind.string && not stripZero && stringHasFraction value) then
                    JsHeap.stringLiteral "other"
                else
                    pluralCategory false value

        and pluralRulesResolvedOptions (thisArg: JsHeap.Value) =
            let categories = JsHeap.newArray 0L
            if pluralRulesIsOrdinal thisArg then
                JsHeap.arrayPush categories (JsHeap.stringLiteral "one") |> ignore
                JsHeap.arrayPush categories (JsHeap.stringLiteral "two") |> ignore
                JsHeap.arrayPush categories (JsHeap.stringLiteral "few") |> ignore
            else
                JsHeap.arrayPush categories (JsHeap.stringLiteral "one") |> ignore
            JsHeap.arrayPush categories (JsHeap.stringLiteral "other") |> ignore
            JsObjectDef.defineDefault<PluralRulesOptionsBrand> [
                JsObjectDef.data (JsHeap.nameLiteral "locale") (storedLocale thisArg)
                JsObjectDef.data (JsHeap.nameLiteral "type") (JsHeap.get thisArg (JsHeap.nameLiteral "__type"))
                JsObjectDef.data (JsHeap.nameLiteral "minimumIntegerDigits") (JsHeap.int 1L)
                JsObjectDef.data (JsHeap.nameLiteral "minimumFractionDigits") (JsHeap.int (storedInt thisArg (JsHeap.nameLiteral "__minimumFractionDigits") 0L))
                JsObjectDef.data (JsHeap.nameLiteral "maximumFractionDigits") (JsHeap.int 3L)
                JsObjectDef.data (JsHeap.nameLiteral "trailingZeroDisplay") (JsHeap.get thisArg (JsHeap.nameLiteral "__trailingZeroDisplay"))
                JsObjectDef.data (JsHeap.nameLiteral "pluralCategories") categories
            ]
            |> JsObjectDef.value

        and listFormatConstructor (thisArg: JsHeap.Value) (locales: JsHeap.Value) (options: JsHeap.Value) =
            let target = constructorTarget thisArg (JsHeap.nameLiteral "ListFormat")
            storeLocale target locales |> ignore
            JsHeap.set target (JsHeap.nameLiteral "__type")
                (optionString options (JsHeap.nameLiteral "type") (JsHeap.stringLiteral "conjunction")) |> ignore
            target

        // "a", "a and b", "a, b, and c" ("or" for a disjunction; a unit list has no word).
        and listFormatFormat (thisArg: JsHeap.Value) (list: JsHeap.Value) =
            let kind = JsHeap.get thisArg (JsHeap.nameLiteral "__type")
            let isUnit = sameString kind (JsHeap.stringLiteral "unit")
            let word =
                if sameString kind (JsHeap.stringLiteral "disjunction") then JsHeap.stringLiteral "or"
                else JsHeap.stringLiteral "and"
            let length = if JsHeap.kind list = JsHeap.ValueKind.array then JsHeap.arrayLength list else 0L
            let mutable out = JsHeap.stringLiteral ""
            let mutable i = 0L
            while i < length do
                let item = JsHeap.toString (JsHeap.arrayGetIndex list i)
                if i = 0L then out <- item
                elif isUnit then out <- JsHeap.concat (JsHeap.concat out (JsHeap.stringLiteral ", ")) item
                elif i = length - 1L then
                    let separator = if length = 2L then JsHeap.stringLiteral " " else JsHeap.stringLiteral ", "
                    out <- JsHeap.concat (JsHeap.concat (JsHeap.concat (JsHeap.concat out separator) word) (JsHeap.stringLiteral " ")) item
                else out <- JsHeap.concat (JsHeap.concat out (JsHeap.stringLiteral ", ")) item
                i <- i + 1L
            out

        and relativeTimeFormatConstructor (thisArg: JsHeap.Value) (locales: JsHeap.Value) (options: JsHeap.Value) =
            let target = constructorTarget thisArg (JsHeap.nameLiteral "RelativeTimeFormat")
            storeLocale target locales |> ignore
            JsHeap.set target (JsHeap.nameLiteral "__numeric")
                (optionString options (JsHeap.nameLiteral "numeric") (JsHeap.stringLiteral "always")) |> ignore
            JsHeap.set target (JsHeap.nameLiteral "__style")
                (optionString options (JsHeap.nameLiteral "style") (JsHeap.stringLiteral "long")) |> ignore
            target

        // English short / narrow unit labels (CLDR): "13 hr. ago", "13h ago". Undefined for a
        // unit without one (the long form is used).
        and relativeUnitShort (unit: JsHeap.Value) (plural: bool) =
            if sameString unit (JsHeap.stringLiteral "year") then JsHeap.stringLiteral "yr."
            elif sameString unit (JsHeap.stringLiteral "quarter") then (if plural then JsHeap.stringLiteral "qtrs." else JsHeap.stringLiteral "qtr.")
            elif sameString unit (JsHeap.stringLiteral "month") then JsHeap.stringLiteral "mo."
            elif sameString unit (JsHeap.stringLiteral "week") then JsHeap.stringLiteral "wk."
            elif sameString unit (JsHeap.stringLiteral "hour") then JsHeap.stringLiteral "hr."
            elif sameString unit (JsHeap.stringLiteral "minute") then JsHeap.stringLiteral "min."
            elif sameString unit (JsHeap.stringLiteral "second") then JsHeap.stringLiteral "sec."
            else JsHeap.undefined()

        and relativeUnitNarrow (unit: JsHeap.Value) =
            if sameString unit (JsHeap.stringLiteral "year") then JsHeap.stringLiteral "y"
            elif sameString unit (JsHeap.stringLiteral "quarter") then JsHeap.stringLiteral "q"
            elif sameString unit (JsHeap.stringLiteral "month") then JsHeap.stringLiteral "mo"
            elif sameString unit (JsHeap.stringLiteral "week") then JsHeap.stringLiteral "w"
            elif sameString unit (JsHeap.stringLiteral "day") then JsHeap.stringLiteral "d"
            elif sameString unit (JsHeap.stringLiteral "hour") then JsHeap.stringLiteral "h"
            elif sameString unit (JsHeap.stringLiteral "minute") then JsHeap.stringLiteral "m"
            elif sameString unit (JsHeap.stringLiteral "second") then JsHeap.stringLiteral "s"
            else JsHeap.undefined()

        // The unit without a plural "s" ("days" -> "day").
        and singularUnit (unit: JsHeap.Value) =
            let text = JsHeap.toString unit
            let length = JsHeap.stringLength text
            if length > 1L && sameString (JsHeap.stringSlice text (length - 1L) 1L) (JsHeap.stringLiteral "s") then
                JsHeap.stringSlice text 0L (length - 1L)
            else text

        // numeric "auto": yesterday / today / tomorrow, last / this / next <unit>, now.
        and relativeTimeAuto (unit: JsHeap.Value) (n: int64) =
            if sameString unit ((JsHeap.stringLiteral "day")) then
                if n = -1L then (JsHeap.stringLiteral "yesterday") elif n = 0L then (JsHeap.stringLiteral "today") elif n = 1L then (JsHeap.stringLiteral "tomorrow") else JsHeap.undefined()
            elif sameString unit ((JsHeap.stringLiteral "second")) then
                if n = 0L then (JsHeap.stringLiteral "now") else JsHeap.undefined()
            elif sameString unit ((JsHeap.stringLiteral "hour")) || sameString unit ((JsHeap.stringLiteral "minute")) then
                if n = 0L then JsHeap.concat ((JsHeap.stringLiteral "this ")) unit else JsHeap.undefined()
            else
                if n = -1L then JsHeap.concat ((JsHeap.stringLiteral "last ")) unit
                elif n = 0L then JsHeap.concat ((JsHeap.stringLiteral "this ")) unit
                elif n = 1L then JsHeap.concat ((JsHeap.stringLiteral "next ")) unit
                else JsHeap.undefined()

        and relativeTimeFormatFormat (thisArg: JsHeap.Value) (value: JsHeap.Value) (unitValue: JsHeap.Value) =
            let unit = singularUnit unitValue
            let bits = JsHeap.float64Bits value
            let n = Float.toInt bits
            let isInteger = Float.cmp (Float.fromInt n) bits = 0L
            let auto =
                if isInteger && sameString (JsHeap.get thisArg (JsHeap.nameLiteral "__numeric")) (JsHeap.stringLiteral "auto") then
                    relativeTimeAuto unit n
                else JsHeap.undefined()
            if usable auto then auto
            else
                let zero = Float.fromInt 0L
                let past = Float.cmp bits zero < 0L
                let magnitude = if past then Float.sub zero bits else bits
                let amount = JsHeap.numberFromFloat64Bits magnitude
                let count = JsHeap.toString amount
                let plural = not (sameString (pluralCategory false amount) (JsHeap.stringLiteral "one"))
                let style = JsHeap.get thisArg (JsHeap.nameLiteral "__style")
                let narrow = if sameString style (JsHeap.stringLiteral "narrow") then relativeUnitNarrow unit else JsHeap.undefined()
                let short =
                    if sameString style (JsHeap.stringLiteral "short") || sameString style (JsHeap.stringLiteral "narrow") then relativeUnitShort unit plural
                    else JsHeap.undefined()
                let unitText = if plural then JsHeap.concat unit (JsHeap.stringLiteral "s") else unit
                let phrase =
                    if usable narrow then JsHeap.concat count narrow
                    elif usable short then JsHeap.concat (JsHeap.concat count (JsHeap.stringLiteral " ")) short
                    else JsHeap.concat (JsHeap.concat count (JsHeap.stringLiteral " ")) unitText
                if past then JsHeap.concat phrase (JsHeap.stringLiteral " ago")
                else JsHeap.concat (JsHeap.stringLiteral "in ") phrase

        and numberFormatResolvedOptions (thisArg: JsHeap.Value) =
            let notation =
                let n = JsHeap.get thisArg (JsHeap.nameLiteral "__notation")
                if usable n then n else JsHeap.stringLiteral "standard"
            let style =
                let s = JsHeap.get thisArg (JsHeap.nameLiteral "__style")
                if usable s then s else JsHeap.stringLiteral "decimal"
            JsObjectDef.defineDefault<NumberFormatOptionsBrand> [
                JsObjectDef.data (JsHeap.nameLiteral "locale") (storedLocale thisArg)
                JsObjectDef.data (JsHeap.nameLiteral "numberingSystem") (JsHeap.stringLiteral "latn")
                JsObjectDef.data (JsHeap.nameLiteral "style") style
                JsObjectDef.data (JsHeap.nameLiteral "notation") notation
                JsObjectDef.data (JsHeap.nameLiteral "minimumIntegerDigits") (JsHeap.int (minimumIntegerDigits thisArg))
                JsObjectDef.data (JsHeap.nameLiteral "minimumFractionDigits") (JsHeap.int (storedInt thisArg (JsHeap.nameLiteral "__minimumFractionDigits") 0L))
                JsObjectDef.data (JsHeap.nameLiteral "maximumFractionDigits") (JsHeap.int (storedInt thisArg (JsHeap.nameLiteral "__maximumFractionDigits") 3L))
            ]
            |> JsObjectDef.value

        and supportedLocalesOf (_thisArg: JsHeap.Value) (locales: JsHeap.Value) (_options: JsHeap.Value) =
            let result = JsHeap.newArray 0L
            let kind = JsHeap.kind locales
            if kind = JsHeap.ValueKind.array then
                let len = JsHeap.arrayLength locales
                let mutable i = 0L
                while i < len do
                    let locale = JsHeap.arrayGetIndex locales i
                    if usable locale then
                        JsHeap.arrayPush result (JsHeap.toString locale) |> ignore
                    i <- i + 1L
            elif usable locales then
                JsHeap.arrayPush result (JsHeap.toString locales) |> ignore
            result

        and optionBool (options: JsHeap.Value) (name: JsHeap.Name) =
            if usable options then
                let value = JsHeap.get options name
                let boolCtor = JsHeap.get (JsHeap.globalThis()) (JsHeap.nameLiteral "Boolean")
                isTrue (JsHeap.call1 boolCtor (JsHeap.undefined()) value)
            else false

        and collatorConstructor (thisArg: JsHeap.Value) (locales: JsHeap.Value) (options: JsHeap.Value) =
            let target = constructorTarget thisArg (JsHeap.nameLiteral "Collator")
            storeLocale target locales |> ignore
            JsHeap.set target (JsHeap.nameLiteral "__usage")
                (optionString options (JsHeap.nameLiteral "usage") (JsHeap.stringLiteral "sort")) |> ignore
            JsHeap.set target (JsHeap.nameLiteral "__sensitivity")
                (optionString options (JsHeap.nameLiteral "sensitivity") (JsHeap.stringLiteral "variant")) |> ignore
            JsHeap.set target (JsHeap.nameLiteral "__ignorePunctuation")
                (JsHeap.bool (optionBool options (JsHeap.nameLiteral "ignorePunctuation"))) |> ignore
            JsHeap.set target (JsHeap.nameLiteral "__numeric")
                (JsHeap.bool (optionBool options (JsHeap.nameLiteral "numeric"))) |> ignore
            JsHeap.set target (JsHeap.nameLiteral "__caseFirst")
                (optionString options (JsHeap.nameLiteral "caseFirst") (JsHeap.stringLiteral "false")) |> ignore
            target

        and collatorCompare (thisArg: JsHeap.Value) (a: JsHeap.Value) (b: JsHeap.Value) =
            let sa0 = JsHeap.toString a
            let sb0 = JsHeap.toString b
            let sens =
                if isObjectLike thisArg then
                    JsHeap.get thisArg (JsHeap.nameLiteral "__sensitivity")
                else JsHeap.undefined()
            let caseFold =
                sameString sens (JsHeap.stringLiteral "base")
                || sameString sens (JsHeap.stringLiteral "accent")
            let sa =
                if caseFold then JsHeap.call0 (JsHeap.get sa0 (JsHeap.nameLiteral "toLowerCase")) sa0
                else sa0
            let sb =
                if caseFold then JsHeap.call0 (JsHeap.get sb0 (JsHeap.nameLiteral "toLowerCase")) sb0
                else sb0
            let lenA = JsHeap.stringLength sa
            let lenB = JsHeap.stringLength sb
            let minLen = if lenA < lenB then lenA else lenB
            let mutable i = 0L
            let mutable diff = 0L
            while i < minLen && diff = 0L do
                let ca = JsHeap.stringCharCodeAt sa i
                let cb = JsHeap.stringCharCodeAt sb i
                if ca < cb then diff <- -1L
                elif ca > cb then diff <- 1L
                i <- i + 1L
            if diff <> 0L then JsHeap.int diff
            elif lenA < lenB then JsHeap.int -1L
            elif lenA > lenB then JsHeap.int 1L
            else JsHeap.int 0L

        and collatorResolvedOptions (thisArg: JsHeap.Value) =
            JsObjectDef.defineDefault<CollatorOptionsBrand> [
                JsObjectDef.data (JsHeap.nameLiteral "locale") (storedLocale thisArg)
                JsObjectDef.data (JsHeap.nameLiteral "usage") (JsHeap.get thisArg (JsHeap.nameLiteral "__usage"))
                JsObjectDef.data (JsHeap.nameLiteral "sensitivity") (JsHeap.get thisArg (JsHeap.nameLiteral "__sensitivity"))
                JsObjectDef.data (JsHeap.nameLiteral "ignorePunctuation") (JsHeap.get thisArg (JsHeap.nameLiteral "__ignorePunctuation"))
                JsObjectDef.data (JsHeap.nameLiteral "collation") (JsHeap.stringLiteral "default")
                JsObjectDef.data (JsHeap.nameLiteral "numeric") (JsHeap.get thisArg (JsHeap.nameLiteral "__numeric"))
                JsObjectDef.data (JsHeap.nameLiteral "caseFirst") (JsHeap.get thisArg (JsHeap.nameLiteral "__caseFirst"))
            ]
            |> JsObjectDef.value

        and durationFormatConstructor (thisArg: JsHeap.Value) (locales: JsHeap.Value) (options: JsHeap.Value) =
            let target = constructorTarget thisArg (JsHeap.nameLiteral "DurationFormat")
            storeLocale target locales |> ignore
            let style = optionString options (JsHeap.nameLiteral "style") (JsHeap.stringLiteral "short")
            let unitFallback = if sameString style (JsHeap.stringLiteral "digital") then JsHeap.stringLiteral "short" else style
            let timeFallback = if sameString style (JsHeap.stringLiteral "digital") then JsHeap.stringLiteral "2-digit" else style
            let hourFallback = if sameString style (JsHeap.stringLiteral "digital") then JsHeap.stringLiteral "numeric" else style
            let subFallback = if sameString style (JsHeap.stringLiteral "digital") then JsHeap.stringLiteral "numeric" else style
            JsHeap.set target (JsHeap.nameLiteral "__style") style |> ignore
            JsHeap.set target (JsHeap.nameLiteral "__years") (optionString options (JsHeap.nameLiteral "years") unitFallback) |> ignore
            JsHeap.set target (JsHeap.nameLiteral "__months") (optionString options (JsHeap.nameLiteral "months") unitFallback) |> ignore
            JsHeap.set target (JsHeap.nameLiteral "__weeks") (optionString options (JsHeap.nameLiteral "weeks") unitFallback) |> ignore
            JsHeap.set target (JsHeap.nameLiteral "__days") (optionString options (JsHeap.nameLiteral "days") unitFallback) |> ignore
            JsHeap.set target (JsHeap.nameLiteral "__hours") (optionString options (JsHeap.nameLiteral "hours") hourFallback) |> ignore
            JsHeap.set target (JsHeap.nameLiteral "__minutes") (optionString options (JsHeap.nameLiteral "minutes") timeFallback) |> ignore
            JsHeap.set target (JsHeap.nameLiteral "__seconds") (optionString options (JsHeap.nameLiteral "seconds") timeFallback) |> ignore
            JsHeap.set target (JsHeap.nameLiteral "__milliseconds") (optionString options (JsHeap.nameLiteral "milliseconds") subFallback) |> ignore
            JsHeap.set target (JsHeap.nameLiteral "__microseconds") (optionString options (JsHeap.nameLiteral "microseconds") subFallback) |> ignore
            JsHeap.set target (JsHeap.nameLiteral "__nanoseconds") (optionString options (JsHeap.nameLiteral "nanoseconds") subFallback) |> ignore
            target

        and durationUnitInt (duration: JsHeap.Value) (field: JsHeap.Name) =
            let value = JsHeap.get duration field
            if usable value && JsHeap.kind value = JsHeap.ValueKind.number then Float.toInt (JsHeap.float64Bits value)
            else 0L

        and pushDurationUnit (parts: JsHeap.Value) (duration: JsHeap.Value) (field: JsHeap.Name) (style: JsHeap.Value) (longSingular: JsHeap.Value) (shortLabel: JsHeap.Value) (narrowSuffix: JsHeap.Value) =
            let value = JsHeap.get duration field
            if usable value && JsHeap.kind value = JsHeap.ValueKind.number then
                let n = Float.toInt (JsHeap.float64Bits value)
                if n <> 0L then
                    let numText = JsHeap.toString (JsHeap.int n)
                    let text =
                        if sameString style (JsHeap.stringLiteral "long") then
                            let unitName = if n = 1L || n = -1L then longSingular else JsHeap.concat longSingular (JsHeap.stringLiteral "s")
                            JsHeap.concat (JsHeap.concat numText (JsHeap.stringLiteral " ")) unitName
                        elif sameString style (JsHeap.stringLiteral "narrow") then
                            JsHeap.concat numText narrowSuffix
                        else
                            JsHeap.concat (JsHeap.concat numText (JsHeap.stringLiteral " ")) shortLabel
                    JsHeap.arrayPush parts text |> ignore

        and durationFormatFormat (thisArg: JsHeap.Value) (duration: JsHeap.Value) =
            if not (isObjectLike duration) then
                JsHeap.stringLiteral ""
            else
                let style =
                    if isObjectLike thisArg then JsHeap.get thisArg (JsHeap.nameLiteral "__style")
                    else JsHeap.stringLiteral "short"
                let parts = JsHeap.newArray 0L
                let nonDigitalStyle = if sameString style (JsHeap.stringLiteral "digital") then JsHeap.stringLiteral "short" else style
                pushDurationUnit parts duration (JsHeap.nameLiteral "years") nonDigitalStyle (JsHeap.stringLiteral "year") (JsHeap.stringLiteral "yr") (JsHeap.stringLiteral "y")
                pushDurationUnit parts duration (JsHeap.nameLiteral "months") nonDigitalStyle (JsHeap.stringLiteral "month") (JsHeap.stringLiteral "mo") (JsHeap.stringLiteral "m")
                pushDurationUnit parts duration (JsHeap.nameLiteral "weeks") nonDigitalStyle (JsHeap.stringLiteral "week") (JsHeap.stringLiteral "wk") (JsHeap.stringLiteral "w")
                pushDurationUnit parts duration (JsHeap.nameLiteral "days") nonDigitalStyle (JsHeap.stringLiteral "day") (JsHeap.stringLiteral "day") (JsHeap.stringLiteral "d")
                if sameString style (JsHeap.stringLiteral "digital") then
                    let h = durationUnitInt duration (JsHeap.nameLiteral "hours")
                    let m = durationUnitInt duration (JsHeap.nameLiteral "minutes")
                    let s = durationUnitInt duration (JsHeap.nameLiteral "seconds")
                    let hasH = usable (JsHeap.get duration (JsHeap.nameLiteral "hours"))
                    let absM = if m < 0L then -m else m
                    let absS = if s < 0L then -s else s
                    let secStr = padInteger (JsHeap.toString (JsHeap.int absS)) 2L
                    let timeStr =
                        if h <> 0L || hasH then
                            let minStr = padInteger (JsHeap.toString (JsHeap.int absM)) 2L
                            JsHeap.concat (JsHeap.concat (JsHeap.toString (JsHeap.int h)) (JsHeap.stringLiteral ":")) (JsHeap.concat (JsHeap.concat minStr (JsHeap.stringLiteral ":")) secStr)
                        else
                            let minStr = JsHeap.toString (JsHeap.int m)
                            JsHeap.concat (JsHeap.concat minStr (JsHeap.stringLiteral ":")) secStr
                    JsHeap.arrayPush parts timeStr |> ignore
                else
                    pushDurationUnit parts duration (JsHeap.nameLiteral "hours") style (JsHeap.stringLiteral "hour") (JsHeap.stringLiteral "hr") (JsHeap.stringLiteral "h")
                    pushDurationUnit parts duration (JsHeap.nameLiteral "minutes") style (JsHeap.stringLiteral "minute") (JsHeap.stringLiteral "min") (JsHeap.stringLiteral "m")
                    pushDurationUnit parts duration (JsHeap.nameLiteral "seconds") style (JsHeap.stringLiteral "second") (JsHeap.stringLiteral "sec") (JsHeap.stringLiteral "s")
                    pushDurationUnit parts duration (JsHeap.nameLiteral "milliseconds") style (JsHeap.stringLiteral "millisecond") (JsHeap.stringLiteral "ms") (JsHeap.stringLiteral "ms")
                    pushDurationUnit parts duration (JsHeap.nameLiteral "microseconds") style (JsHeap.stringLiteral "microsecond") (JsHeap.stringLiteral "μs") (JsHeap.stringLiteral "μs")
                    pushDurationUnit parts duration (JsHeap.nameLiteral "nanoseconds") style (JsHeap.stringLiteral "nanosecond") (JsHeap.stringLiteral "ns") (JsHeap.stringLiteral "ns")
                let count = JsHeap.arrayLength parts
                if count = 0L then
                    JsHeap.stringLiteral ""
                else
                    let sep = if sameString style (JsHeap.stringLiteral "narrow") then JsHeap.stringLiteral " " else JsHeap.stringLiteral ", "
                    let mutable out = JsHeap.arrayGetIndex parts 0L
                    let mutable i = 1L
                    while i < count do
                        out <- JsHeap.concat (JsHeap.concat out sep) (JsHeap.arrayGetIndex parts i)
                        i <- i + 1L
                    out

        and durationFormatResolvedOptions (thisArg: JsHeap.Value) =
            JsObjectDef.defineDefault<DurationFormatOptionsBrand> [
                JsObjectDef.data (JsHeap.nameLiteral "locale") (storedLocale thisArg)
                JsObjectDef.data (JsHeap.nameLiteral "numberingSystem") (JsHeap.stringLiteral "latn")
                JsObjectDef.data (JsHeap.nameLiteral "style") (JsHeap.get thisArg (JsHeap.nameLiteral "__style"))
                JsObjectDef.data (JsHeap.nameLiteral "years") (JsHeap.get thisArg (JsHeap.nameLiteral "__years"))
                JsObjectDef.data (JsHeap.nameLiteral "months") (JsHeap.get thisArg (JsHeap.nameLiteral "__months"))
                JsObjectDef.data (JsHeap.nameLiteral "weeks") (JsHeap.get thisArg (JsHeap.nameLiteral "__weeks"))
                JsObjectDef.data (JsHeap.nameLiteral "days") (JsHeap.get thisArg (JsHeap.nameLiteral "__days"))
                JsObjectDef.data (JsHeap.nameLiteral "hours") (JsHeap.get thisArg (JsHeap.nameLiteral "__hours"))
                JsObjectDef.data (JsHeap.nameLiteral "minutes") (JsHeap.get thisArg (JsHeap.nameLiteral "__minutes"))
                JsObjectDef.data (JsHeap.nameLiteral "seconds") (JsHeap.get thisArg (JsHeap.nameLiteral "__seconds"))
                JsObjectDef.data (JsHeap.nameLiteral "milliseconds") (JsHeap.get thisArg (JsHeap.nameLiteral "__milliseconds"))
                JsObjectDef.data (JsHeap.nameLiteral "microseconds") (JsHeap.get thisArg (JsHeap.nameLiteral "__microseconds"))
                JsObjectDef.data (JsHeap.nameLiteral "nanoseconds") (JsHeap.get thisArg (JsHeap.nameLiteral "__nanoseconds"))
            ]
            |> JsObjectDef.value

        and throwRangeError (message: JsHeap.Value) =
            let ctor = JsHeap.get (JsHeap.globalThis()) (JsHeap.nameLiteral "RangeError")
            JsHeap.throwValue (JsHeap.call1 ctor (JsHeap.undefined()) message)

        and pushPipeItems (target: JsHeap.Value) (text: JsHeap.Value) =
            let len = JsHeap.stringLength text
            let mutable start = 0L
            let mutable i = 0L
            while i <= len do
                if i = len || JsHeap.stringCharCodeAt text i = 124L then
                    if i > start then
                        JsHeap.arrayPush target (JsHeap.stringSlice text start (i - start)) |> ignore
                    start <- i + 1L
                i <- i + 1L

        and supportedTimeZones () =
            let zones = JsHeap.newArray 0L
            pushPipeItems zones (JsHeap.stringLiteral "Africa/Abidjan|Africa/Accra|Africa/Addis_Ababa|Africa/Algiers|Africa/Cairo|Africa/Casablanca|Africa/Dar_es_Salaam|Africa/Johannesburg|Africa/Lagos|Africa/Nairobi|Africa/Tunis")
            pushPipeItems zones (JsHeap.stringLiteral "America/Anchorage|America/Argentina/Buenos_Aires|America/Bogota|America/Caracas|America/Chicago|America/Costa_Rica|America/Denver|America/Detroit|America/Edmonton|America/El_Salvador")
            pushPipeItems zones (JsHeap.stringLiteral "America/Guatemala|America/Halifax|America/Havana|America/Jamaica|America/Lima|America/Los_Angeles|America/Manaus|America/Mexico_City|America/Montevideo|America/New_York")
            pushPipeItems zones (JsHeap.stringLiteral "America/Panama|America/Phoenix|America/Puerto_Rico|America/Santiago|America/Sao_Paulo|America/St_Johns|America/Toronto|America/Vancouver|America/Winnipeg")
            pushPipeItems zones (JsHeap.stringLiteral "Asia/Almaty|Asia/Amman|Asia/Baghdad|Asia/Baku|Asia/Bangkok|Asia/Beirut|Asia/Colombo|Asia/Dhaka|Asia/Dubai|Asia/Ho_Chi_Minh|Asia/Hong_Kong")
            pushPipeItems zones (JsHeap.stringLiteral "Asia/Jakarta|Asia/Jerusalem|Asia/Kabul|Asia/Karachi|Asia/Kathmandu|Asia/Kolkata|Asia/Kuala_Lumpur|Asia/Kuwait|Asia/Manila|Asia/Muscat")
            pushPipeItems zones (JsHeap.stringLiteral "Asia/Qatar|Asia/Riyadh|Asia/Seoul|Asia/Shanghai|Asia/Singapore|Asia/Taipei|Asia/Tashkent|Asia/Tehran|Asia/Tokyo")
            pushPipeItems zones (JsHeap.stringLiteral "Atlantic/Azores|Atlantic/Bermuda|Atlantic/Canary|Atlantic/Reykjavik|Australia/Adelaide|Australia/Brisbane|Australia/Darwin|Australia/Hobart|Australia/Melbourne|Australia/Perth|Australia/Sydney")
            pushPipeItems zones (JsHeap.stringLiteral "Europe/Amsterdam|Europe/Athens|Europe/Belgrade|Europe/Berlin|Europe/Brussels|Europe/Bucharest|Europe/Budapest|Europe/Copenhagen|Europe/Dublin|Europe/Helsinki|Europe/Istanbul|Europe/Kyiv|Europe/Lisbon")
            pushPipeItems zones (JsHeap.stringLiteral "Europe/London|Europe/Madrid|Europe/Moscow|Europe/Oslo|Europe/Paris|Europe/Prague|Europe/Rome|Europe/Sofia|Europe/Stockholm|Europe/Vienna|Europe/Warsaw|Europe/Zurich")
            pushPipeItems zones (JsHeap.stringLiteral "Pacific/Auckland|Pacific/Fiji|Pacific/Guam|Pacific/Honolulu|Pacific/Noumea|Pacific/Pago_Pago|Pacific/Port_Moresby|Pacific/Tahiti|UTC")
            zones

        and supportedCurrencies () =
            let codes = JsHeap.newArray 0L
            pushPipeItems codes (JsHeap.stringLiteral "AED|ARS|AUD|BDT|BRL|CAD|CHF|CLP|CNY|COP|CZK|DKK|EGP|EUR|GBP|HKD|HUF|IDR|ILS|INR|JPY|KES")
            pushPipeItems codes (JsHeap.stringLiteral "KRW|MXN|MYR|NGN|NOK|NZD|PEN|PHP|PKR|PLN|RUB|SAR|SEK|SGD|THB|TRY|TWD|UAH|USD|VND|ZAR")
            codes

        and supportedUnits () =
            let units = JsHeap.newArray 0L
            pushPipeItems units (JsHeap.stringLiteral "acre|bit|byte|celsius|centimeter|day|degree|fahrenheit|fluid-ounce|foot|gallon|gigabit|gigabyte|gram|hectare")
            pushPipeItems units (JsHeap.stringLiteral "hour|inch|kilobit|kilobyte|kilogram|kilometer|liter|megabit|megabyte|meter|microsecond|mile|mile-scandinavian|milliliter|millimeter")
            pushPipeItems units (JsHeap.stringLiteral "millisecond|minute|month|nanosecond|ounce|percent|petabyte|pound|second|stone|terabit|terabyte|week|yard|year")
            units

        and intlSupportedValuesOf (_thisArg: JsHeap.Value) (keyArg: JsHeap.Value) =
            if JsHeap.kind keyArg = JsHeap.ValueKind.undefined then
                throwRangeError (JsHeap.stringLiteral "Invalid key: undefined")
            else
                let key = JsHeap.toString keyArg
                if sameString key (JsHeap.stringLiteral "calendar") then
                    let result = JsHeap.newArray 0L
                    pushPipeItems result (JsHeap.stringLiteral "gregory|iso8601")
                    result
                elif sameString key (JsHeap.stringLiteral "collation") then
                    let result = JsHeap.newArray 0L
                    pushPipeItems result (JsHeap.stringLiteral "default|eor|search")
                    result
                elif sameString key (JsHeap.stringLiteral "currency") then
                    supportedCurrencies()
                elif sameString key (JsHeap.stringLiteral "numberingSystem") then
                    let result = JsHeap.newArray 0L
                    JsHeap.arrayPush result (JsHeap.stringLiteral "latn") |> ignore
                    result
                elif sameString key (JsHeap.stringLiteral "timeZone") then
                    supportedTimeZones()
                elif sameString key (JsHeap.stringLiteral "unit") then
                    supportedUnits()
                else
                    throwRangeError (JsHeap.concat (JsHeap.stringLiteral "Invalid key: ") key)

        and publish (name: JsHeap.Name) (value: JsHeap.Value) =
            let globalObj = JsHeap.globalThis()
            JsHeap.defineOwnData globalObj name value |> ignore
            JsHeap.setGlobal name value |> ignore
            value

        let dateTimeFormatClass =
            JsClass.defineNamedClass<DateTimeFormatBrand, _>
                (JsHeap.nameLiteral "DateTimeFormat")
                (JsHeap.nameLiteral "Intl.DateTimeFormat")
                dateTimeFormatConstructor
                (objectPrototype())
            |> JsClass.defineNamedClassMethod
                (JsHeap.nameLiteral "resolvedOptions")
                (JsHeap.nameLiteral "Intl.DateTimeFormat.prototype.resolvedOptions")
                dateTimeFormatResolvedOptions
            |> JsClass.defineNamedClassMethod
                (JsHeap.nameLiteral "format")
                (JsHeap.nameLiteral "Intl.DateTimeFormat.prototype.format")
                dateTimeFormatFormat
            |> JsClass.defineNamedStaticMethod
                (JsHeap.nameLiteral "supportedLocalesOf")
                (JsHeap.nameLiteral "Intl.DateTimeFormat.supportedLocalesOf")
                supportedLocalesOf

        let numberFormatClass =
            JsClass.defineNamedClass<NumberFormatBrand, _>
                (JsHeap.nameLiteral "NumberFormat")
                (JsHeap.nameLiteral "Intl.NumberFormat")
                numberFormatConstructor
                (objectPrototype())
            |> JsClass.defineNamedClassMethod
                (JsHeap.nameLiteral "format")
                (JsHeap.nameLiteral "Intl.NumberFormat.prototype.format")
                numberFormatFormat
            |> JsClass.defineNamedClassMethod
                (JsHeap.nameLiteral "resolvedOptions")
                (JsHeap.nameLiteral "Intl.NumberFormat.prototype.resolvedOptions")
                numberFormatResolvedOptions
            |> JsClass.defineNamedStaticMethod
                (JsHeap.nameLiteral "supportedLocalesOf")
                (JsHeap.nameLiteral "Intl.NumberFormat.supportedLocalesOf")
                supportedLocalesOf

        let displayNamesClass =
            JsClass.defineNamedClass<DisplayNamesBrand, _>
                (JsHeap.nameLiteral "DisplayNames")
                (JsHeap.nameLiteral "Intl.DisplayNames")
                displayNamesConstructor
                (objectPrototype())
            |> JsClass.defineNamedClassMethod
                (JsHeap.nameLiteral "of")
                (JsHeap.nameLiteral "Intl.DisplayNames.prototype.of")
                displayNamesOf
            |> JsClass.defineNamedClassMethod
                (JsHeap.nameLiteral "resolvedOptions")
                (JsHeap.nameLiteral "Intl.DisplayNames.prototype.resolvedOptions")
                displayNamesResolvedOptions
            |> JsClass.defineNamedStaticMethod
                (JsHeap.nameLiteral "supportedLocalesOf")
                (JsHeap.nameLiteral "Intl.DisplayNames.supportedLocalesOf")
                supportedLocalesOf

        let pluralRulesClass =
            JsClass.defineNamedClass<PluralRulesBrand, _>
                (JsHeap.nameLiteral "PluralRules")
                (JsHeap.nameLiteral "Intl.PluralRules")
                pluralRulesConstructor
                (objectPrototype())
            |> JsClass.defineNamedClassMethod
                (JsHeap.nameLiteral "select")
                (JsHeap.nameLiteral "Intl.PluralRules.prototype.select")
                pluralRulesSelect
            |> JsClass.defineNamedClassMethod
                (JsHeap.nameLiteral "resolvedOptions")
                (JsHeap.nameLiteral "Intl.PluralRules.prototype.resolvedOptions")
                pluralRulesResolvedOptions
            |> JsClass.defineNamedStaticMethod
                (JsHeap.nameLiteral "supportedLocalesOf")
                (JsHeap.nameLiteral "Intl.PluralRules.supportedLocalesOf")
                supportedLocalesOf

        let listFormatClass =
            JsClass.defineNamedClass<ListFormatBrand, _>
                (JsHeap.nameLiteral "ListFormat")
                (JsHeap.nameLiteral "Intl.ListFormat")
                listFormatConstructor
                (objectPrototype())
            |> JsClass.defineNamedClassMethod
                (JsHeap.nameLiteral "format")
                (JsHeap.nameLiteral "Intl.ListFormat.prototype.format")
                listFormatFormat
            |> JsClass.defineNamedStaticMethod
                (JsHeap.nameLiteral "supportedLocalesOf")
                (JsHeap.nameLiteral "Intl.ListFormat.supportedLocalesOf")
                supportedLocalesOf

        let relativeTimeFormatClass =
            JsClass.defineNamedClass<RelativeTimeFormatBrand, _>
                (JsHeap.nameLiteral "RelativeTimeFormat")
                (JsHeap.nameLiteral "Intl.RelativeTimeFormat")
                relativeTimeFormatConstructor
                (objectPrototype())
            |> JsClass.defineNamedClassMethod
                (JsHeap.nameLiteral "format")
                (JsHeap.nameLiteral "Intl.RelativeTimeFormat.prototype.format")
                relativeTimeFormatFormat
            |> JsClass.defineNamedStaticMethod
                (JsHeap.nameLiteral "supportedLocalesOf")
                (JsHeap.nameLiteral "Intl.RelativeTimeFormat.supportedLocalesOf")
                supportedLocalesOf

        let collatorClass =
            JsClass.defineNamedClass<CollatorBrand, _>
                (JsHeap.nameLiteral "Collator")
                (JsHeap.nameLiteral "Intl.Collator")
                collatorConstructor
                (objectPrototype())
            |> JsClass.defineNamedClassMethod
                (JsHeap.nameLiteral "compare")
                (JsHeap.nameLiteral "Intl.Collator.prototype.compare")
                collatorCompare
            |> JsClass.defineNamedClassMethod
                (JsHeap.nameLiteral "resolvedOptions")
                (JsHeap.nameLiteral "Intl.Collator.prototype.resolvedOptions")
                collatorResolvedOptions
            |> JsClass.defineNamedStaticMethod
                (JsHeap.nameLiteral "supportedLocalesOf")
                (JsHeap.nameLiteral "Intl.Collator.supportedLocalesOf")
                supportedLocalesOf

        let durationFormatClass =
            JsClass.defineNamedClass<DurationFormatBrand, _>
                (JsHeap.nameLiteral "DurationFormat")
                (JsHeap.nameLiteral "Intl.DurationFormat")
                durationFormatConstructor
                (objectPrototype())
            |> JsClass.defineNamedClassMethod
                (JsHeap.nameLiteral "format")
                (JsHeap.nameLiteral "Intl.DurationFormat.prototype.format")
                durationFormatFormat
            |> JsClass.defineNamedClassMethod
                (JsHeap.nameLiteral "resolvedOptions")
                (JsHeap.nameLiteral "Intl.DurationFormat.prototype.resolvedOptions")
                durationFormatResolvedOptions
            |> JsClass.defineNamedStaticMethod
                (JsHeap.nameLiteral "supportedLocalesOf")
                (JsHeap.nameLiteral "Intl.DurationFormat.supportedLocalesOf")
                supportedLocalesOf

        let intl =
            JsObjectDef.defineDefault<IntlBrand> [
                JsObjectDef.data (JsHeap.nameLiteral "DateTimeFormat") (JsClass.classConstructor dateTimeFormatClass)
                JsObjectDef.data (JsHeap.nameLiteral "NumberFormat") (JsClass.classConstructor numberFormatClass)
                JsObjectDef.data (JsHeap.nameLiteral "DisplayNames") (JsClass.classConstructor displayNamesClass)
                JsObjectDef.data (JsHeap.nameLiteral "PluralRules") (JsClass.classConstructor pluralRulesClass)
                JsObjectDef.data (JsHeap.nameLiteral "ListFormat") (JsClass.classConstructor listFormatClass)
                JsObjectDef.data (JsHeap.nameLiteral "RelativeTimeFormat") (JsClass.classConstructor relativeTimeFormatClass)
                JsObjectDef.data (JsHeap.nameLiteral "Collator") (JsClass.classConstructor collatorClass)
                JsObjectDef.data (JsHeap.nameLiteral "DurationFormat") (JsClass.classConstructor durationFormatClass)
                JsObjectDef.namedMethod (JsHeap.nameLiteral "supportedValuesOf") (JsHeap.nameLiteral "Intl.supportedValuesOf") intlSupportedValuesOf
                JsObjectDef.property (JsHeap.nameLiteral "@@3") (JsHeap.stringLiteral "Intl") false false true
            ]
            |> JsObjectDef.value

        publish (JsHeap.nameLiteral "Intl") intl |> ignore
        JsHeap.undefined()
    @>
