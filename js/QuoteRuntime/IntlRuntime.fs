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
type LocaleBrand = LocaleBrand
type WeekInfoBrand = WeekInfoBrand
type SegmenterBrand = SegmenterBrand
type SegmenterOptionsBrand = SegmenterOptionsBrand
type SegmentsBrand = SegmentsBrand
type SegmentDataBrand = SegmentDataBrand
type SegmentIteratorBrand = SegmentIteratorBrand
type FormatPartBrand = FormatPartBrand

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

        and pushPart (parts: JsHeap.Value) (partType: JsHeap.Value) (partValue: JsHeap.Value) =
            if usable parts then
                let obj =
                    JsObjectDef.defineDefault<FormatPartBrand> [
                        JsObjectDef.data (JsHeap.nameLiteral "type") partType
                        JsObjectDef.data (JsHeap.nameLiteral "value") partValue
                    ]
                    |> JsObjectDef.value
                JsHeap.arrayPush parts obj |> ignore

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

        and dateTimeFormatCore (thisArg: JsHeap.Value) (value: JsHeap.Value) (parts: JsHeap.Value) =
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
                if usable optWeekday then
                    pushPart parts (JsHeap.stringLiteral "weekday") weekdayText
                    pushPart parts (JsHeap.stringLiteral "literal") (JsHeap.stringLiteral ", ")
                if usable optMonth then
                    pushPart parts (JsHeap.stringLiteral "month") monthText
                if usable optDay then
                    if usable optMonth then
                        pushPart parts (JsHeap.stringLiteral "literal") (JsHeap.stringLiteral " ")
                    pushPart parts (JsHeap.stringLiteral "day") dayText
                    md <- JsHeap.concat md (JsHeap.concat (JsHeap.stringLiteral " ") dayText)
                if usable optYear then
                    pushPart parts (JsHeap.stringLiteral "literal") (JsHeap.stringLiteral ", ")
                    pushPart parts (JsHeap.stringLiteral "year") yearText
                    md <- JsHeap.concat md (JsHeap.concat (JsHeap.stringLiteral ", ") yearText)
                if usable optWeekday then
                    datePart <- JsHeap.concat weekdayText (JsHeap.concat (JsHeap.stringLiteral ", ") md)
                else
                    datePart <- md
            elif isIsoLocale then
                let mutable numDate = JsHeap.stringLiteral ""
                if usable optWeekday then
                    pushPart parts (JsHeap.stringLiteral "weekday") weekdayText
                if usable optYear then
                    if usable optWeekday then
                        pushPart parts (JsHeap.stringLiteral "literal") (JsHeap.stringLiteral ", ")
                    pushPart parts (JsHeap.stringLiteral "year") yearText
                    numDate <- yearText
                if usable optMonth then
                    if JsHeap.stringLength numDate > 0L then
                        pushPart parts (JsHeap.stringLiteral "literal") (JsHeap.stringLiteral "-")
                        numDate <- JsHeap.concat numDate (JsHeap.concat (JsHeap.stringLiteral "-") monthText)
                    else
                        if usable optWeekday then
                            pushPart parts (JsHeap.stringLiteral "literal") (JsHeap.stringLiteral ", ")
                        numDate <- monthText
                    pushPart parts (JsHeap.stringLiteral "month") monthText
                if usable optDay then
                    if JsHeap.stringLength numDate > 0L then
                        pushPart parts (JsHeap.stringLiteral "literal") (JsHeap.stringLiteral "-")
                        numDate <- JsHeap.concat numDate (JsHeap.concat (JsHeap.stringLiteral "-") dayText)
                    else
                        if usable optWeekday then
                            pushPart parts (JsHeap.stringLiteral "literal") (JsHeap.stringLiteral ", ")
                        numDate <- dayText
                    pushPart parts (JsHeap.stringLiteral "day") dayText
                if usable optWeekday then
                    datePart <-
                        if JsHeap.stringLength numDate > 0L then JsHeap.concat weekdayText (JsHeap.concat (JsHeap.stringLiteral ", ") numDate)
                        else weekdayText
                else
                    datePart <- numDate
            else
                let mutable numDate = JsHeap.stringLiteral ""
                if usable optWeekday then
                    pushPart parts (JsHeap.stringLiteral "weekday") weekdayText
                if usable optMonth then
                    if usable optWeekday then
                        pushPart parts (JsHeap.stringLiteral "literal") (JsHeap.stringLiteral ", ")
                    pushPart parts (JsHeap.stringLiteral "month") monthText
                    numDate <- monthText
                if usable optDay then
                    if JsHeap.stringLength numDate > 0L then
                        pushPart parts (JsHeap.stringLiteral "literal") (JsHeap.stringLiteral "/")
                        numDate <- JsHeap.concat numDate (JsHeap.concat (JsHeap.stringLiteral "/") dayText)
                    else
                        if usable optWeekday then
                            pushPart parts (JsHeap.stringLiteral "literal") (JsHeap.stringLiteral ", ")
                        numDate <- dayText
                    pushPart parts (JsHeap.stringLiteral "day") dayText
                if usable optYear then
                    if JsHeap.stringLength numDate > 0L then
                        pushPart parts (JsHeap.stringLiteral "literal") (JsHeap.stringLiteral "/")
                        numDate <- JsHeap.concat numDate (JsHeap.concat (JsHeap.stringLiteral "/") yearText)
                    else
                        if usable optWeekday then
                            pushPart parts (JsHeap.stringLiteral "literal") (JsHeap.stringLiteral ", ")
                        numDate <- yearText
                    pushPart parts (JsHeap.stringLiteral "year") yearText
                if usable optWeekday then
                    datePart <-
                        if JsHeap.stringLength numDate > 0L then JsHeap.concat weekdayText (JsHeap.concat (JsHeap.stringLiteral ", ") numDate)
                        else weekdayText
                else
                    datePart <- numDate

            let tzNameOpt = JsHeap.get thisArg (JsHeap.nameLiteral "__timeZoneName")
            let tzAbbr =
                if not (usable tzNameOpt) then JsHeap.stringLiteral ""
                elif effectiveOff = -4L then JsHeap.stringLiteral "EDT"
                elif effectiveOff = -5L then
                    if stdOff = -5L then JsHeap.stringLiteral "EST" else JsHeap.stringLiteral "CDT"
                elif effectiveOff = -6L then
                    if stdOff = -6L then JsHeap.stringLiteral "CST" else JsHeap.stringLiteral "MDT"
                elif effectiveOff = -7L then
                    if stdOff = -7L then JsHeap.stringLiteral "MST" else JsHeap.stringLiteral "PDT"
                elif effectiveOff = -8L then JsHeap.stringLiteral "PST"
                else JsHeap.stringLiteral "UTC"
            let tzSuffix =
                if JsHeap.stringLength tzAbbr > 0L then JsHeap.concat (JsHeap.stringLiteral " ") tzAbbr
                else JsHeap.stringLiteral ""

            let hasTime = usable optHour || usable optMinute || usable optSecond
            if not hasTime then
                if JsHeap.stringLength tzSuffix > 0L && JsHeap.stringLength datePart > 0L then
                    pushPart parts (JsHeap.stringLiteral "literal") (JsHeap.stringLiteral " ")
                    pushPart parts (JsHeap.stringLiteral "timeZoneName") tzAbbr
                    JsHeap.concat datePart tzSuffix
                else datePart
            else
                if JsHeap.stringLength datePart > 0L then
                    pushPart parts (JsHeap.stringLiteral "literal") (JsHeap.stringLiteral ", ")
                let h12Flag = JsHeap.get thisArg (JsHeap.nameLiteral "__hour12")
                let use12 = JsHeap.kind h12Flag <> JsHeap.ValueKind.false_
                let mutable hVal = hour
                let dayPeriodWord =
                    if not use12 then JsHeap.stringLiteral ""
                    elif hour >= 12L then
                        hVal <- if hour > 12L then hour - 12L else 12L
                        JsHeap.stringLiteral "PM"
                    else
                        hVal <- if hour = 0L then 12L else hour
                        JsHeap.stringLiteral "AM"
                let ampm =
                    if JsHeap.stringLength dayPeriodWord > 0L then JsHeap.concat (JsHeap.stringLiteral " ") dayPeriodWord
                    else JsHeap.stringLiteral ""
                let mutable timePart = JsHeap.stringLiteral ""
                if usable optHour then
                    let hourText = if sameString optHour (JsHeap.stringLiteral "2-digit") then pad2 hVal else numStr hVal
                    pushPart parts (JsHeap.stringLiteral "hour") hourText
                    timePart <- hourText
                if usable optMinute then
                    let minText = pad2 minute
                    if JsHeap.stringLength timePart > 0L then
                        pushPart parts (JsHeap.stringLiteral "literal") (JsHeap.stringLiteral ":")
                        timePart <- JsHeap.concat timePart (JsHeap.concat (JsHeap.stringLiteral ":") minText)
                    else
                        timePart <- minText
                    pushPart parts (JsHeap.stringLiteral "minute") minText
                if usable optSecond then
                    let secText = pad2 second
                    if JsHeap.stringLength timePart > 0L then
                        pushPart parts (JsHeap.stringLiteral "literal") (JsHeap.stringLiteral ":")
                        timePart <- JsHeap.concat timePart (JsHeap.concat (JsHeap.stringLiteral ":") secText)
                    else
                        timePart <- secText
                    pushPart parts (JsHeap.stringLiteral "second") secText
                if JsHeap.stringLength dayPeriodWord > 0L then
                    pushPart parts (JsHeap.stringLiteral "literal") (JsHeap.stringLiteral " ")
                    pushPart parts (JsHeap.stringLiteral "dayPeriod") dayPeriodWord
                if JsHeap.stringLength tzAbbr > 0L then
                    pushPart parts (JsHeap.stringLiteral "literal") (JsHeap.stringLiteral " ")
                    pushPart parts (JsHeap.stringLiteral "timeZoneName") tzAbbr
                timePart <- JsHeap.concat timePart (JsHeap.concat ampm tzSuffix)
                if JsHeap.stringLength datePart > 0L then JsHeap.concat datePart (JsHeap.concat (JsHeap.stringLiteral ", ") timePart)
                else timePart

        and dateTimeFormatFormat (thisArg: JsHeap.Value) (value: JsHeap.Value) =
            dateTimeFormatCore thisArg value (JsHeap.undefined())

        and dateTimeFormatFormatToParts (thisArg: JsHeap.Value) (value: JsHeap.Value) =
            let parts = JsHeap.newArray 0L
            dateTimeFormatCore thisArg value parts |> ignore
            parts

        and hasCurrencyCode (table: JsHeap.Value) (code: JsHeap.Value) =
            let needle = JsHeap.concat (JsHeap.concat (JsHeap.stringLiteral "|") code) (JsHeap.stringLiteral "|")
            let idxFn = JsHeap.get table (JsHeap.nameLiteral "indexOf")
            Float.toInt (JsHeap.float64Bits (JsHeap.call1 idxFn table needle)) >= 0L

        and currencyMinorDigits (code: JsHeap.Value) =
            let zeroTable = JsHeap.stringLiteral "|JPY|KRW|VND|CLP|ISK|HUF|BIF|DJF|GNF|KMF|PYG|RWF|UGX|VUV|XAF|XOF|XPF|"
            let threeTable = JsHeap.stringLiteral "|BHD|IQD|JOD|KWD|LYD|OMR|TND|"
            if hasCurrencyCode zeroTable code then 0L
            elif hasCurrencyCode threeTable code then 3L
            else 2L

        and currencyNameTable () =
            JsHeap.stringLiteral "|USD=US Dollar|EUR=Euro|GBP=British Pound|JPY=Japanese Yen|CAD=Canadian Dollar|AUD=Australian Dollar|CHF=Swiss Franc|SEK=Swedish Krona|NOK=Norwegian Krone|DKK=Danish Krone|NZD=New Zealand Dollar|CNY=Chinese Yuan|HKD=Hong Kong Dollar|SGD=Singapore Dollar|KRW=South Korean Won|INR=Indian Rupee|BRL=Brazilian Real|MXN=Mexican Peso|PLN=Polish Zloty|AED=UAE Dirham|BHD=Bahraini Dinar|CLP=Chilean Peso|CZK=Czech Koruna|HUF=Hungarian Forint|IDR=Indonesian Rupiah|ILS=Israeli New Shekel|ISK=Icelandic Krona|KWD=Kuwaiti Dinar|MYR=Malaysian Ringgit|PHP=Philippine Peso|RUB=Russian Ruble|SAR=Saudi Riyal|THB=Thai Baht|TRY=Turkish Lira|TWD=New Taiwan Dollar|VND=Vietnamese Dong|ZAR=South African Rand|"

        and currencyDisplayText (code: JsHeap.Value) (display: JsHeap.Value) =
            if sameString display (JsHeap.stringLiteral "code") then
                code
            elif sameString display (JsHeap.stringLiteral "name") then
                let found = findMappedDisplayName (currencyNameTable()) code
                if usable found then found else code
            elif sameString display (JsHeap.stringLiteral "narrowSymbol") then
                let narrowTable = JsHeap.stringLiteral "|USD=$|CAD=$|AUD=$|NZD=$|HKD=$|MXN=$|SGD=$|TWD=$|EUR=€|GBP=£|JPY=¥|CNY=¥|KRW=₩|INR=₹|BRL=R$|ILS=₪|PHP=₱|VND=₫|TRY=₺|RUB=₽|THB=฿|SEK=kr|NOK=kr|DKK=kr|PLN=zł|"
                let found = findMappedDisplayName narrowTable code
                if usable found then found else code
            else
                let symTable = JsHeap.stringLiteral "|USD=$|EUR=€|GBP=£|JPY=¥|KRW=₩|CAD=CA$|AUD=A$|NZD=NZ$|HKD=HK$|MXN=MX$|CNY=CN¥|INR=₹|BRL=R$|TWD=NT$|ILS=₪|PHP=₱|VND=₫|TRY=₺|RUB=₽|THB=฿|"
                let found = findMappedDisplayName symTable code
                if usable found then found else code

        and isSpacedCurrencyDisplay (code: JsHeap.Value) (display: JsHeap.Value) (symText: JsHeap.Value) =
            if sameString display (JsHeap.stringLiteral "code") || sameString display (JsHeap.stringLiteral "name") then
                true
            elif sameString symText code then
                true
            elif sameString display (JsHeap.stringLiteral "narrowSymbol")
                 && (sameString symText (JsHeap.stringLiteral "kr") || sameString symText (JsHeap.stringLiteral "zł")) then
                true
            else
                false

        and numberFormatConstructor (thisArg: JsHeap.Value) (locales: JsHeap.Value) (options: JsHeap.Value) =
            let target = constructorTarget thisArg (JsHeap.nameLiteral "NumberFormat")
            storeLocale target locales |> ignore
            let style = optionString options (JsHeap.nameLiteral "style") (JsHeap.stringLiteral "decimal")
            JsHeap.set target (JsHeap.nameLiteral "__style") style |> ignore
            let isPercent = sameString style (JsHeap.stringLiteral "percent")
            let isCurrency = sameString style (JsHeap.stringLiteral "currency")
            let rawCurrency =
                if usable options then JsHeap.get options (JsHeap.nameLiteral "currency")
                else JsHeap.undefined()
            let currencyCode =
                if JsHeap.kind rawCurrency = JsHeap.ValueKind.undefined then
                    if isCurrency then
                        throwIntlError (JsHeap.nameLiteral "TypeError") (JsHeap.stringLiteral "Currency code is required with currency style.") |> ignore
                    JsHeap.undefined()
                else
                    let s = JsHeap.toString rawCurrency
                    if JsHeap.stringLength s = 3L && isAllAlpha s 0L 3L then
                        JsHeap.stringAsciiUpper s
                    else
                        throwIntlError (JsHeap.nameLiteral "RangeError") (JsHeap.concat (JsHeap.stringLiteral "Invalid currency code : ") s) |> ignore
                        JsHeap.undefined()
            let currencyDisplay =
                let raw =
                    if usable options then JsHeap.get options (JsHeap.nameLiteral "currencyDisplay")
                    else JsHeap.undefined()
                if JsHeap.kind raw = JsHeap.ValueKind.undefined then
                    JsHeap.stringLiteral "symbol"
                else
                    let s = JsHeap.toString raw
                    if sameString s (JsHeap.stringLiteral "symbol")
                       || sameString s (JsHeap.stringLiteral "narrowSymbol")
                       || sameString s (JsHeap.stringLiteral "code")
                       || sameString s (JsHeap.stringLiteral "name") then
                        s
                    else
                        throwIntlError (JsHeap.nameLiteral "RangeError") (JsHeap.concat (JsHeap.stringLiteral "Invalid currencyDisplay: ") s) |> ignore
                        JsHeap.stringLiteral "symbol"
            let currencySign =
                let raw =
                    if usable options then JsHeap.get options (JsHeap.nameLiteral "currencySign")
                    else JsHeap.undefined()
                if JsHeap.kind raw = JsHeap.ValueKind.undefined then
                    JsHeap.stringLiteral "standard"
                else
                    let s = JsHeap.toString raw
                    if sameString s (JsHeap.stringLiteral "standard")
                       || sameString s (JsHeap.stringLiteral "accounting") then
                        s
                    else
                        throwIntlError (JsHeap.nameLiteral "RangeError") (JsHeap.concat (JsHeap.stringLiteral "Invalid currencySign: ") s) |> ignore
                        JsHeap.stringLiteral "standard"
            if isCurrency then
                JsHeap.set target (JsHeap.nameLiteral "__currency") currencyCode |> ignore
                JsHeap.set target (JsHeap.nameLiteral "__currencyDisplay") currencyDisplay |> ignore
                JsHeap.set target (JsHeap.nameLiteral "__currencySign") currencySign |> ignore
            let minDigits =
                if usable options then
                    clampIntegerDigits (JsHeap.get options (JsHeap.nameLiteral "minimumIntegerDigits"))
                else
                    1L
            JsHeap.set target (JsHeap.nameLiteral "__minimumIntegerDigits") (JsHeap.int minDigits) |> ignore
            let hasOption (name: JsHeap.Name) =
                usable options && usable (JsHeap.get options name)
            let clampedIntOption (name: JsHeap.Name) (minBound: int64) (maxBound: int64) (fallback: int64) =
                if usable options then
                    let value = JsHeap.get options name
                    if usable value then
                        let raw = Float.toInt (JsHeap.float64Bits value)
                        if raw < minBound then minBound elif raw > maxBound then maxBound else raw
                    else fallback
                else fallback
            let hasMinFraction = hasOption (JsHeap.nameLiteral "minimumFractionDigits")
            let hasMaxFraction = hasOption (JsHeap.nameLiteral "maximumFractionDigits")
            let hasMinSig = hasOption (JsHeap.nameLiteral "minimumSignificantDigits")
            let hasMaxSig = hasOption (JsHeap.nameLiteral "maximumSignificantDigits")
            let hasFd = hasMinFraction || hasMaxFraction
            let hasSd = hasMinSig || hasMaxSig
            let notation = optionString options (JsHeap.nameLiteral "notation") (JsHeap.stringLiteral "standard")
            let isCompact = sameString notation (JsHeap.stringLiteral "compact")
            let compactDisplay = optionString options (JsHeap.nameLiteral "compactDisplay") (JsHeap.stringLiteral "short")
            let rawRoundingPriority = optionString options (JsHeap.nameLiteral "roundingPriority") (JsHeap.stringLiteral "auto")
            let minorDigits = if isCurrency then currencyMinorDigits currencyCode else 0L
            let defaultMinFraction = if isCurrency then minorDigits else 0L
            let defaultMaxFraction =
                if isCurrency then minorDigits
                elif isPercent then 0L
                else 3L
            let minFraction, maxFraction, minSig, maxSig, roundingPriority, roundingType =
                if not hasFd && not hasSd then
                    if isCompact then
                        0L, 0L, 1L, 2L, JsHeap.stringLiteral "morePrecision", JsHeap.stringLiteral "morePrecision"
                    else
                        defaultMinFraction, defaultMaxFraction, 1L, 2L, JsHeap.stringLiteral "auto", JsHeap.stringLiteral "fractionDigits"
                else
                    let rawMinF = clampedIntOption (JsHeap.nameLiteral "minimumFractionDigits") 0L 20L defaultMinFraction
                    let rawMaxF = clampedIntOption (JsHeap.nameLiteral "maximumFractionDigits") 0L 20L defaultMaxFraction
                    let minF =
                        if not hasMinFraction && hasMaxFraction && rawMinF > rawMaxF then rawMaxF
                        else rawMinF
                    let maxF = if rawMaxF < minF then minF else rawMaxF
                    let rawMinS = clampedIntOption (JsHeap.nameLiteral "minimumSignificantDigits") 1L 21L 1L
                    let rawMaxS = clampedIntOption (JsHeap.nameLiteral "maximumSignificantDigits") 1L 21L 21L
                    let minS = rawMinS
                    let maxS = if rawMaxS < minS then minS else rawMaxS
                    let rType =
                        if sameString rawRoundingPriority (JsHeap.stringLiteral "morePrecision") then
                            JsHeap.stringLiteral "morePrecision"
                        elif sameString rawRoundingPriority (JsHeap.stringLiteral "lessPrecision") then
                            JsHeap.stringLiteral "lessPrecision"
                        elif hasSd then
                            JsHeap.stringLiteral "significantDigits"
                        else
                            JsHeap.stringLiteral "fractionDigits"
                    let rPrio =
                        if sameString rType (JsHeap.stringLiteral "morePrecision")
                           || sameString rType (JsHeap.stringLiteral "lessPrecision") then
                            rType
                        else
                            JsHeap.stringLiteral "auto"
                    minF, maxF, minS, maxS, rPrio, rType
            JsHeap.set target (JsHeap.nameLiteral "__minimumFractionDigits") (JsHeap.int minFraction) |> ignore
            JsHeap.set target (JsHeap.nameLiteral "__maximumFractionDigits") (JsHeap.int maxFraction) |> ignore
            JsHeap.set target (JsHeap.nameLiteral "__minimumSignificantDigits") (JsHeap.int minSig) |> ignore
            JsHeap.set target (JsHeap.nameLiteral "__maximumSignificantDigits") (JsHeap.int maxSig) |> ignore
            JsHeap.set target (JsHeap.nameLiteral "__roundingPriority") roundingPriority |> ignore
            JsHeap.set target (JsHeap.nameLiteral "__roundingType") roundingType |> ignore
            let grouping =
                if usable options then
                    let value = JsHeap.get options (JsHeap.nameLiteral "useGrouping")
                    not (JsHeap.kind value = JsHeap.ValueKind.false_)
                else true
            JsHeap.set target (JsHeap.nameLiteral "__useGrouping") (JsHeap.bool grouping) |> ignore
            JsHeap.set target (JsHeap.nameLiteral "__notation") notation |> ignore
            JsHeap.set target (JsHeap.nameLiteral "__compactDisplay") compactDisplay |> ignore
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

        // Rounded half up to maximumFractionDigits (0..20), trailing zeros kept down to
        // minimumFractionDigits, the integer part grouped in threes (useGrouping).
        and emitGroupedIntegerParts (parts: JsHeap.Value) (digits: JsHeap.Value) =
            if usable parts then
                let len = JsHeap.stringLength digits
                let rem = len % 3L
                let mutable pos = 0L
                while pos < len do
                    let chunkLen = if pos = 0L && rem <> 0L then rem else 3L
                    if pos > 0L then
                        pushPart parts (JsHeap.stringLiteral "group") (JsHeap.stringLiteral ",")
                    pushPart parts (JsHeap.stringLiteral "integer") (JsHeap.stringSlice digits pos chunkLen)
                    pos <- pos + chunkLen

        and pushNumberPrefixParts (parts: JsHeap.Value) (negative: bool) (isCurrency: bool) (curText: JsHeap.Value) (curSpaced: bool) (curSuffix: bool) (isAccounting: bool) =
            if usable parts then
                if isCurrency && not curSuffix then
                    if negative then
                        if isAccounting then
                            pushPart parts (JsHeap.stringLiteral "literal") (JsHeap.stringLiteral "(")
                        else
                            pushPart parts (JsHeap.stringLiteral "minusSign") (JsHeap.stringLiteral "-")
                    pushPart parts (JsHeap.stringLiteral "currency") curText
                    if curSpaced then
                        pushPart parts (JsHeap.stringLiteral "literal") (JsHeap.stringLiteral " ")
                elif negative then
                    pushPart parts (JsHeap.stringLiteral "minusSign") (JsHeap.stringLiteral "-")

        and pushNumberSuffixParts (parts: JsHeap.Value) (negative: bool) (isPercent: bool) (isCurrency: bool) (curText: JsHeap.Value) (curSuffix: bool) (isAccounting: bool) =
            if usable parts then
                if isCurrency then
                    if curSuffix then
                        pushPart parts (JsHeap.stringLiteral "literal") (JsHeap.stringLiteral " ")
                        pushPart parts (JsHeap.stringLiteral "currency") curText
                    elif negative && isAccounting then
                        pushPart parts (JsHeap.stringLiteral "literal") (JsHeap.stringLiteral ")")
                elif isPercent then
                    pushPart parts (JsHeap.stringLiteral "percentSign") (JsHeap.stringLiteral "%")

        and formatNumberWithAffixes (bodyText: JsHeap.Value) (negative: bool) (isPercent: bool) (isCurrency: bool) (curText: JsHeap.Value) (curSpaced: bool) (curSuffix: bool) (isAccounting: bool) =
            let prefix =
                if isCurrency && not curSuffix then
                    let sign =
                        if negative then
                            if isAccounting then JsHeap.stringLiteral "(" else JsHeap.stringLiteral "-"
                        else JsHeap.stringLiteral ""
                    let space = if curSpaced then JsHeap.stringLiteral " " else JsHeap.stringLiteral ""
                    JsHeap.concat (JsHeap.concat sign curText) space
                elif negative then
                    JsHeap.stringLiteral "-"
                else
                    JsHeap.stringLiteral ""
            let suffix =
                if isCurrency then
                    if curSuffix then JsHeap.concat (JsHeap.stringLiteral " ") curText
                    elif negative && isAccounting then JsHeap.stringLiteral ")"
                    else JsHeap.stringLiteral ""
                elif isPercent then
                    JsHeap.stringLiteral "%"
                else
                    JsHeap.stringLiteral ""
            JsHeap.concat (JsHeap.concat prefix bodyText) suffix

        and numberFormatCore (thisArg: JsHeap.Value) (value: JsHeap.Value) (parts: JsHeap.Value) =
            let bits = JsHeap.float64Bits value
            let plain = JsHeap.toString (JsHeap.numberFromFloat64Bits bits)
            let zero = Float.fromInt 0L
            let isNan = sameString plain (JsHeap.stringLiteral "NaN")
            let negative = not isNan && Float.cmp bits zero < 0L
            let absBits = if negative then Float.sub zero bits else bits
            let million = Float.fromInt 1000000L
            let limit = Float.mul million (Float.fromInt 1000000000L)
            let style =
                let s = JsHeap.get thisArg (JsHeap.nameLiteral "__style")
                if usable s then s else JsHeap.stringLiteral "decimal"
            let isPercent = sameString style (JsHeap.stringLiteral "percent")
            let isCurrency = sameString style (JsHeap.stringLiteral "currency")
            let curCode =
                if isCurrency then JsHeap.get thisArg (JsHeap.nameLiteral "__currency")
                else JsHeap.undefined()
            let curDisplay =
                if isCurrency then
                    let d = JsHeap.get thisArg (JsHeap.nameLiteral "__currencyDisplay")
                    if usable d then d else JsHeap.stringLiteral "symbol"
                else JsHeap.undefined()
            let curSign =
                if isCurrency then
                    let sg = JsHeap.get thisArg (JsHeap.nameLiteral "__currencySign")
                    if usable sg then sg else JsHeap.stringLiteral "standard"
                else JsHeap.undefined()
            let isAccounting = isCurrency && sameString curSign (JsHeap.stringLiteral "accounting")
            let curSuffix = isCurrency && sameString curDisplay (JsHeap.stringLiteral "name")
            let curText =
                if isCurrency && usable curCode then currencyDisplayText curCode curDisplay
                else JsHeap.stringLiteral ""
            let curSpaced =
                if isCurrency && usable curCode then isSpacedCurrencyDisplay curCode curDisplay curText
                else false
            if not (isPlainDecimal plain) || Float.cmp absBits limit > 0L then
                if isCurrency then
                    let unsignedPlain =
                        if negative && JsHeap.stringLength plain > 1L && sameString (JsHeap.stringSlice plain 0L 1L) (JsHeap.stringLiteral "-") then
                            JsHeap.stringSlice plain 1L (JsHeap.stringLength plain - 1L)
                        else plain
                    pushNumberPrefixParts parts negative isCurrency curText curSpaced curSuffix isAccounting
                    if usable parts then
                        if sameString unsignedPlain (JsHeap.stringLiteral "NaN") then
                            pushPart parts (JsHeap.stringLiteral "nan") unsignedPlain
                        elif sameString unsignedPlain (JsHeap.stringLiteral "Infinity") then
                            pushPart parts (JsHeap.stringLiteral "infinity") unsignedPlain
                        else
                            pushPart parts (JsHeap.stringLiteral "integer") unsignedPlain
                    pushNumberSuffixParts parts negative isPercent isCurrency curText curSuffix isAccounting
                    formatNumberWithAffixes unsignedPlain negative isPercent isCurrency curText curSpaced curSuffix isAccounting
                else
                    if usable parts then
                        if sameString plain (JsHeap.stringLiteral "NaN") then
                            pushPart parts (JsHeap.stringLiteral "nan") plain
                        elif sameString plain (JsHeap.stringLiteral "Infinity") then
                            pushPart parts (JsHeap.stringLiteral "infinity") plain
                        elif sameString plain (JsHeap.stringLiteral "-Infinity") then
                            pushPart parts (JsHeap.stringLiteral "minusSign") (JsHeap.stringLiteral "-")
                            pushPart parts (JsHeap.stringLiteral "infinity") (JsHeap.stringLiteral "Infinity")
                        elif negative && JsHeap.stringLength plain > 1L then
                            pushPart parts (JsHeap.stringLiteral "minusSign") (JsHeap.stringLiteral "-")
                            pushPart parts (JsHeap.stringLiteral "integer") (JsHeap.stringSlice plain 1L (JsHeap.stringLength plain - 1L))
                        else
                            pushPart parts (JsHeap.stringLiteral "integer") plain
                    plain
            else
                let storedMaxFraction = storedInt thisArg (JsHeap.nameLiteral "__maximumFractionDigits") 3L
                let minFraction = storedInt thisArg (JsHeap.nameLiteral "__minimumFractionDigits") 0L
                let minSig = storedInt thisArg (JsHeap.nameLiteral "__minimumSignificantDigits") 1L
                let maxSig = storedInt thisArg (JsHeap.nameLiteral "__maximumSignificantDigits") 21L
                let roundingType =
                    let rt = JsHeap.get thisArg (JsHeap.nameLiteral "__roundingType")
                    if usable rt then rt else JsHeap.stringLiteral "fractionDigits"
                let workAbsBits = if isPercent then Float.mul absBits (Float.fromInt 100L) else absBits
                let notation = JsHeap.get thisArg (JsHeap.nameLiteral "__notation")
                let isCompact = sameString notation (JsHeap.stringLiteral "compact")
                let repeatZeros (count: int64) =
                    let mutable out = JsHeap.stringLiteral ""
                    let mutable zi = 0L
                    while zi < count do
                        out <- JsHeap.concat out (JsHeap.stringLiteral "0")
                        zi <- zi + 1L
                    out
                let fixedDotIndex (text: JsHeap.Value) =
                    let fixedLen = JsHeap.stringLength text
                    let mutable dotPos = -1L
                    let mutable di = 0L
                    while di < fixedLen && dotPos < 0L do
                        if JsHeap.stringCharCodeAt text di = 46L then
                            dotPos <- di
                        di <- di + 1L
                    dotPos
                let fixedIntPart (text: JsHeap.Value) (dotPos: int64) =
                    if dotPos >= 0L then JsHeap.stringSlice text 0L dotPos
                    else text
                let fixedFracPartMin (text: JsHeap.Value) (dotPos: int64) (minFracArg: int64) =
                    let fixedLen = JsHeap.stringLength text
                    let mutable fracDigits =
                        if dotPos >= 0L && dotPos + 1L < fixedLen then
                            JsHeap.stringSlice text (dotPos + 1L) (fixedLen - dotPos - 1L)
                        else JsHeap.stringLiteral ""
                    while JsHeap.stringLength fracDigits < minFracArg do
                        fracDigits <- JsHeap.concat fracDigits (JsHeap.stringLiteral "0")
                    let mutable keep = JsHeap.stringLength fracDigits
                    while keep > minFracArg && JsHeap.stringCharCodeAt fracDigits (keep - 1L) = 48L do
                        keep <- keep - 1L
                    JsHeap.stringSlice fracDigits 0L keep
                let parsePrecision (valBits: int64) (pArg: int64) (outPair: JsHeap.Value) =
                    let precText = JsHeap.numberFormat (JsHeap.numberFromFloat64Bits valBits) JsHeap.NumFormatMode.precision pArg
                    let precLen = JsHeap.stringLength precText
                    let mutable dotPos = -1L
                    let mutable ePos = -1L
                    let mutable pi = 0L
                    while pi < precLen do
                        let ch = JsHeap.stringCharCodeAt precText pi
                        if ch = 46L && dotPos < 0L then dotPos <- pi
                        elif ch = 101L && ePos < 0L then ePos <- pi
                        pi <- pi + 1L
                    let mutable sigDigits = JsHeap.stringLiteral ""
                    let mutable expVal = 0L
                    if ePos >= 0L then
                        if dotPos >= 0L && dotPos < ePos then
                            sigDigits <- JsHeap.concat (JsHeap.stringSlice precText 0L dotPos) (JsHeap.stringSlice precText (dotPos + 1L) (ePos - dotPos - 1L))
                        else
                            sigDigits <- JsHeap.stringSlice precText 0L ePos
                        let mutable expSign = 1L
                        let mutable ei = ePos + 1L
                        if ei < precLen then
                            let sCh = JsHeap.stringCharCodeAt precText ei
                            if sCh = 45L then
                                expSign <- -1L
                                ei <- ei + 1L
                            elif sCh = 43L then
                                ei <- ei + 1L
                        let mutable expAbs = 0L
                        while ei < precLen do
                            expAbs <- expAbs * 10L + (JsHeap.stringCharCodeAt precText ei - 48L)
                            ei <- ei + 1L
                        expVal <- expSign * expAbs
                    elif dotPos < 0L then
                        sigDigits <- precText
                        expVal <- pArg - 1L
                    elif dotPos = 1L && JsHeap.stringCharCodeAt precText 0L = 48L then
                        let mutable zeroCount = 0L
                        let mutable zi = dotPos + 1L
                        while zi < precLen && JsHeap.stringCharCodeAt precText zi = 48L do
                            zeroCount <- zeroCount + 1L
                            zi <- zi + 1L
                        expVal <- -(zeroCount + 1L)
                        sigDigits <- JsHeap.stringSlice precText (dotPos + 1L + zeroCount) (precLen - (dotPos + 1L + zeroCount))
                    else
                        expVal <- dotPos - 1L
                        sigDigits <- JsHeap.concat (JsHeap.stringSlice precText 0L dotPos) (JsHeap.stringSlice precText (dotPos + 1L) (precLen - dotPos - 1L))
                    JsHeap.arraySet outPair 0L sigDigits |> ignore
                    expVal
                let buildScaledDecimalParts (sigDigits: JsHeap.Value) (scaledExp: int64) (minFracReq: int64) (outPair: JsHeap.Value) =
                    let sigLen = JsHeap.stringLength sigDigits
                    let mutable rawInt = JsHeap.stringLiteral "0"
                    let mutable rawFrac = JsHeap.stringLiteral ""
                    if scaledExp >= 0L then
                        let intKeep = scaledExp + 1L
                        if intKeep <= sigLen then
                            rawInt <- JsHeap.stringSlice sigDigits 0L intKeep
                            rawFrac <- JsHeap.stringSlice sigDigits intKeep (sigLen - intKeep)
                        else
                            rawInt <- JsHeap.concat sigDigits (repeatZeros (intKeep - sigLen))
                            rawFrac <- JsHeap.stringLiteral ""
                    else
                        let leadZeros = -(scaledExp + 1L)
                        rawInt <- JsHeap.stringLiteral "0"
                        rawFrac <- JsHeap.concat (repeatZeros leadZeros) sigDigits
                    while JsHeap.stringLength rawFrac < minFracReq do
                        rawFrac <- JsHeap.concat rawFrac (JsHeap.stringLiteral "0")
                    let mutable keep = JsHeap.stringLength rawFrac
                    while keep > minFracReq && JsHeap.stringCharCodeAt rawFrac (keep - 1L) = 48L do
                        keep <- keep - 1L
                    JsHeap.arraySet outPair 0L rawInt |> ignore
                    JsHeap.arraySet outPair 1L (JsHeap.stringSlice rawFrac 0L keep) |> ignore
                let formatFixedToPair (valBits: int64) (shift: int64) (minFracArg: int64) (maxFracArg: int64) (outPair: JsHeap.Value) =
                    let effMax = if maxFracArg < 0L then 0L elif maxFracArg > 20L then 20L else maxFracArg
                    let effMin = if minFracArg < 0L then 0L elif minFracArg > effMax then effMax else minFracArg
                    if shift = 0L then
                        let fixedText = JsHeap.numberFormat (JsHeap.numberFromFloat64Bits valBits) JsHeap.NumFormatMode.fixed_ effMax
                        let dotPos = fixedDotIndex fixedText
                        JsHeap.arraySet outPair 0L (fixedIntPart fixedText dotPos) |> ignore
                        JsHeap.arraySet outPair 1L (fixedFracPartMin fixedText dotPos effMin) |> ignore
                    else
                        let mutable e0 = 0L
                        let mutable pow10Val = Float.fromInt 10L
                        while Float.cmp valBits pow10Val >= 0L && e0 < 20L do
                            e0 <- e0 + 1L
                            pow10Val <- Float.mul pow10Val (Float.fromInt 10L)
                        let pNeeded = e0 + effMax - shift + 1L
                        let pClamped = if pNeeded < 1L then 1L elif pNeeded > 100L then 100L else pNeeded
                        let sigPair = JsHeap.newArray 2L
                        let expVal = parsePrecision valBits pClamped sigPair
                        let sigDigits = JsHeap.arrayGetIndex sigPair 0L
                        let scaledExp = expVal - shift
                        buildScaledDecimalParts sigDigits scaledExp effMin outPair
                    -effMax
                let formatPrecisionToPair (valBits: int64) (shift: int64) (minSigArg: int64) (maxSigArg: int64) (outPair: JsHeap.Value) =
                    let effMaxSig = if maxSigArg < 1L then 1L elif maxSigArg > 21L then 21L else maxSigArg
                    let effMinSig = if minSigArg < 1L then 1L elif minSigArg > effMaxSig then effMaxSig else minSigArg
                    if Float.cmp valBits (Float.fromInt 0L) = 0L then
                        JsHeap.arraySet outPair 0L (JsHeap.stringLiteral "0") |> ignore
                        JsHeap.arraySet outPair 1L (repeatZeros (effMinSig - 1L)) |> ignore
                        1L - effMaxSig
                    else
                        let sigPair = JsHeap.newArray 2L
                        let expVal = parsePrecision valBits effMaxSig sigPair
                        let sigDigits = JsHeap.arrayGetIndex sigPair 0L
                        let scaledExp = expVal - shift
                        let minFracReq =
                            if scaledExp >= 0L then
                                let intKeep = scaledExp + 1L
                                if effMinSig > intKeep then effMinSig - intKeep else 0L
                            else
                                (-(scaledExp + 1L)) + effMinSig
                        buildScaledDecimalParts sigDigits scaledExp minFracReq outPair
                        scaledExp - effMaxSig + 1L
                let formatNumberToPair (valBits: int64) (shift: int64) (outPair: JsHeap.Value) =
                    if sameString roundingType (JsHeap.stringLiteral "significantDigits") then
                        formatPrecisionToPair valBits shift minSig maxSig outPair |> ignore
                    elif sameString roundingType (JsHeap.stringLiteral "morePrecision")
                         || sameString roundingType (JsHeap.stringLiteral "lessPrecision") then
                        let fdPair = JsHeap.newArray 2L
                        let sdPair = JsHeap.newArray 2L
                        let rFd = formatFixedToPair valBits shift minFraction storedMaxFraction fdPair
                        let rSd = formatPrecisionToPair valBits shift minSig maxSig sdPair
                        let pickFd =
                            if sameString roundingType (JsHeap.stringLiteral "morePrecision") then rFd < rSd
                            else rFd >= rSd
                        let chosen = if pickFd then fdPair else sdPair
                        JsHeap.arraySet outPair 0L (JsHeap.arrayGetIndex chosen 0L) |> ignore
                        JsHeap.arraySet outPair 1L (JsHeap.arrayGetIndex chosen 1L) |> ignore
                    else
                        formatFixedToPair valBits shift minFraction storedMaxFraction outPair |> ignore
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
                    let shift = tier * 3L
                    let outPair = JsHeap.newArray 2L
                    formatNumberToPair workAbsBits shift outPair
                    let mutable rawIntDigits = JsHeap.arrayGetIndex outPair 0L
                    let mutable fracDigits = JsHeap.arrayGetIndex outPair 1L
                    if JsHeap.stringLength rawIntDigits >= 4L && tier < 4L then
                        tier <- tier + 1L
                        formatNumberToPair (Float.fromInt 1L) 0L outPair
                        rawIntDigits <- JsHeap.arrayGetIndex outPair 0L
                        fracDigits <- JsHeap.arrayGetIndex outPair 1L
                    let digits = padInteger rawIntDigits (minimumIntegerDigits thisArg)
                    let useGrouping = tier = 0L && isTrue (JsHeap.get thisArg (JsHeap.nameLiteral "__useGrouping"))
                    let grouped = if useGrouping then groupDigits digits else digits
                    let fracPart =
                        if JsHeap.stringLength fracDigits = 0L then JsHeap.stringLiteral ""
                        else JsHeap.concat (JsHeap.stringLiteral ".") fracDigits
                    let compactDisplay = JsHeap.get thisArg (JsHeap.nameLiteral "__compactDisplay")
                    let isLong = sameString compactDisplay (JsHeap.stringLiteral "long")
                    let compactWord =
                        if tier = 4L then (if isLong then JsHeap.stringLiteral "trillion" else JsHeap.stringLiteral "T")
                        elif tier = 3L then (if isLong then JsHeap.stringLiteral "billion" else JsHeap.stringLiteral "B")
                        elif tier = 2L then (if isLong then JsHeap.stringLiteral "million" else JsHeap.stringLiteral "M")
                        elif tier = 1L then (if isLong then JsHeap.stringLiteral "thousand" else JsHeap.stringLiteral "K")
                        else JsHeap.stringLiteral ""
                    let suffix =
                        if JsHeap.stringLength compactWord = 0L then JsHeap.stringLiteral ""
                        elif isLong then JsHeap.concat (JsHeap.stringLiteral " ") compactWord
                        else compactWord
                    pushNumberPrefixParts parts negative isCurrency curText curSpaced curSuffix isAccounting
                    if usable parts then
                        if useGrouping then
                            emitGroupedIntegerParts parts digits
                        else
                            pushPart parts (JsHeap.stringLiteral "integer") digits
                        if JsHeap.stringLength fracDigits > 0L then
                            pushPart parts (JsHeap.stringLiteral "decimal") (JsHeap.stringLiteral ".")
                            pushPart parts (JsHeap.stringLiteral "fraction") fracDigits
                        if JsHeap.stringLength compactWord > 0L then
                            if isLong then
                                pushPart parts (JsHeap.stringLiteral "literal") (JsHeap.stringLiteral " ")
                            pushPart parts (JsHeap.stringLiteral "compact") compactWord
                    pushNumberSuffixParts parts negative isPercent isCurrency curText curSuffix isAccounting
                    let body0 = JsHeap.concat (JsHeap.concat grouped fracPart) suffix
                    formatNumberWithAffixes body0 negative isPercent isCurrency curText curSpaced curSuffix isAccounting
                else
                    let outPair = JsHeap.newArray 2L
                    formatNumberToPair workAbsBits 0L outPair
                    let rawIntDigits = JsHeap.arrayGetIndex outPair 0L
                    let fracDigits = JsHeap.arrayGetIndex outPair 1L
                    let digits = padInteger rawIntDigits (minimumIntegerDigits thisArg)
                    let useGrouping = isTrue (JsHeap.get thisArg (JsHeap.nameLiteral "__useGrouping"))
                    let grouped = if useGrouping then groupDigits digits else digits
                    let fracPart =
                        if JsHeap.stringLength fracDigits = 0L then JsHeap.stringLiteral ""
                        else JsHeap.concat (JsHeap.stringLiteral ".") fracDigits
                    pushNumberPrefixParts parts negative isCurrency curText curSpaced curSuffix isAccounting
                    if usable parts then
                        if useGrouping then
                            emitGroupedIntegerParts parts digits
                        else
                            pushPart parts (JsHeap.stringLiteral "integer") digits
                        if JsHeap.stringLength fracDigits > 0L then
                            pushPart parts (JsHeap.stringLiteral "decimal") (JsHeap.stringLiteral ".")
                            pushPart parts (JsHeap.stringLiteral "fraction") fracDigits
                    pushNumberSuffixParts parts negative isPercent isCurrency curText curSuffix isAccounting
                    let body0 = JsHeap.concat grouped fracPart
                    formatNumberWithAffixes body0 negative isPercent isCurrency curText curSpaced curSuffix isAccounting

        and numberFormatFormat (thisArg: JsHeap.Value) (value: JsHeap.Value) =
            numberFormatCore thisArg value (JsHeap.undefined())

        and numberFormatFormatToParts (thisArg: JsHeap.Value) (value: JsHeap.Value) =
            let parts = JsHeap.newArray 0L
            numberFormatCore thisArg value parts |> ignore
            parts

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
                    let upper = JsHeap.call0 (JsHeap.get codeStr (JsHeap.nameLiteral "toUpperCase")) codeStr
                    findMappedDisplayName (currencyNameTable()) upper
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
        and listFormatCore (thisArg: JsHeap.Value) (list: JsHeap.Value) (parts: JsHeap.Value) =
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
                if i = 0L then
                    out <- item
                elif isUnit then
                    let sep = JsHeap.stringLiteral ", "
                    pushPart parts (JsHeap.stringLiteral "literal") sep
                    out <- JsHeap.concat (JsHeap.concat out sep) item
                elif i = length - 1L then
                    let separator = if length = 2L then JsHeap.stringLiteral " " else JsHeap.stringLiteral ", "
                    let lit = JsHeap.concat (JsHeap.concat separator word) (JsHeap.stringLiteral " ")
                    pushPart parts (JsHeap.stringLiteral "literal") lit
                    out <- JsHeap.concat (JsHeap.concat out lit) item
                else
                    let sep = JsHeap.stringLiteral ", "
                    pushPart parts (JsHeap.stringLiteral "literal") sep
                    out <- JsHeap.concat (JsHeap.concat out sep) item
                pushPart parts (JsHeap.stringLiteral "element") item
                i <- i + 1L
            out

        and listFormatFormat (thisArg: JsHeap.Value) (list: JsHeap.Value) =
            listFormatCore thisArg list (JsHeap.undefined())

        and listFormatFormatToParts (thisArg: JsHeap.Value) (list: JsHeap.Value) =
            let parts = JsHeap.newArray 0L
            listFormatCore thisArg list parts |> ignore
            parts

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
            let roundingPriority =
                let rp = JsHeap.get thisArg (JsHeap.nameLiteral "__roundingPriority")
                if usable rp then rp else JsHeap.stringLiteral "auto"
            let roundingType =
                let rt = JsHeap.get thisArg (JsHeap.nameLiteral "__roundingType")
                if usable rt then rt else JsHeap.stringLiteral "fractionDigits"
            let resolved =
                JsObjectDef.defineDefault<NumberFormatOptionsBrand> [
                    JsObjectDef.data (JsHeap.nameLiteral "locale") (storedLocale thisArg)
                    JsObjectDef.data (JsHeap.nameLiteral "numberingSystem") (JsHeap.stringLiteral "latn")
                    JsObjectDef.data (JsHeap.nameLiteral "style") style
                    JsObjectDef.data (JsHeap.nameLiteral "notation") notation
                    JsObjectDef.data (JsHeap.nameLiteral "minimumIntegerDigits") (JsHeap.int (minimumIntegerDigits thisArg))
                    JsObjectDef.data (JsHeap.nameLiteral "roundingPriority") roundingPriority
                ]
                |> JsObjectDef.value
            if sameString notation (JsHeap.stringLiteral "compact") then
                let cd = JsHeap.get thisArg (JsHeap.nameLiteral "__compactDisplay")
                JsHeap.defineOwnData resolved (JsHeap.nameLiteral "compactDisplay")
                    (if usable cd then cd else JsHeap.stringLiteral "short") |> ignore
            if sameString roundingType (JsHeap.stringLiteral "fractionDigits")
               || sameString roundingType (JsHeap.stringLiteral "morePrecision")
               || sameString roundingType (JsHeap.stringLiteral "lessPrecision") then
                JsHeap.defineOwnData resolved (JsHeap.nameLiteral "minimumFractionDigits")
                    (JsHeap.int (storedInt thisArg (JsHeap.nameLiteral "__minimumFractionDigits") 0L)) |> ignore
                JsHeap.defineOwnData resolved (JsHeap.nameLiteral "maximumFractionDigits")
                    (JsHeap.int (storedInt thisArg (JsHeap.nameLiteral "__maximumFractionDigits") 3L)) |> ignore
            if sameString roundingType (JsHeap.stringLiteral "significantDigits")
               || sameString roundingType (JsHeap.stringLiteral "morePrecision")
               || sameString roundingType (JsHeap.stringLiteral "lessPrecision") then
                JsHeap.defineOwnData resolved (JsHeap.nameLiteral "minimumSignificantDigits")
                    (JsHeap.int (storedInt thisArg (JsHeap.nameLiteral "__minimumSignificantDigits") 1L)) |> ignore
                JsHeap.defineOwnData resolved (JsHeap.nameLiteral "maximumSignificantDigits")
                    (JsHeap.int (storedInt thisArg (JsHeap.nameLiteral "__maximumSignificantDigits") 21L)) |> ignore
            if sameString style (JsHeap.stringLiteral "currency") then
                let cur = JsHeap.get thisArg (JsHeap.nameLiteral "__currency")
                let curDisplay = JsHeap.get thisArg (JsHeap.nameLiteral "__currencyDisplay")
                let curSign = JsHeap.get thisArg (JsHeap.nameLiteral "__currencySign")
                if usable cur then
                    JsHeap.defineOwnData resolved (JsHeap.nameLiteral "currency") cur |> ignore
                JsHeap.defineOwnData resolved (JsHeap.nameLiteral "currencyDisplay")
                    (if usable curDisplay then curDisplay else JsHeap.stringLiteral "symbol") |> ignore
                JsHeap.defineOwnData resolved (JsHeap.nameLiteral "currencySign")
                    (if usable curSign then curSign else JsHeap.stringLiteral "standard") |> ignore
            resolved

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

        and isAsciiUpper (c: int64) = c >= 65L && c <= 90L

        and isAsciiLower (c: int64) = c >= 97L && c <= 122L

        and isAsciiAlpha (c: int64) = isAsciiUpper c || isAsciiLower c

        and isAsciiDigit (c: int64) = c >= 48L && c <= 57L

        and isAsciiAlnum (c: int64) = isAsciiAlpha c || isAsciiDigit c

        and isAllAlpha (s: JsHeap.Value) (start: int64) (len: int64) =
            let mutable ok = len > 0L && start + len <= JsHeap.stringLength s
            let mutable i = 0L
            while ok && i < len do
                if not (isAsciiAlpha (JsHeap.stringCharCodeAt s (start + i))) then ok <- false
                i <- i + 1L
            ok

        and isAllDigits (s: JsHeap.Value) (start: int64) (len: int64) =
            let mutable ok = len > 0L && start + len <= JsHeap.stringLength s
            let mutable i = 0L
            while ok && i < len do
                if not (isAsciiDigit (JsHeap.stringCharCodeAt s (start + i))) then ok <- false
                i <- i + 1L
            ok

        and isAllAlnum (s: JsHeap.Value) (start: int64) (len: int64) =
            let mutable ok = len > 0L && start + len <= JsHeap.stringLength s
            let mutable i = 0L
            while ok && i < len do
                if not (isAsciiAlnum (JsHeap.stringCharCodeAt s (start + i))) then ok <- false
                i <- i + 1L
            ok

        and toTitleAscii (s: JsHeap.Value) =
            let len = JsHeap.stringLength s
            if len = 0L then s
            else
                let first = JsHeap.stringAsciiUpper (JsHeap.stringSlice s 0L 1L)
                let rest = if len > 1L then JsHeap.stringAsciiLower (JsHeap.stringSlice s 1L (len - 1L)) else JsHeap.stringLiteral ""
                JsHeap.concat first rest

        and requireOptionsObject (options: JsHeap.Value) =
            if JsHeap.kind options <> JsHeap.ValueKind.undefined && not (isObjectLike options) then
                throwIntlError (JsHeap.nameLiteral "TypeError") (JsHeap.stringLiteral "Options must be an object") |> ignore

        and splitDashSubtags (tag: JsHeap.Value) =
            let len = JsHeap.stringLength tag
            if len = 0L then
                throwIntlError (JsHeap.nameLiteral "RangeError") (JsHeap.stringLiteral "Incorrect locale information provided") |> ignore
            let subtags = JsHeap.newArray 0L
            let mutable start = 0L
            let mutable i = 0L
            while i <= len do
                if i = len || JsHeap.stringCharCodeAt tag i = 45L then
                    let partLen = i - start
                    if partLen <= 0L || not (isAllAlnum tag start partLen) then
                        throwIntlError (JsHeap.nameLiteral "RangeError") (JsHeap.concat (JsHeap.stringLiteral "Incorrect locale information provided: ") tag) |> ignore
                    JsHeap.arrayPush subtags (JsHeap.stringSlice tag start partLen) |> ignore
                    start <- i + 1L
                i <- i + 1L
            subtags

        and isValidLangSubtag (s: JsHeap.Value) =
            let len = JsHeap.stringLength s
            ((len = 2L || len = 3L || (len >= 5L && len <= 8L)) && isAllAlpha s 0L len)

        and isValidScriptSubtag (s: JsHeap.Value) =
            JsHeap.stringLength s = 4L && isAllAlpha s 0L 4L

        and isValidRegionSubtag (s: JsHeap.Value) =
            let len = JsHeap.stringLength s
            (len = 2L && isAllAlpha s 0L 2L) || (len = 3L && isAllDigits s 0L 3L)

        and isValidVariantSubtag (s: JsHeap.Value) =
            let len = JsHeap.stringLength s
            if not (isAllAlnum s 0L len) then false
            elif len >= 5L && len <= 8L then true
            elif len = 4L && isAsciiDigit (JsHeap.stringCharCodeAt s 0L) then true
            else false

        and isValidExtensionType (s: JsHeap.Value) =
            let len = JsHeap.stringLength s
            if len = 0L then false
            else
                let mutable ok = true
                let mutable start = 0L
                let mutable i = 0L
                while ok && i <= len do
                    if i = len || JsHeap.stringCharCodeAt s i = 45L then
                        let plen = i - start
                        if plen < 3L || plen > 8L || not (isAllAlnum s start plen) then ok <- false
                        start <- i + 1L
                    i <- i + 1L
                ok

        and isValidHourCycle (s: JsHeap.Value) =
            sameString s (JsHeap.stringLiteral "h11")
            || sameString s (JsHeap.stringLiteral "h12")
            || sameString s (JsHeap.stringLiteral "h23")
            || sameString s (JsHeap.stringLiteral "h24")

        and isValidCaseFirst (s: JsHeap.Value) =
            sameString s (JsHeap.stringLiteral "upper")
            || sameString s (JsHeap.stringLiteral "lower")
            || sameString s (JsHeap.stringLiteral "false")

        and localeConstructor (thisArg: JsHeap.Value) (tagArg: JsHeap.Value) (options: JsHeap.Value) =
            let mutable rawTag = JsHeap.undefined()
            if JsHeap.kind tagArg = JsHeap.ValueKind.string then
                rawTag <- tagArg
            elif isObjectLike tagArg then
                let existingTag = JsHeap.get tagArg (JsHeap.nameLiteral "__localeTag")
                if usable existingTag && JsHeap.kind existingTag = JsHeap.ValueKind.string then
                    rawTag <- existingTag
                else
                    rawTag <- JsHeap.toString tagArg
            else
                throwIntlError (JsHeap.nameLiteral "TypeError") (JsHeap.stringLiteral "First argument to Intl.Locale constructor can't be empty or missing") |> ignore
            requireOptionsObject options
            let subtags = splitDashSubtags rawTag
            let count = JsHeap.arrayLength subtags
            let langRaw = JsHeap.arrayGetIndex subtags 0L
            if not (isValidLangSubtag langRaw) then
                throwIntlError (JsHeap.nameLiteral "RangeError") (JsHeap.concat (JsHeap.stringLiteral "Incorrect locale information provided: ") rawTag) |> ignore
            let mutable lang = JsHeap.stringAsciiLower langRaw
            let mutable idx = 1L
            let mutable script = JsHeap.undefined()
            if idx < count then
                let cand = JsHeap.arrayGetIndex subtags idx
                if isValidScriptSubtag cand then
                    script <- toTitleAscii cand
                    idx <- idx + 1L
            let mutable region = JsHeap.undefined()
            if idx < count then
                let cand = JsHeap.arrayGetIndex subtags idx
                if isValidRegionSubtag cand then
                    region <- JsHeap.stringAsciiUpper cand
                    idx <- idx + 1L
            let variants = JsHeap.newArray 0L
            while idx < count && JsHeap.stringLength (JsHeap.arrayGetIndex subtags idx) > 1L do
                let v = JsHeap.arrayGetIndex subtags idx
                if not (isValidVariantSubtag v) then
                    throwIntlError (JsHeap.nameLiteral "RangeError") (JsHeap.concat (JsHeap.stringLiteral "Incorrect locale information provided: ") rawTag) |> ignore
                JsHeap.arrayPush variants (JsHeap.stringAsciiLower v) |> ignore
                idx <- idx + 1L
            let mutable calendar = JsHeap.undefined()
            let mutable caseFirst = JsHeap.undefined()
            let mutable collation = JsHeap.undefined()
            let mutable hourCycle = JsHeap.undefined()
            let mutable numberingSystem = JsHeap.undefined()
            let mutable numeric = false
            let mutable hasNumeric = false
            let mutable seenU = false
            while idx < count do
                let singleton = JsHeap.stringAsciiLower (JsHeap.arrayGetIndex subtags idx)
                if JsHeap.stringLength singleton <> 1L then
                    throwIntlError (JsHeap.nameLiteral "RangeError") (JsHeap.concat (JsHeap.stringLiteral "Incorrect locale information provided: ") rawTag) |> ignore
                if sameString singleton (JsHeap.stringLiteral "x") then
                    if idx + 1L >= count then
                        throwIntlError (JsHeap.nameLiteral "RangeError") (JsHeap.concat (JsHeap.stringLiteral "Incorrect locale information provided: ") rawTag) |> ignore
                    idx <- count
                elif sameString singleton (JsHeap.stringLiteral "u") then
                    if seenU then
                        throwIntlError (JsHeap.nameLiteral "RangeError") (JsHeap.concat (JsHeap.stringLiteral "Duplicate unicode extension in locale: ") rawTag) |> ignore
                    seenU <- true
                    idx <- idx + 1L
                    if idx >= count || JsHeap.stringLength (JsHeap.arrayGetIndex subtags idx) = 1L then
                        throwIntlError (JsHeap.nameLiteral "RangeError") (JsHeap.concat (JsHeap.stringLiteral "Incorrect locale information provided: ") rawTag) |> ignore
                    while idx < count && JsHeap.stringLength (JsHeap.arrayGetIndex subtags idx) >= 3L do
                        idx <- idx + 1L
                    while idx < count && JsHeap.stringLength (JsHeap.arrayGetIndex subtags idx) > 1L do
                        let k = JsHeap.stringAsciiLower (JsHeap.arrayGetIndex subtags idx)
                        if JsHeap.stringLength k <> 2L then
                            throwIntlError (JsHeap.nameLiteral "RangeError") (JsHeap.concat (JsHeap.stringLiteral "Incorrect locale information provided: ") rawTag) |> ignore
                        idx <- idx + 1L
                        let mutable kval = JsHeap.stringLiteral ""
                        while idx < count && JsHeap.stringLength (JsHeap.arrayGetIndex subtags idx) >= 3L do
                            let part = JsHeap.stringAsciiLower (JsHeap.arrayGetIndex subtags idx)
                            kval <- if JsHeap.stringLength kval = 0L then part else JsHeap.concat (JsHeap.concat kval (JsHeap.stringLiteral "-")) part
                            idx <- idx + 1L
                        if sameString k (JsHeap.stringLiteral "ca") && JsHeap.stringLength kval > 0L then
                            if not (usable calendar) then calendar <- kval
                        elif sameString k (JsHeap.stringLiteral "co") && JsHeap.stringLength kval > 0L then
                            if not (usable collation) then collation <- kval
                        elif sameString k (JsHeap.stringLiteral "hc") && JsHeap.stringLength kval > 0L then
                            if not (usable hourCycle) && isValidHourCycle kval then hourCycle <- kval
                        elif sameString k (JsHeap.stringLiteral "kf") && JsHeap.stringLength kval > 0L then
                            if not (usable caseFirst) && isValidCaseFirst kval then caseFirst <- kval
                        elif sameString k (JsHeap.stringLiteral "kn") then
                            if not hasNumeric then
                                hasNumeric <- true
                                if JsHeap.stringLength kval = 0L || sameString kval (JsHeap.stringLiteral "true") then
                                    numeric <- true
                                elif sameString kval (JsHeap.stringLiteral "false") then
                                    numeric <- false
                        elif sameString k (JsHeap.stringLiteral "nu") && JsHeap.stringLength kval > 0L then
                            if not (usable numberingSystem) then numberingSystem <- kval
                else
                    idx <- idx + 1L
                    if idx >= count || JsHeap.stringLength (JsHeap.arrayGetIndex subtags idx) = 1L then
                        throwIntlError (JsHeap.nameLiteral "RangeError") (JsHeap.concat (JsHeap.stringLiteral "Incorrect locale information provided: ") rawTag) |> ignore
                    while idx < count && JsHeap.stringLength (JsHeap.arrayGetIndex subtags idx) > 1L do
                        idx <- idx + 1L
            if usable options then
                let optLang = JsHeap.get options (JsHeap.nameLiteral "language")
                if JsHeap.kind optLang <> JsHeap.ValueKind.undefined then
                    let s = JsHeap.toString optLang
                    if not (isValidLangSubtag s) then
                        throwIntlError (JsHeap.nameLiteral "RangeError") (JsHeap.stringLiteral "Invalid language option") |> ignore
                    lang <- JsHeap.stringAsciiLower s
                let optScript = JsHeap.get options (JsHeap.nameLiteral "script")
                if JsHeap.kind optScript <> JsHeap.ValueKind.undefined then
                    let s = JsHeap.toString optScript
                    if not (isValidScriptSubtag s) then
                        throwIntlError (JsHeap.nameLiteral "RangeError") (JsHeap.stringLiteral "Invalid script option") |> ignore
                    script <- toTitleAscii s
                let optRegion = JsHeap.get options (JsHeap.nameLiteral "region")
                if JsHeap.kind optRegion <> JsHeap.ValueKind.undefined then
                    let s = JsHeap.toString optRegion
                    if not (isValidRegionSubtag s) then
                        throwIntlError (JsHeap.nameLiteral "RangeError") (JsHeap.stringLiteral "Invalid region option") |> ignore
                    region <- JsHeap.stringAsciiUpper s
                let optCal = JsHeap.get options (JsHeap.nameLiteral "calendar")
                if JsHeap.kind optCal <> JsHeap.ValueKind.undefined then
                    let s = JsHeap.stringAsciiLower (JsHeap.toString optCal)
                    if not (isValidExtensionType s) then
                        throwIntlError (JsHeap.nameLiteral "RangeError") (JsHeap.stringLiteral "Invalid calendar option") |> ignore
                    calendar <- s
                let optKf = JsHeap.get options (JsHeap.nameLiteral "caseFirst")
                if JsHeap.kind optKf <> JsHeap.ValueKind.undefined then
                    let s = JsHeap.toString optKf
                    if not (isValidCaseFirst s) then
                        throwIntlError (JsHeap.nameLiteral "RangeError") (JsHeap.stringLiteral "Invalid caseFirst option") |> ignore
                    caseFirst <- s
                let optCol = JsHeap.get options (JsHeap.nameLiteral "collation")
                if JsHeap.kind optCol <> JsHeap.ValueKind.undefined then
                    let s = JsHeap.stringAsciiLower (JsHeap.toString optCol)
                    if not (isValidExtensionType s) then
                        throwIntlError (JsHeap.nameLiteral "RangeError") (JsHeap.stringLiteral "Invalid collation option") |> ignore
                    collation <- s
                let optHc = JsHeap.get options (JsHeap.nameLiteral "hourCycle")
                if JsHeap.kind optHc <> JsHeap.ValueKind.undefined then
                    let s = JsHeap.toString optHc
                    if not (isValidHourCycle s) then
                        throwIntlError (JsHeap.nameLiteral "RangeError") (JsHeap.stringLiteral "Invalid hourCycle option") |> ignore
                    hourCycle <- s
                let optNu = JsHeap.get options (JsHeap.nameLiteral "numberingSystem")
                if JsHeap.kind optNu <> JsHeap.ValueKind.undefined then
                    let s = JsHeap.stringAsciiLower (JsHeap.toString optNu)
                    if not (isValidExtensionType s) then
                        throwIntlError (JsHeap.nameLiteral "RangeError") (JsHeap.stringLiteral "Invalid numberingSystem option") |> ignore
                    numberingSystem <- s
                let optKn = JsHeap.get options (JsHeap.nameLiteral "numeric")
                if JsHeap.kind optKn <> JsHeap.ValueKind.undefined then
                    let boolCtor = JsHeap.get (JsHeap.globalThis()) (JsHeap.nameLiteral "Boolean")
                    numeric <- isTrue (JsHeap.call1 boolCtor (JsHeap.undefined()) optKn)
                    hasNumeric <- true
            let mutable baseName = lang
            if usable script then
                baseName <- JsHeap.concat (JsHeap.concat baseName (JsHeap.stringLiteral "-")) script
            if usable region then
                baseName <- JsHeap.concat (JsHeap.concat baseName (JsHeap.stringLiteral "-")) region
            let vLen = JsHeap.arrayLength variants
            let mutable vi = 0L
            while vi < vLen do
                baseName <- JsHeap.concat (JsHeap.concat baseName (JsHeap.stringLiteral "-")) (JsHeap.arrayGetIndex variants vi)
                vi <- vi + 1L
            let mutable uExt = JsHeap.stringLiteral ""
            if usable calendar then
                uExt <- JsHeap.concat uExt (JsHeap.concat (JsHeap.stringLiteral "-ca-") calendar)
            if usable collation then
                uExt <- JsHeap.concat uExt (JsHeap.concat (JsHeap.stringLiteral "-co-") collation)
            if usable hourCycle then
                uExt <- JsHeap.concat uExt (JsHeap.concat (JsHeap.stringLiteral "-hc-") hourCycle)
            if usable caseFirst then
                uExt <- JsHeap.concat uExt (JsHeap.concat (JsHeap.stringLiteral "-kf-") caseFirst)
            if hasNumeric then
                uExt <- JsHeap.concat uExt (if numeric then JsHeap.stringLiteral "-kn" else JsHeap.stringLiteral "-kn-false")
            if usable numberingSystem then
                uExt <- JsHeap.concat uExt (JsHeap.concat (JsHeap.stringLiteral "-nu-") numberingSystem)
            let fullTag =
                if JsHeap.stringLength uExt > 0L then JsHeap.concat (JsHeap.concat baseName (JsHeap.stringLiteral "-u")) uExt
                else baseName
            let target = constructorTarget thisArg (JsHeap.nameLiteral "Locale")
            JsHeap.set target (JsHeap.nameLiteral "__localeTag") fullTag |> ignore
            JsHeap.set target (JsHeap.nameLiteral "__baseName") baseName |> ignore
            JsHeap.set target (JsHeap.nameLiteral "__language") lang |> ignore
            JsHeap.set target (JsHeap.nameLiteral "__script") script |> ignore
            JsHeap.set target (JsHeap.nameLiteral "__region") region |> ignore
            JsHeap.set target (JsHeap.nameLiteral "__calendar") calendar |> ignore
            JsHeap.set target (JsHeap.nameLiteral "__caseFirst") caseFirst |> ignore
            JsHeap.set target (JsHeap.nameLiteral "__collation") collation |> ignore
            JsHeap.set target (JsHeap.nameLiteral "__hourCycle") hourCycle |> ignore
            JsHeap.set target (JsHeap.nameLiteral "__numberingSystem") numberingSystem |> ignore
            JsHeap.set target (JsHeap.nameLiteral "__numeric") (JsHeap.bool numeric) |> ignore
            target

        and requireLocaleThis (thisArg: JsHeap.Value) =
            if not (isObjectLike thisArg) || not (usable (JsHeap.get thisArg (JsHeap.nameLiteral "__localeTag"))) then
                throwIntlError (JsHeap.nameLiteral "TypeError") (JsHeap.stringLiteral "Method Intl.Locale getter called on incompatible receiver") |> ignore

        and localeGetBaseName (thisArg: JsHeap.Value) =
            requireLocaleThis thisArg
            JsHeap.get thisArg (JsHeap.nameLiteral "__baseName")

        and localeGetLanguage (thisArg: JsHeap.Value) =
            requireLocaleThis thisArg
            JsHeap.get thisArg (JsHeap.nameLiteral "__language")

        and localeGetScript (thisArg: JsHeap.Value) =
            requireLocaleThis thisArg
            JsHeap.get thisArg (JsHeap.nameLiteral "__script")

        and localeGetRegion (thisArg: JsHeap.Value) =
            requireLocaleThis thisArg
            JsHeap.get thisArg (JsHeap.nameLiteral "__region")

        and localeGetCalendar (thisArg: JsHeap.Value) =
            requireLocaleThis thisArg
            JsHeap.get thisArg (JsHeap.nameLiteral "__calendar")

        and localeGetCaseFirst (thisArg: JsHeap.Value) =
            requireLocaleThis thisArg
            JsHeap.get thisArg (JsHeap.nameLiteral "__caseFirst")

        and localeGetCollation (thisArg: JsHeap.Value) =
            requireLocaleThis thisArg
            JsHeap.get thisArg (JsHeap.nameLiteral "__collation")

        and localeGetHourCycle (thisArg: JsHeap.Value) =
            requireLocaleThis thisArg
            JsHeap.get thisArg (JsHeap.nameLiteral "__hourCycle")

        and localeGetNumberingSystem (thisArg: JsHeap.Value) =
            requireLocaleThis thisArg
            JsHeap.get thisArg (JsHeap.nameLiteral "__numberingSystem")

        and localeGetNumeric (thisArg: JsHeap.Value) =
            requireLocaleThis thisArg
            JsHeap.get thisArg (JsHeap.nameLiteral "__numeric")

        and localeToString (thisArg: JsHeap.Value) =
            requireLocaleThis thisArg
            JsHeap.get thisArg (JsHeap.nameLiteral "__localeTag")

        and likelySubtagFor (lang: JsHeap.Value) (script: JsHeap.Value) (region: JsHeap.Value) =
            let table = JsHeap.stringLiteral "|en=en-Latn-US|es=es-Latn-ES|fr=fr-Latn-FR|de=de-Latn-DE|it=it-Latn-IT|pt=pt-Latn-BR|pt-PT=pt-Latn-PT|nl=nl-Latn-NL|ru=ru-Cyrl-RU|uk=uk-Cyrl-UA|ja=ja-Jpan-JP|ko=ko-Kore-KR|zh=zh-Hans-CN|zh-TW=zh-Hant-TW|zh-HK=zh-Hant-HK|zh-MO=zh-Hant-MO|zh-Hant=zh-Hant-TW|zh-Hans=zh-Hans-CN|ar=ar-Arab-EG|hi=hi-Deva-IN|he=he-Hebr-IL|el=el-Grek-GR|th=th-Thai-TH|tr=tr-Latn-TR|pl=pl-Latn-PL|sv=sv-Latn-SE|da=da-Latn-DK|fi=fi-Latn-FI|nb=nb-Latn-NO|nn=nn-Latn-NO|no=no-Latn-NO|cs=cs-Latn-CZ|hu=hu-Latn-HU|ro=ro-Latn-RO|vi=vi-Latn-VN|id=id-Latn-ID|ms=ms-Latn-MY|fa=fa-Arab-IR|ur=ur-Arab-PK|bn=bn-Beng-BD|ta=ta-Taml-IN|te=te-Telu-IN|sr=sr-Cyrl-RS|sr-Latn=sr-Latn-RS|bg=bg-Cyrl-BG|hr=hr-Latn-HR|sk=sk-Latn-SK|sl=sl-Latn-SI|et=et-Latn-EE|lv=lv-Latn-LV|lt=lt-Latn-LT|is=is-Latn-IS|fil=fil-Latn-PH|sw=sw-Latn-TZ|und=en-Latn-US|"
            let mutable hit = JsHeap.undefined()
            if usable script then
                hit <- findMappedDisplayName table (JsHeap.concat (JsHeap.concat lang (JsHeap.stringLiteral "-")) script)
            if not (usable hit) && usable region then
                hit <- findMappedDisplayName table (JsHeap.concat (JsHeap.concat lang (JsHeap.stringLiteral "-")) region)
            if not (usable hit) then
                hit <- findMappedDisplayName table lang
            if usable hit then hit
            else JsHeap.concat lang (JsHeap.stringLiteral "-Latn-US")

        and localeExtractExt (tag: JsHeap.Value) (baseName: JsHeap.Value) =
            let fullLen = JsHeap.stringLength tag
            let baseLen = JsHeap.stringLength baseName
            if fullLen > baseLen then JsHeap.stringSlice tag baseLen (fullLen - baseLen)
            else JsHeap.stringLiteral ""

        and localeMaximize (thisArg: JsHeap.Value) =
            requireLocaleThis thisArg
            let lang0 = JsHeap.get thisArg (JsHeap.nameLiteral "__language")
            let script0 = JsHeap.get thisArg (JsHeap.nameLiteral "__script")
            let region0 = JsHeap.get thisArg (JsHeap.nameLiteral "__region")
            let likely = splitDashSubtags (likelySubtagFor lang0 script0 region0)
            let maxLang = if sameString lang0 (JsHeap.stringLiteral "und") then JsHeap.arrayGetIndex likely 0L else lang0
            let maxScript = if usable script0 then script0 else JsHeap.arrayGetIndex likely 1L
            let maxRegion = if usable region0 then region0 else JsHeap.arrayGetIndex likely 2L
            let maxBase = JsHeap.concat (JsHeap.concat (JsHeap.concat maxLang (JsHeap.stringLiteral "-")) maxScript) (JsHeap.concat (JsHeap.stringLiteral "-") maxRegion)
            let ext = localeExtractExt (JsHeap.get thisArg (JsHeap.nameLiteral "__localeTag")) (JsHeap.get thisArg (JsHeap.nameLiteral "__baseName"))
            localeConstructor (JsHeap.newObjectWithPrototype (prototypeFor (JsHeap.nameLiteral "Locale"))) (JsHeap.concat maxBase ext) (JsHeap.undefined())

        and localeMinimize (thisArg: JsHeap.Value) =
            requireLocaleThis thisArg
            let lang0 = JsHeap.get thisArg (JsHeap.nameLiteral "__language")
            let script0 = JsHeap.get thisArg (JsHeap.nameLiteral "__script")
            let region0 = JsHeap.get thisArg (JsHeap.nameLiteral "__region")
            let likely = splitDashSubtags (likelySubtagFor lang0 script0 region0)
            let lScript = JsHeap.arrayGetIndex likely 1L
            let lRegion = JsHeap.arrayGetIndex likely 2L
            let langOnly = splitDashSubtags (likelySubtagFor lang0 (JsHeap.undefined()) (JsHeap.undefined()))
            let defaultScript = JsHeap.arrayGetIndex langOnly 1L
            let defaultRegion = JsHeap.arrayGetIndex langOnly 2L
            let keepScript = usable script0 && not (sameString script0 defaultScript)
            let keepRegion =
                if not (usable region0) then false
                elif keepScript then not (sameString region0 lRegion)
                else not (sameString region0 defaultRegion)
            let mutable minBase = lang0
            if keepScript then
                minBase <- JsHeap.concat (JsHeap.concat minBase (JsHeap.stringLiteral "-")) script0
            if keepRegion then
                minBase <- JsHeap.concat (JsHeap.concat minBase (JsHeap.stringLiteral "-")) region0
            let ext = localeExtractExt (JsHeap.get thisArg (JsHeap.nameLiteral "__localeTag")) (JsHeap.get thisArg (JsHeap.nameLiteral "__baseName"))
            localeConstructor (JsHeap.newObjectWithPrototype (prototypeFor (JsHeap.nameLiteral "Locale"))) (JsHeap.concat minBase ext) (JsHeap.undefined())

        and localeSingleItemArray (v: JsHeap.Value) (fallback: JsHeap.Value) =
            let arr = JsHeap.newArray 0L
            JsHeap.arrayPush arr (if usable v then v else fallback) |> ignore
            arr

        and localeGetCalendars (thisArg: JsHeap.Value) =
            requireLocaleThis thisArg
            localeSingleItemArray (JsHeap.get thisArg (JsHeap.nameLiteral "__calendar")) (JsHeap.stringLiteral "gregory")

        and localeGetCollations (thisArg: JsHeap.Value) =
            requireLocaleThis thisArg
            localeSingleItemArray (JsHeap.get thisArg (JsHeap.nameLiteral "__collation")) (JsHeap.stringLiteral "default")

        and localeGetHourCycles (thisArg: JsHeap.Value) =
            requireLocaleThis thisArg
            let region = JsHeap.get thisArg (JsHeap.nameLiteral "__region")
            let fallback = if usable region && sameString region (JsHeap.stringLiteral "US") then JsHeap.stringLiteral "h12" else JsHeap.stringLiteral "h23"
            localeSingleItemArray (JsHeap.get thisArg (JsHeap.nameLiteral "__hourCycle")) fallback

        and localeGetNumberingSystems (thisArg: JsHeap.Value) =
            requireLocaleThis thisArg
            localeSingleItemArray (JsHeap.get thisArg (JsHeap.nameLiteral "__numberingSystem")) (JsHeap.stringLiteral "latn")

        and localeGetTimeZones (thisArg: JsHeap.Value) =
            requireLocaleThis thisArg
            let region = JsHeap.get thisArg (JsHeap.nameLiteral "__region")
            if not (usable region) then
                JsHeap.undefined()
            else
                let tz =
                    if sameString region (JsHeap.stringLiteral "US") then JsHeap.stringLiteral "America/New_York"
                    elif sameString region (JsHeap.stringLiteral "GB") then JsHeap.stringLiteral "Europe/London"
                    elif sameString region (JsHeap.stringLiteral "DE") then JsHeap.stringLiteral "Europe/Berlin"
                    elif sameString region (JsHeap.stringLiteral "FR") then JsHeap.stringLiteral "Europe/Paris"
                    elif sameString region (JsHeap.stringLiteral "JP") then JsHeap.stringLiteral "Asia/Tokyo"
                    elif sameString region (JsHeap.stringLiteral "CN") then JsHeap.stringLiteral "Asia/Shanghai"
                    elif sameString region (JsHeap.stringLiteral "CA") then JsHeap.stringLiteral "America/Toronto"
                    elif sameString region (JsHeap.stringLiteral "AU") then JsHeap.stringLiteral "Australia/Sydney"
                    else JsHeap.stringLiteral "UTC"
                let arr = JsHeap.newArray 0L
                JsHeap.arrayPush arr tz |> ignore
                arr

        and localeGetWeekInfo (thisArg: JsHeap.Value) =
            requireLocaleThis thisArg
            let region = JsHeap.get thisArg (JsHeap.nameLiteral "__region")
            let firstDay =
                if usable region && (sameString region (JsHeap.stringLiteral "US") || sameString region (JsHeap.stringLiteral "CA") || sameString region (JsHeap.stringLiteral "JP")) then 7L
                else 1L
            let minimalDays =
                if usable region && (sameString region (JsHeap.stringLiteral "DE") || sameString region (JsHeap.stringLiteral "FR") || sameString region (JsHeap.stringLiteral "GB") || sameString region (JsHeap.stringLiteral "NL") || sameString region (JsHeap.stringLiteral "SE")) then 4L
                else 1L
            let weekend = JsHeap.newArray 0L
            JsHeap.arrayPush weekend (JsHeap.int 6L) |> ignore
            JsHeap.arrayPush weekend (JsHeap.int 7L) |> ignore
            JsObjectDef.defineDefault<WeekInfoBrand> [
                JsObjectDef.data (JsHeap.nameLiteral "firstDay") (JsHeap.int firstDay)
                JsObjectDef.data (JsHeap.nameLiteral "weekend") weekend
                JsObjectDef.data (JsHeap.nameLiteral "minimalDays") (JsHeap.int minimalDays)
            ]
            |> JsObjectDef.value

        and segmenterIteratorIdentity (thisArg: JsHeap.Value) =
            thisArg

        and ensureIteratorPrototype () =
            let existing = JsHeap.runtimeContextGet JsHeap.RuntimeContextSlot.iteratorIntrinsics
            if JsHeap.kind existing = JsHeap.ValueKind.array then
                JsHeap.arrayGetIndex existing JsHeap.IteratorIntrinsic.iteratorPrototype
            else
                let created = JsHeap.newArray JsHeap.IteratorIntrinsic.count
                let mutable i = 0L
                while i < JsHeap.IteratorIntrinsic.count do
                    JsHeap.arraySet created i (JsHeap.undefined()) |> ignore
                    i <- i + 1L
                let prototype = JsHeap.newObject()
                JsHeap.defineOwnData prototype (JsHeap.nameLiteral "@@1")
                    (JsHeap.functionValue segmenterIteratorIdentity (JsHeap.nameLiteral "[Symbol.iterator]")) |> ignore
                JsHeap.setOwnPropertyFlagsByValue prototype (JsHeap.stringLiteral "@@1") 5L |> ignore
                JsHeap.arraySet created JsHeap.IteratorIntrinsic.iteratorPrototype prototype |> ignore
                JsHeap.runtimeContextSet JsHeap.RuntimeContextSlot.iteratorIntrinsics created |> ignore
                prototype

        and isHighSurrogate (c: int64) = c >= 0xD800L && c <= 0xDBFFL

        and isLowSurrogateExact (c: int64) = c >= 0xDC00L && c <= 0xDFFFL

        and nextCodePointEnd (text: JsHeap.Value) (pos: int64) (len: int64) =
            if pos >= len then len
            else
                let c0 = JsHeap.stringCharCodeAt text pos
                if isHighSurrogate c0 && pos + 1L < len && isLowSurrogateExact (JsHeap.stringCharCodeAt text (pos + 1L)) then
                    pos + 2L
                else
                    pos + 1L

        and codePointAt (text: JsHeap.Value) (pos: int64) (len: int64) =
            let c0 = JsHeap.stringCharCodeAt text pos
            if isHighSurrogate c0 && pos + 1L < len then
                let c1 = JsHeap.stringCharCodeAt text (pos + 1L)
                if isLowSurrogateExact c1 then
                    0x10000L + ((c0 - 0xD800L) <<< 10) + (c1 - 0xDC00L)
                else c0
            else c0

        and isRegionalIndicator (cp: int64) = cp >= 0x1F1E6L && cp <= 0x1F1FFL

        and isGraphemeExtend (cp: int64) =
            (cp >= 0x0300L && cp <= 0x036FL)
            || (cp >= 0x1AB0L && cp <= 0x1AFFL)
            || (cp >= 0x1DC0L && cp <= 0x1DFFL)
            || (cp >= 0x20D0L && cp <= 0x20FFL)
            || (cp >= 0xFE00L && cp <= 0xFE0FL)
            || (cp >= 0xFE20L && cp <= 0xFE2FL)
            || (cp >= 0x1F3FBL && cp <= 0x1F3FFL)
            || (cp >= 0xE0100L && cp <= 0xE01EFL)
            || cp = 0x200CL

        and graphemeEnd (text: JsHeap.Value) (start: int64) (len: int64) =
            if start >= len then len
            else
                let c0 = JsHeap.stringCharCodeAt text start
                if c0 = 13L && start + 1L < len && JsHeap.stringCharCodeAt text (start + 1L) = 10L then
                    start + 2L
                else
                    let mutable endPos = nextCodePointEnd text start len
                    let mutable riCount = if isRegionalIndicator (codePointAt text start len) then 1L else 0L
                    let mutable extending = true
                    while endPos < len && extending do
                        let cp = codePointAt text endPos len
                        if cp = 0x200DL then
                            endPos <- nextCodePointEnd text endPos len
                            if endPos < len then
                                endPos <- nextCodePointEnd text endPos len
                        elif isRegionalIndicator cp && riCount = 1L then
                            endPos <- nextCodePointEnd text endPos len
                            riCount <- 2L
                        elif isGraphemeExtend cp then
                            endPos <- nextCodePointEnd text endPos len
                        else
                            extending <- false
                    endPos

        and isWordCoreChar (cp: int64) =
            isAsciiAlpha cp
            || isAsciiDigit cp
            || (cp >= 0x00C0L && cp <= 0x02BFL && cp <> 0x00D7L && cp <> 0x00F7L)
            || (cp >= 0x0370L && cp <= 0x1FFFL)
            || (cp >= 0x3040L && cp <= 0x30FFL)
            || (cp >= 0x3400L && cp <= 0x9FFFL)
            || (cp >= 0xAC00L && cp <= 0xD7AFL)

        and isHorizontalSpace (cp: int64) =
            cp = 32L || cp = 9L || cp = 0x00A0L || cp = 0x3000L

        and isWordJoiner (cp: int64) =
            cp = 39L || cp = 0x2019L || cp = 46L || cp = 95L

        and wordEnd (text: JsHeap.Value) (start: int64) (len: int64) =
            let firstEnd = graphemeEnd text start len
            let cp0 = codePointAt text start len
            if isWordCoreChar cp0 || (cp0 = 95L && firstEnd < len && isWordCoreChar (codePointAt text firstEnd len)) then
                let mutable endPos = firstEnd
                let mutable cont = true
                while cont && endPos < len do
                    let nextCp = codePointAt text endPos len
                    if isWordCoreChar nextCp then
                        endPos <- graphemeEnd text endPos len
                    elif isWordJoiner nextCp then
                        let afterJ = nextCodePointEnd text endPos len
                        if afterJ < len && (isWordCoreChar (codePointAt text afterJ len) || (nextCp = 95L && codePointAt text afterJ len = 95L)) then
                            endPos <- graphemeEnd text afterJ len
                        else
                            cont <- false
                    else
                        cont <- false
                endPos
            elif isHorizontalSpace cp0 then
                let mutable endPos = firstEnd
                while endPos < len && isHorizontalSpace (codePointAt text endPos len) do
                    endPos <- graphemeEnd text endPos len
                endPos
            else
                firstEnd

        and isWordLikeSegment (text: JsHeap.Value) (segStart: int64) (segEnd: int64) =
            let mutable pos = segStart
            let mutable found = false
            while pos < segEnd && not found do
                if isWordCoreChar (codePointAt text pos segEnd) then
                    found <- true
                pos <- nextCodePointEnd text pos segEnd
            found

        and isSentenceTerm (cp: int64) =
            cp = 46L || cp = 33L || cp = 63L || cp = 0x3002L || cp = 0xFF01L || cp = 0xFF1FL

        and isSentenceCloser (cp: int64) =
            cp = 34L || cp = 39L || cp = 41L || cp = 93L || cp = 0x201DL || cp = 0x2019L || cp = 0x00BBL

        and sentenceEnd (text: JsHeap.Value) (start: int64) (len: int64) =
            let mutable endPos = start
            let mutable doneSeg = false
            while endPos < len && not doneSeg do
                let cp = codePointAt text endPos len
                let stepEnd = graphemeEnd text endPos len
                endPos <- stepEnd
                if cp = 10L || cp = 13L then
                    doneSeg <- true
                elif isSentenceTerm cp then
                    let isDecimal =
                        cp = 46L
                        && endPos < len
                        && isAsciiDigit (JsHeap.stringCharCodeAt text endPos)
                        && stepEnd - 2L >= start
                        && isAsciiDigit (JsHeap.stringCharCodeAt text (stepEnd - 2L))
                    if not isDecimal then
                        while endPos < len && isSentenceTerm (codePointAt text endPos len) do
                            endPos <- graphemeEnd text endPos len
                        while endPos < len && isSentenceCloser (codePointAt text endPos len) do
                            endPos <- graphemeEnd text endPos len
                        while endPos < len && isHorizontalSpace (codePointAt text endPos len) do
                            endPos <- graphemeEnd text endPos len
                        doneSeg <- true
            endPos

        and segmentEnd (granularity: JsHeap.Value) (text: JsHeap.Value) (start: int64) (len: int64) =
            if sameString granularity (JsHeap.stringLiteral "word") then
                wordEnd text start len
            elif sameString granularity (JsHeap.stringLiteral "sentence") then
                sentenceEnd text start len
            else
                graphemeEnd text start len

        and createSegmentData (granularity: JsHeap.Value) (text: JsHeap.Value) (segStart: int64) (segEnd: int64) =
            let seg = JsHeap.stringSlice text segStart (segEnd - segStart)
            let data =
                JsObjectDef.defineDefault<SegmentDataBrand> [
                    JsObjectDef.data (JsHeap.nameLiteral "segment") seg
                    JsObjectDef.data (JsHeap.nameLiteral "index") (JsHeap.int segStart)
                    JsObjectDef.data (JsHeap.nameLiteral "input") text
                ]
                |> JsObjectDef.value
            if sameString granularity (JsHeap.stringLiteral "word") then
                let wordLike = isWordLikeSegment text segStart segEnd
                JsHeap.defineOwnData data (JsHeap.nameLiteral "isWordLike") (JsHeap.bool wordLike) |> ignore
            data

        and segmenterConstructor (thisArg: JsHeap.Value) (locales: JsHeap.Value) (options: JsHeap.Value) =
            requireOptionsObject options
            let granularity =
                if usable options then
                    let gRaw = JsHeap.get options (JsHeap.nameLiteral "granularity")
                    if usable gRaw then
                        let g = JsHeap.toString gRaw
                        if not (sameString g (JsHeap.stringLiteral "grapheme")
                                || sameString g (JsHeap.stringLiteral "word")
                                || sameString g (JsHeap.stringLiteral "sentence")) then
                            throwIntlError (JsHeap.nameLiteral "RangeError") (JsHeap.concat (JsHeap.stringLiteral "Invalid granularity: ") g) |> ignore
                        g
                    else JsHeap.stringLiteral "grapheme"
                else JsHeap.stringLiteral "grapheme"
            let target = constructorTarget thisArg (JsHeap.nameLiteral "Segmenter")
            storeLocale target locales |> ignore
            JsHeap.set target (JsHeap.nameLiteral "__granularity") granularity |> ignore
            target

        and requireSegmenterThis (thisArg: JsHeap.Value) =
            if not (isObjectLike thisArg) || not (usable (JsHeap.get thisArg (JsHeap.nameLiteral "__granularity"))) then
                throwIntlError (JsHeap.nameLiteral "TypeError") (JsHeap.stringLiteral "Method Intl.Segmenter.prototype called on incompatible receiver") |> ignore

        and segmenterResolvedOptions (thisArg: JsHeap.Value) =
            requireSegmenterThis thisArg
            JsObjectDef.defineDefault<SegmenterOptionsBrand> [
                JsObjectDef.data (JsHeap.nameLiteral "locale") (storedLocale thisArg)
                JsObjectDef.data (JsHeap.nameLiteral "granularity") (JsHeap.get thisArg (JsHeap.nameLiteral "__granularity"))
            ]
            |> JsObjectDef.value

        and segmenterSegment (thisArg: JsHeap.Value) (input: JsHeap.Value) =
            requireSegmenterThis thisArg
            let text = JsHeap.toString input
            let granularity = JsHeap.get thisArg (JsHeap.nameLiteral "__granularity")
            let segProto = JsHeap.hiddenGet (prototypeFor (JsHeap.nameLiteral "Segmenter")) 230L
            let segments = JsHeap.newObjectWithPrototype segProto
            JsHeap.set segments (JsHeap.nameLiteral "__input") text |> ignore
            JsHeap.set segments (JsHeap.nameLiteral "__granularity") granularity |> ignore
            segments

        and segmentsContaining (thisArg: JsHeap.Value) (indexArg: JsHeap.Value) =
            if not (isObjectLike thisArg) || not (usable (JsHeap.get thisArg (JsHeap.nameLiteral "__input"))) then
                throwIntlError (JsHeap.nameLiteral "TypeError") (JsHeap.stringLiteral "Method Segments.prototype.containing called on incompatible receiver") |> ignore
            let text = JsHeap.get thisArg (JsHeap.nameLiteral "__input")
            let granularity = JsHeap.get thisArg (JsHeap.nameLiteral "__granularity")
            let len = JsHeap.stringLength text
            let bits = JsHeap.float64Bits indexArg
            let pos =
                if (bits &&& 0x7FF0000000000000L) = 0x7FF0000000000000L then
                    if (bits &&& 0x000FFFFFFFFFFFFFL) <> 0L then 0L else -1L
                else
                    Float.toInt bits
            if pos < 0L || pos >= len then
                JsHeap.undefined()
            else
                let mutable segStart = 0L
                let mutable segEnd = segmentEnd granularity text 0L len
                while segEnd <= pos && segEnd < len do
                    segStart <- segEnd
                    segEnd <- segmentEnd granularity text segStart len
                createSegmentData granularity text segStart segEnd

        and segmentsIterator (thisArg: JsHeap.Value) =
            if not (isObjectLike thisArg) || not (usable (JsHeap.get thisArg (JsHeap.nameLiteral "__input"))) then
                throwIntlError (JsHeap.nameLiteral "TypeError") (JsHeap.stringLiteral "Method Segments.prototype[Symbol.iterator] called on incompatible receiver") |> ignore
            let iterProto = JsHeap.hiddenGet (prototypeFor (JsHeap.nameLiteral "Segmenter")) 231L
            let iter = JsHeap.newObjectWithPrototype iterProto
            JsHeap.set iter (JsHeap.nameLiteral "__input") (JsHeap.get thisArg (JsHeap.nameLiteral "__input")) |> ignore
            JsHeap.set iter (JsHeap.nameLiteral "__granularity") (JsHeap.get thisArg (JsHeap.nameLiteral "__granularity")) |> ignore
            JsHeap.set iter (JsHeap.nameLiteral "__index") (JsHeap.int 0L) |> ignore
            iter

        and segmentIteratorNext (thisArg: JsHeap.Value) =
            if not (isObjectLike thisArg) || not (usable (JsHeap.get thisArg (JsHeap.nameLiteral "__input"))) then
                throwIntlError (JsHeap.nameLiteral "TypeError") (JsHeap.stringLiteral "Method SegmentIterator.prototype.next called on incompatible receiver") |> ignore
            let text = JsHeap.get thisArg (JsHeap.nameLiteral "__input")
            let granularity = JsHeap.get thisArg (JsHeap.nameLiteral "__granularity")
            let len = JsHeap.stringLength text
            let pos = storedInt thisArg (JsHeap.nameLiteral "__index") 0L
            let result = JsHeap.newObject()
            if pos >= len then
                JsHeap.defineOwnData result (JsHeap.nameLiteral "value") (JsHeap.undefined()) |> ignore
                JsHeap.defineOwnData result (JsHeap.nameLiteral "done") (JsHeap.bool true) |> ignore
            else
                let segEnd = segmentEnd granularity text pos len
                JsHeap.set thisArg (JsHeap.nameLiteral "__index") (JsHeap.int segEnd) |> ignore
                JsHeap.defineOwnData result (JsHeap.nameLiteral "value") (createSegmentData granularity text pos segEnd) |> ignore
                JsHeap.defineOwnData result (JsHeap.nameLiteral "done") (JsHeap.bool false) |> ignore
            result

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
            |> JsClass.defineNamedClassMethod
                (JsHeap.nameLiteral "formatToParts")
                (JsHeap.nameLiteral "Intl.DateTimeFormat.prototype.formatToParts")
                dateTimeFormatFormatToParts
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
                (JsHeap.nameLiteral "formatToParts")
                (JsHeap.nameLiteral "Intl.NumberFormat.prototype.formatToParts")
                numberFormatFormatToParts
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
            |> JsClass.defineNamedClassMethod
                (JsHeap.nameLiteral "formatToParts")
                (JsHeap.nameLiteral "Intl.ListFormat.prototype.formatToParts")
                listFormatFormatToParts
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

        let localeClass =
            JsClass.defineNamedClass<LocaleBrand, _>
                (JsHeap.nameLiteral "Locale")
                (JsHeap.nameLiteral "Intl.Locale")
                localeConstructor
                (objectPrototype())
            |> JsClass.defineNamedClassMethod
                (JsHeap.nameLiteral "maximize")
                (JsHeap.nameLiteral "Intl.Locale.prototype.maximize")
                localeMaximize
            |> JsClass.defineNamedClassMethod
                (JsHeap.nameLiteral "minimize")
                (JsHeap.nameLiteral "Intl.Locale.prototype.minimize")
                localeMinimize
            |> JsClass.defineNamedClassMethod
                (JsHeap.nameLiteral "toString")
                (JsHeap.nameLiteral "Intl.Locale.prototype.toString")
                localeToString
            |> JsClass.defineNamedClassMethod
                (JsHeap.nameLiteral "getCalendars")
                (JsHeap.nameLiteral "Intl.Locale.prototype.getCalendars")
                localeGetCalendars
            |> JsClass.defineNamedClassMethod
                (JsHeap.nameLiteral "getCollations")
                (JsHeap.nameLiteral "Intl.Locale.prototype.getCollations")
                localeGetCollations
            |> JsClass.defineNamedClassMethod
                (JsHeap.nameLiteral "getHourCycles")
                (JsHeap.nameLiteral "Intl.Locale.prototype.getHourCycles")
                localeGetHourCycles
            |> JsClass.defineNamedClassMethod
                (JsHeap.nameLiteral "getNumberingSystems")
                (JsHeap.nameLiteral "Intl.Locale.prototype.getNumberingSystems")
                localeGetNumberingSystems
            |> JsClass.defineNamedClassMethod
                (JsHeap.nameLiteral "getTimeZones")
                (JsHeap.nameLiteral "Intl.Locale.prototype.getTimeZones")
                localeGetTimeZones
            |> JsClass.defineNamedClassMethod
                (JsHeap.nameLiteral "getWeekInfo")
                (JsHeap.nameLiteral "Intl.Locale.prototype.getWeekInfo")
                localeGetWeekInfo

        JsObjectDef.ofPrototype (JsClass.classPrototype localeClass)
        |> JsObjectDef.defineProperty (JsHeap.nameLiteral "@@3") (JsHeap.stringLiteral "Intl.Locale") false false true
        |> JsObjectDef.defineGetter (JsHeap.nameLiteral "baseName")
            (JsHeap.functionValue localeGetBaseName (JsHeap.nameLiteral "get baseName")) false true
        |> JsObjectDef.defineGetter (JsHeap.nameLiteral "language")
            (JsHeap.functionValue localeGetLanguage (JsHeap.nameLiteral "get language")) false true
        |> JsObjectDef.defineGetter (JsHeap.nameLiteral "script")
            (JsHeap.functionValue localeGetScript (JsHeap.nameLiteral "get script")) false true
        |> JsObjectDef.defineGetter (JsHeap.nameLiteral "region")
            (JsHeap.functionValue localeGetRegion (JsHeap.nameLiteral "get region")) false true
        |> JsObjectDef.defineGetter (JsHeap.nameLiteral "calendar")
            (JsHeap.functionValue localeGetCalendar (JsHeap.nameLiteral "get calendar")) false true
        |> JsObjectDef.defineGetter (JsHeap.nameLiteral "caseFirst")
            (JsHeap.functionValue localeGetCaseFirst (JsHeap.nameLiteral "get caseFirst")) false true
        |> JsObjectDef.defineGetter (JsHeap.nameLiteral "collation")
            (JsHeap.functionValue localeGetCollation (JsHeap.nameLiteral "get collation")) false true
        |> JsObjectDef.defineGetter (JsHeap.nameLiteral "hourCycle")
            (JsHeap.functionValue localeGetHourCycle (JsHeap.nameLiteral "get hourCycle")) false true
        |> JsObjectDef.defineGetter (JsHeap.nameLiteral "numberingSystem")
            (JsHeap.functionValue localeGetNumberingSystem (JsHeap.nameLiteral "get numberingSystem")) false true
        |> JsObjectDef.defineGetter (JsHeap.nameLiteral "numeric")
            (JsHeap.functionValue localeGetNumeric (JsHeap.nameLiteral "get numeric")) false true
        |> JsObjectDef.value
        |> ignore

        let segmenterClass =
            JsClass.defineNamedClass<SegmenterBrand, _>
                (JsHeap.nameLiteral "Segmenter")
                (JsHeap.nameLiteral "Intl.Segmenter")
                segmenterConstructor
                (objectPrototype())
            |> JsClass.defineNamedClassMethod
                (JsHeap.nameLiteral "segment")
                (JsHeap.nameLiteral "Intl.Segmenter.prototype.segment")
                segmenterSegment
            |> JsClass.defineNamedClassMethod
                (JsHeap.nameLiteral "resolvedOptions")
                (JsHeap.nameLiteral "Intl.Segmenter.prototype.resolvedOptions")
                segmenterResolvedOptions
            |> JsClass.defineNamedStaticMethod
                (JsHeap.nameLiteral "supportedLocalesOf")
                (JsHeap.nameLiteral "Intl.Segmenter.supportedLocalesOf")
                supportedLocalesOf

        let segmentsProto =
            JsObjectDef.createDefault<SegmentsBrand>()
            |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "containing") (JsHeap.nameLiteral "Segments.prototype.containing") segmentsContaining
            |> JsObjectDef.defineProperty (JsHeap.nameLiteral "@@1")
                (JsHeap.functionValue segmentsIterator (JsHeap.nameLiteral "[Symbol.iterator]")) true false true
            |> JsObjectDef.value

        let segmentIteratorProto =
            JsObjectDef.create<SegmentIteratorBrand>(ensureIteratorPrototype())
            |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "next") (JsHeap.nameLiteral "SegmentIterator.prototype.next") segmentIteratorNext
            |> JsObjectDef.defineProperty (JsHeap.nameLiteral "@@3") (JsHeap.stringLiteral "Segmenter String Iterator") false false true
            |> JsObjectDef.value

        let segmenterProtoVal = JsClass.prototypeValue (JsClass.classPrototype segmenterClass)
        JsObjectDef.ofValue<SegmenterBrand> segmenterProtoVal
        |> JsObjectDef.defineProperty (JsHeap.nameLiteral "@@3") (JsHeap.stringLiteral "Intl.Segmenter") false false true
        |> JsObjectDef.value
        |> ignore
        JsHeap.hiddenSet segmenterProtoVal 230L segmentsProto |> ignore
        JsHeap.hiddenSet segmenterProtoVal 231L segmentIteratorProto |> ignore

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
                JsObjectDef.data (JsHeap.nameLiteral "Locale") (JsClass.classConstructor localeClass)
                JsObjectDef.data (JsHeap.nameLiteral "Segmenter") (JsClass.classConstructor segmenterClass)
                JsObjectDef.namedMethod (JsHeap.nameLiteral "supportedValuesOf") (JsHeap.nameLiteral "Intl.supportedValuesOf") intlSupportedValuesOf
                JsObjectDef.property (JsHeap.nameLiteral "@@3") (JsHeap.stringLiteral "Intl") false false true
            ]
            |> JsObjectDef.value

        publish (JsHeap.nameLiteral "Intl") intl |> ignore
        JsHeap.undefined()
    @>
