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
type SupportedLocalesBrand = SupportedLocalesBrand
type PluralRulesBrand = PluralRulesBrand
type PluralRulesOptionsBrand = PluralRulesOptionsBrand
type ListFormatBrand = ListFormatBrand
type RelativeTimeFormatBrand = RelativeTimeFormatBrand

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

        and dateTimeFormatConstructor (thisArg: JsHeap.Value) (locales: JsHeap.Value) (_options: JsHeap.Value) =
            constructorTarget thisArg (JsHeap.nameLiteral "DateTimeFormat")
            |> fun target -> storeLocale target locales

        and dateTimeFormatResolvedOptions (thisArg: JsHeap.Value) =
            JsObjectDef.defineDefault<DateTimeFormatOptionsBrand> [
                JsObjectDef.data (JsHeap.nameLiteral "locale") (storedLocale thisArg)
                JsObjectDef.data (JsHeap.nameLiteral "calendar") (JsHeap.stringLiteral "gregory")
                JsObjectDef.data (JsHeap.nameLiteral "numberingSystem") (JsHeap.stringLiteral "latn")
                JsObjectDef.data (JsHeap.nameLiteral "timeZone") (JsHeap.stringLiteral "UTC")
            ]
            |> JsObjectDef.value

        and dateTimeFormatFormat (_thisArg: JsHeap.Value) (value: JsHeap.Value) =
            JsHeap.toString value

        and numberFormatConstructor (thisArg: JsHeap.Value) (locales: JsHeap.Value) (options: JsHeap.Value) =
            let target = constructorTarget thisArg (JsHeap.nameLiteral "NumberFormat")
            storeLocale target locales |> ignore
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
                        if raw < 0L then 0L elif raw > 3L then 3L else raw
                    else fallback
                else fallback
            let minFraction = fractionOption (JsHeap.nameLiteral "minimumFractionDigits") 0L
            let maxFraction =
                let m = fractionOption (JsHeap.nameLiteral "maximumFractionDigits") 3L
                if m < minFraction then minFraction else m
            JsHeap.set target (JsHeap.nameLiteral "__minimumFractionDigits") (JsHeap.int minFraction) |> ignore
            JsHeap.set target (JsHeap.nameLiteral "__maximumFractionDigits") (JsHeap.int maxFraction) |> ignore
            let grouping =
                if usable options then
                    let value = JsHeap.get options (JsHeap.nameLiteral "useGrouping")
                    not (JsHeap.kind value = JsHeap.ValueKind.false_)
                else true
            JsHeap.set target (JsHeap.nameLiteral "__useGrouping") (JsHeap.bool grouping) |> ignore
            target

        and storedInt (thisArg: JsHeap.Value) (name: JsHeap.Name) (fallback: int64) =
            let value = JsHeap.get thisArg name
            if usable value then Float.toInt (JsHeap.float64Bits value) else fallback

        and isTrue (value: JsHeap.Value) = JsHeap.kind value = JsHeap.ValueKind.true_

        and sameString (left: JsHeap.Value) (right: JsHeap.Value) = isTrue (JsHeap.strictEquals left right)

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
            if not (isPlainDecimal plain) || Float.cmp absBits (Float.fromInt 1000000000000L) > 0 then plain
            else
                let maxFraction = storedInt thisArg (JsHeap.nameLiteral "__maximumFractionDigits") 3L
                let minFraction = storedInt thisArg (JsHeap.nameLiteral "__minimumFractionDigits") 0L
                let scale = if maxFraction = 0L then 1L elif maxFraction = 1L then 10L elif maxFraction = 2L then 100L else 1000L
                let half = Float.div (Float.fromInt 1L) (Float.fromInt 2L)
                let scaled = Float.toInt (Float.add (Float.mul absBits (Float.fromInt scale)) half)
                let integerPart = scaled / scale
                let fraction = scaled % scale
                let digits = padInteger (JsHeap.toString (JsHeap.int integerPart)) (minimumIntegerDigits thisArg)
                let grouped =
                    if isTrue (JsHeap.get thisArg (JsHeap.nameLiteral "__useGrouping")) then groupDigits digits else digits
                // The fraction's digits, zero-padded to maxFraction, then trailing zeros dropped
                // down to minFraction.
                let mutable fractionText =
                    if maxFraction = 0L then JsHeap.stringLiteral ""
                    else padInteger (JsHeap.toString (JsHeap.int fraction)) maxFraction
                let mutable keep = maxFraction
                while keep > minFraction && sameString (JsHeap.stringSlice fractionText (keep - 1L) 1L) (JsHeap.stringLiteral "0") do
                    keep <- keep - 1L
                fractionText <- JsHeap.stringSlice fractionText 0L keep
                let body =
                    if keep = 0L then grouped
                    else JsHeap.concat (JsHeap.concat grouped (JsHeap.stringLiteral ".")) fractionText
                if negative then JsHeap.concat (JsHeap.stringLiteral "-") body
                else body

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
            target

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
            pluralCategory (pluralRulesIsOrdinal thisArg) value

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
                JsObjectDef.data (JsHeap.nameLiteral "minimumFractionDigits") (JsHeap.int 0L)
                JsObjectDef.data (JsHeap.nameLiteral "maximumFractionDigits") (JsHeap.int 3L)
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
            JsObjectDef.defineDefault<NumberFormatOptionsBrand> [
                JsObjectDef.data (JsHeap.nameLiteral "locale") (storedLocale thisArg)
                JsObjectDef.data (JsHeap.nameLiteral "numberingSystem") (JsHeap.stringLiteral "latn")
                JsObjectDef.data (JsHeap.nameLiteral "style") (JsHeap.stringLiteral "decimal")
                JsObjectDef.data (JsHeap.nameLiteral "minimumIntegerDigits") (JsHeap.int (minimumIntegerDigits thisArg))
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

        let intl =
            JsObjectDef.defineDefault<IntlBrand> [
                JsObjectDef.data (JsHeap.nameLiteral "DateTimeFormat") (JsClass.classConstructor dateTimeFormatClass)
                JsObjectDef.data (JsHeap.nameLiteral "NumberFormat") (JsClass.classConstructor numberFormatClass)
                JsObjectDef.data (JsHeap.nameLiteral "PluralRules") (JsClass.classConstructor pluralRulesClass)
                JsObjectDef.data (JsHeap.nameLiteral "ListFormat") (JsClass.classConstructor listFormatClass)
                JsObjectDef.data (JsHeap.nameLiteral "RelativeTimeFormat") (JsClass.classConstructor relativeTimeFormatClass)
            ]
            |> JsObjectDef.value

        publish (JsHeap.nameLiteral "Intl") intl |> ignore
        JsHeap.undefined()
    @>
