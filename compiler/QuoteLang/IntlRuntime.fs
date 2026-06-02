/// Minimal JIT-owned Intl surface for browser code.
///
/// This intentionally starts with the pieces common page code expects during
/// bootstrap: DateTimeFormat.resolvedOptions(), NumberFormat.format(), and
/// supportedLocalesOf(). Formatting is simple but deterministic and keeps the
/// object graph on the JS heap.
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
            target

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

        and numberFormatFormat (thisArg: JsHeap.Value) (value: JsHeap.Value) =
            let n = Float.toInt (JsHeap.float64Bits value)
            let absN = if n < 0L then -n else n
            let digits = padInteger (JsHeap.toString (JsHeap.int absN)) (minimumIntegerDigits thisArg)
            if n < 0L then JsHeap.concat (JsHeap.stringLiteral "-") digits else digits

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

        let intl =
            JsObjectDef.defineDefault<IntlBrand> [
                JsObjectDef.data (JsHeap.nameLiteral "DateTimeFormat") (JsClass.classConstructor dateTimeFormatClass)
                JsObjectDef.data (JsHeap.nameLiteral "NumberFormat") (JsClass.classConstructor numberFormatClass)
            ]
            |> JsObjectDef.value

        publish (JsHeap.nameLiteral "Intl") intl |> ignore
        JsHeap.undefined()
    @>
