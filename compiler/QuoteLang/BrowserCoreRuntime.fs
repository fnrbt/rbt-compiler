/// GC-mode QuoteLang core browser globals.
///
/// This module owns values that require JS heap allocation so full browser mode
/// keeps the JS-visible core surface on the JIT side.
module Js.QuoteLang.BrowserCoreRuntime

open Microsoft.FSharp.Quotations
module Float = Js.QuoteLang.Float
module JsArgs = Js.QuoteLang.JsArgs
module JsHeap = Js.QuoteLang.JsHeap

let coreGlobalsQuotation : Expr<JsHeap.Value> =
    <@
        let rec usable (value: JsHeap.Value) =
            not (isUndefinedOrNull value)

        and isUndefinedOrNull (value: JsHeap.Value) =
            let kind = JsHeap.kind value
            kind = JsHeap.ValueKind.undefined || kind = JsHeap.ValueKind.null_

        and truthy (value: JsHeap.Value) =
            if isUndefinedOrNull value || value = JsHeap.bool false then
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

        and define (obj: JsHeap.Value) (name: JsHeap.Name) (value: JsHeap.Value) =
            JsHeap.set obj name value |> ignore
            JsHeap.defineOwnData obj name value |> ignore
            value

        /// A constant of a built-in (Number.MAX_VALUE, Math.PI): not writable, not
        /// enumerable, not configurable. `key` is the same name as a string value.
        and defineConstant (obj: JsHeap.Value) (name: JsHeap.Name) (key: JsHeap.Value) (value: JsHeap.Value) =
            JsHeap.defineOwnData obj name value |> ignore
            JsHeap.setOwnPropertyFlagsByValue obj key 0L |> ignore
            value

        and publish (name: JsHeap.Name) (value: JsHeap.Value) =
            let globalObj = JsHeap.globalThis()
            JsHeap.setGlobal name value |> ignore
            define globalObj name value |> ignore
            value

        and stringConstructor (_thisArg: JsHeap.Value) (_value: JsHeap.Value) =
            let args = JsArgs.current()
            if JsArgs.count args = 0L then
                JsHeap.stringLiteral ""
            else
                JsHeap.toString (JsArgs.at args 0L)

        and numberConstructor (_thisArg: JsHeap.Value) (_value: JsHeap.Value) =
            let args = JsArgs.current()
            if JsArgs.count args = 0L then
                JsHeap.int 0L
            else
                let value = JsArgs.at args 0L
                JsHeap.numberFromFloat64Bits (JsHeap.float64Bits value)

        and booleanConstructor (_thisArg: JsHeap.Value) (value: JsHeap.Value) =
            JsHeap.bool (truthy value)

        and objectGetOwnPropertyDescriptor (thisArg: JsHeap.Value) (target: JsHeap.Value) (key: JsHeap.Value) =
            if key = JsHeap.undefined() then
                JsHeap.getOwnPropertyDescriptor thisArg target
            else
                JsHeap.getOwnPropertyDescriptor target key

        and objectGetOwnPropertyNames (_thisArg: JsHeap.Value) (target: JsHeap.Value) =
            JsHeap.ownStringKeys target

        and arrayJoin (_thisArg: JsHeap.Value) (separator: JsHeap.Value) =
            let sep =
                if separator = JsHeap.undefined() then
                    JsHeap.stringLiteral ","
                else
                    JsHeap.toString separator
            let len = JsHeap.arrayLength _thisArg
            let mutable out = JsHeap.stringLiteral ""
            let mutable i = 0L
            while i < len do
                if i > 0L then
                    out <- JsHeap.concat out sep
                let item = JsHeap.arrayGet _thisArg i
                if not (isUndefinedOrNull item) then
                    out <- JsHeap.concat out (JsHeap.toString item)
                i <- i + 1L
            out

        and stringFromCharCode (_thisArg: JsHeap.Value) =
            let args = JsArgs.current()
            let argc = JsArgs.count args
            let expMask = 9218868437227405312L
            let mutable out = JsHeap.stringLiteral ""
            let mutable i = 0L
            while i < argc do
                let bits = JsHeap.float64Bits (JsArgs.at args i)
                let code =
                    if (bits &&& expMask) = expMask then
                        0L
                    else
                        (Float.toInt bits) &&& 65535L
                out <- JsHeap.concat out (JsHeap.stringFromCodeUnit code)
                i <- i + 1L
            out

        let oldStringCtor = JsHeap.get (JsHeap.globalThis()) (JsHeap.nameLiteral "String")
        let stringFn = JsHeap.functionValue stringConstructor (JsHeap.nameLiteral "String")
        if usable oldStringCtor then
            let stringProto = JsHeap.get oldStringCtor (JsHeap.nameLiteral "prototype")
            if usable stringProto then
                define stringFn (JsHeap.nameLiteral "prototype") stringProto |> ignore
        define
            stringFn
            (JsHeap.nameLiteral "fromCharCode")
            (JsHeap.functionValue stringFromCharCode (JsHeap.nameLiteral "String.fromCharCode"))
        |> ignore
        publish (JsHeap.nameLiteral "String") stringFn |> ignore

        let oldBooleanCtor = JsHeap.get (JsHeap.globalThis()) (JsHeap.nameLiteral "Boolean")
        let booleanFn = JsHeap.functionValue booleanConstructor (JsHeap.nameLiteral "Boolean")
        if usable oldBooleanCtor then
            let booleanProto = JsHeap.get oldBooleanCtor (JsHeap.nameLiteral "prototype")
            if usable booleanProto then
                define booleanFn (JsHeap.nameLiteral "prototype") booleanProto |> ignore
        publish (JsHeap.nameLiteral "Boolean") booleanFn |> ignore

        let oldNumberCtor = JsHeap.get (JsHeap.globalThis()) (JsHeap.nameLiteral "Number")
        let numberFn = JsHeap.functionValue numberConstructor (JsHeap.nameLiteral "Number")
        if usable oldNumberCtor then
            let numberProto = JsHeap.get oldNumberCtor (JsHeap.nameLiteral "prototype")
            if usable numberProto then
                define numberFn (JsHeap.nameLiteral "prototype") numberProto |> ignore
            let numberIsNaN = JsHeap.get oldNumberCtor (JsHeap.nameLiteral "isNaN")
            if usable numberIsNaN then
                define numberFn (JsHeap.nameLiteral "isNaN") numberIsNaN |> ignore
            let numberIsFinite = JsHeap.get oldNumberCtor (JsHeap.nameLiteral "isFinite")
            if usable numberIsFinite then
                define numberFn (JsHeap.nameLiteral "isFinite") numberIsFinite |> ignore
            let numberIsInteger = JsHeap.get oldNumberCtor (JsHeap.nameLiteral "isInteger")
            if usable numberIsInteger then
                define numberFn (JsHeap.nameLiteral "isInteger") numberIsInteger |> ignore
            let numberIsSafeInteger = JsHeap.get oldNumberCtor (JsHeap.nameLiteral "isSafeInteger")
            if usable numberIsSafeInteger then
                define numberFn (JsHeap.nameLiteral "isSafeInteger") numberIsSafeInteger |> ignore
        publish (JsHeap.nameLiteral "Number") numberFn |> ignore

        let objectCtor = JsHeap.get (JsHeap.globalThis()) (JsHeap.nameLiteral "Object")
        if usable objectCtor then
            define objectCtor
                (JsHeap.nameLiteral "getOwnPropertyNames")
                (JsHeap.functionValue objectGetOwnPropertyNames (JsHeap.nameLiteral "Object.getOwnPropertyNames"))
            |> ignore

        let arrayCtor = JsHeap.get (JsHeap.globalThis()) (JsHeap.nameLiteral "Array")
        if usable arrayCtor then
            let arrayProto = JsHeap.get arrayCtor (JsHeap.nameLiteral "prototype")
            if usable arrayProto then
                define arrayProto (JsHeap.nameLiteral "join") (JsHeap.functionValue arrayJoin (JsHeap.nameLiteral "Array.prototype.join")) |> ignore

        let nan = JsHeap.numberFromFloat64Bits 9221120237041090560L
        let positiveInfinity = JsHeap.numberFromFloat64Bits 9218868437227405312L
        let negativeInfinity = JsHeap.numberFromFloat64Bits -4503599627370496L

        let numberCtor = numberFn
        if usable numberCtor then
            defineConstant numberCtor (JsHeap.nameLiteral "NaN") (JsHeap.stringLiteral "NaN") nan |> ignore
            defineConstant numberCtor (JsHeap.nameLiteral "POSITIVE_INFINITY") (JsHeap.stringLiteral "POSITIVE_INFINITY") positiveInfinity |> ignore
            defineConstant numberCtor (JsHeap.nameLiteral "NEGATIVE_INFINITY") (JsHeap.stringLiteral "NEGATIVE_INFINITY") negativeInfinity |> ignore
            defineConstant numberCtor (JsHeap.nameLiteral "MAX_VALUE") (JsHeap.stringLiteral "MAX_VALUE") (JsHeap.numberFromFloat64Bits 9218868437227405311L) |> ignore
            defineConstant numberCtor (JsHeap.nameLiteral "MIN_VALUE") (JsHeap.stringLiteral "MIN_VALUE") (JsHeap.numberFromFloat64Bits 1L) |> ignore
            defineConstant numberCtor (JsHeap.nameLiteral "MAX_SAFE_INTEGER") (JsHeap.stringLiteral "MAX_SAFE_INTEGER") (JsHeap.numberFromFloat64Bits 4845873199050653695L) |> ignore
            defineConstant numberCtor (JsHeap.nameLiteral "MIN_SAFE_INTEGER") (JsHeap.stringLiteral "MIN_SAFE_INTEGER") (JsHeap.numberFromFloat64Bits -4377498837804122113L) |> ignore
            defineConstant numberCtor (JsHeap.nameLiteral "EPSILON") (JsHeap.stringLiteral "EPSILON") (JsHeap.numberFromFloat64Bits 4372995238176751616L) |> ignore

        let mathObj = JsHeap.get (JsHeap.globalThis()) (JsHeap.nameLiteral "Math")
        if usable mathObj then
            defineConstant mathObj (JsHeap.nameLiteral "PI") (JsHeap.stringLiteral "PI") (JsHeap.numberFromFloat64Bits 4614256656552045848L) |> ignore
            defineConstant mathObj (JsHeap.nameLiteral "E") (JsHeap.stringLiteral "E") (JsHeap.numberFromFloat64Bits 4613303445314885481L) |> ignore
            defineConstant mathObj (JsHeap.nameLiteral "LN2") (JsHeap.stringLiteral "LN2") (JsHeap.numberFromFloat64Bits 4604418534313441775L) |> ignore
            defineConstant mathObj (JsHeap.nameLiteral "LN10") (JsHeap.stringLiteral "LN10") (JsHeap.numberFromFloat64Bits 4612367379483415830L) |> ignore
            defineConstant mathObj (JsHeap.nameLiteral "LOG2E") (JsHeap.stringLiteral "LOG2E") (JsHeap.numberFromFloat64Bits 4609176140021203710L) |> ignore
            defineConstant mathObj (JsHeap.nameLiteral "LOG10E") (JsHeap.stringLiteral "LOG10E") (JsHeap.numberFromFloat64Bits 4601495173785380109L) |> ignore
            defineConstant mathObj (JsHeap.nameLiteral "SQRT2") (JsHeap.stringLiteral "SQRT2") (JsHeap.numberFromFloat64Bits 4609047870845172685L) |> ignore
            defineConstant mathObj (JsHeap.nameLiteral "SQRT1_2") (JsHeap.stringLiteral "SQRT1_2") (JsHeap.numberFromFloat64Bits 4604544271217802189L) |> ignore

        publish (JsHeap.nameLiteral "NaN") nan |> ignore
        publish (JsHeap.nameLiteral "Infinity") positiveInfinity |> ignore
        JsHeap.undefined()
    @>
