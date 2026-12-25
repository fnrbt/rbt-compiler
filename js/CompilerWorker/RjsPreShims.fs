// ============================================================================
// Pure zero-reflection pre-shims needed before JsHeap.fs / Parser.fs / JsIR.fs
// in Js.CompilerWorker (RJS_COMPILER_WORKER).
// ============================================================================

namespace Js.QuoteLang

open System

module QuoteLang =
    [<AttributeUsage(AttributeTargets.Method, Inherited = false)>]
    type QuoteBuiltinAttribute() = inherit Attribute()

    [<AttributeUsage(AttributeTargets.Parameter, Inherited = false)>]
    type JsCallableAttribute() = inherit Attribute()

module LangIntrinsicsRuntime =
    // Exact mirror of js/QuoteRuntime/LangIntrinsicsRuntime.fs constants.
    module Slot =
        let classInherit = 46L
        let classDefineMembers = 47L
        let defineAccessor = 48L
        let defineData = 49L
        let templateObject = 50L
        let arrayRest = 51L
        let arrayAppend = 52L
        let classCallError = 53L
        let derivedConstructorCheck = 54L
        let referenceErrorPrototype = 55L

    module PrivateSlot =
        let value = 0x2000000000000L
        let accessor = 0x3000000000000L
        let methodMark = 0x4000000000000L

    module MemberKind =
        let method_ = 0
        let staticMethod = 1
        let accessor = 2
        let staticAccessor = 3
        let classDefinition = 4
        let nameFromKey = 8
        let groupSize = 4

namespace Js.Runtime

open System
open System.Globalization
open System.Text

module NumberFormat =
    /// Pure managed ECMAScript Number::toString (used by Parser for numeric literal keys).
    let toJsString (value: float) : string =
        if Double.IsNaN value then "NaN"
        elif Double.IsPositiveInfinity value then "Infinity"
        elif Double.IsNegativeInfinity value then "-Infinity"
        elif value = 0.0 then "0"
        else
            let neg = value < 0.0
            let mag = if neg then -value else value
            // Use .NET shortest round-trip ("R") digits (exact Ryu shortest in .NET 10)
            let raw = mag.ToString("R", CultureInfo.InvariantCulture)
            let reIdx = raw.IndexOfAny([| 'e'; 'E' |])
            let rawMant, rawExp =
                if reIdx >= 0 then
                    raw.Substring(0, reIdx), Int32.Parse(raw.Substring(reIdx + 1), CultureInfo.InvariantCulture)
                else
                    raw, 0
            // Strip decimal point and leading/trailing zeros to get significant digits + n (where value = 0.digits * 10^n)
            let sbDigits = StringBuilder(rawMant.Length)
            let mutable dotPos = -1
            for i = 0 to rawMant.Length - 1 do
                let c = rawMant.[i]
                if c = '.' then dotPos <- i
                else sbDigits.Append(c) |> ignore
            let mutable firstNonZero = 0
            while firstNonZero < sbDigits.Length && sbDigits.[firstNonZero] = '0' do
                firstNonZero <- firstNonZero + 1
            let mutable lastNonZero = sbDigits.Length - 1
            while lastNonZero >= firstNonZero && sbDigits.[lastNonZero] = '0' do
                lastNonZero <- lastNonZero - 1
            if firstNonZero > lastNonZero then "0"
            else
                let sigDigits = sbDigits.ToString(firstNonZero, lastNonZero - firstNonZero + 1)
                let k = sigDigits.Length
                let intDigitsBeforeDot = if dotPos >= 0 then dotPos else rawMant.Length
                let n = intDigitsBeforeDot - firstNonZero + rawExp
                let out = StringBuilder(k + 8)
                if neg then out.Append('-') |> ignore
                if k <= n && n <= 21 then
                    out.Append(sigDigits) |> ignore
                    out.Append('0', n - k) |> ignore
                elif 0 < n && n <= 21 then
                    out.Append(sigDigits, 0, n) |> ignore
                    out.Append('.') |> ignore
                    out.Append(sigDigits, n, k - n) |> ignore
                elif -6 < n && n <= 0 then
                    out.Append("0.") |> ignore
                    out.Append('0', -n) |> ignore
                    out.Append(sigDigits) |> ignore
                else
                    if k = 1 then
                        out.Append(sigDigits) |> ignore
                    else
                        out.Append(sigDigits.[0]) |> ignore
                        out.Append('.') |> ignore
                        out.Append(sigDigits, 1, k - 1) |> ignore
                    out.Append('e') |> ignore
                    let e = n - 1
                    if e >= 0 then out.Append('+') |> ignore
                    out.Append(e.ToString(CultureInfo.InvariantCulture)) |> ignore
                out.ToString()
