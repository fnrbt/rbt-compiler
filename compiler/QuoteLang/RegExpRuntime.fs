/// GC-mode QuoteLang RegExp constructor/prototype surface.
///
/// Regex bytecode execution already lives in JIT builtins. This layer keeps the
/// JS-visible constructor, prototype methods, and accessors on the JIT side as
/// well, so managed code does not read RegExp heap layout or coerce JS values.
module Js.QuoteLang.RegExpRuntime

open Microsoft.FSharp.Quotations
module JsHeap = Js.QuoteLang.JsHeap
module JsObjectDef = Js.QuoteLang.JsObjectDef

type RegExpPrototypeBrand = RegExpPrototypeBrand
type RegExpConstructorBrand = RegExpConstructorBrand

let regexpPrototypeQuotation : Expr<JsHeap.Value> =
    <@
        let rec isUndefinedOrNull (value: JsHeap.Value) =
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

        and globalFn (name: JsHeap.Name) =
            JsHeap.get (JsHeap.globalThis()) name

        and isUndefined (value: JsHeap.Value) =
            JsHeap.kind value = JsHeap.ValueKind.undefined

        and isRegex (value: JsHeap.Value) =
            let fn = globalFn (JsHeap.nameLiteral "isRegexValue")
            truthy (JsHeap.call1 fn (JsHeap.undefined()) value)

        and regexSource (thisArg: JsHeap.Value) =
            let fn = globalFn (JsHeap.nameLiteral "regexGetSourceNative")
            let source = JsHeap.call1 fn (JsHeap.undefined()) thisArg
            if source = JsHeap.undefined() then JsHeap.stringLiteral "(?:)" else source

        and regexFlagsValue (thisArg: JsHeap.Value) =
            let fn = globalFn (JsHeap.nameLiteral "regexGetFlagsBitsNative")
            JsHeap.call1 fn (JsHeap.undefined()) thisArg

        and regexFlagsTextFromBits (flagValue: JsHeap.Value) =
            let flags = JsHeap.intValue flagValue &&& 127L
            let mutable text = JsHeap.stringLiteral ""
            if flags &&& 1L <> 0L then
                text <- JsHeap.concat text (JsHeap.stringLiteral "g")
            if flags &&& 2L <> 0L then
                text <- JsHeap.concat text (JsHeap.stringLiteral "i")
            if flags &&& 4L <> 0L then
                text <- JsHeap.concat text (JsHeap.stringLiteral "m")
            if flags &&& 8L <> 0L then
                text <- JsHeap.concat text (JsHeap.stringLiteral "s")
            text

        and regexFlagsText (thisArg: JsHeap.Value) =
            regexFlagsTextFromBits (regexFlagsValue thisArg)

        and regexCompile (source: JsHeap.Value) (flags: JsHeap.Value) =
            let fn = globalFn (JsHeap.nameLiteral "regexCompileNative")
            JsHeap.call2 fn (JsHeap.undefined()) source flags

        and regExpConstructor (_thisArg: JsHeap.Value) (pattern: JsHeap.Value) (flagsArg: JsHeap.Value) =
            let flagsProvided = not (isUndefined flagsArg)
            let patternIsRegex = isRegex pattern
            let source =
                if isUndefined pattern then
                    JsHeap.stringLiteral "(?:)"
                elif patternIsRegex && not flagsProvided then
                    regexSource pattern
                else
                    JsHeap.toString pattern
            let flags =
                if flagsProvided then
                    JsHeap.toString flagsArg
                elif patternIsRegex then
                    regexFlagsText pattern
                else
                    JsHeap.stringLiteral ""
            regexCompile source flags

        and regexToString (thisArg: JsHeap.Value) =
            JsHeap.concat
                (JsHeap.concat
                    (JsHeap.concat (JsHeap.stringLiteral "/") (regexSource thisArg))
                    (JsHeap.stringLiteral "/"))
                (regexFlagsText thisArg)

        and regexTest (thisArg: JsHeap.Value) (input: JsHeap.Value) =
            let fn = globalFn (JsHeap.nameLiteral "regexTestNative")
            JsHeap.call2 fn (JsHeap.undefined()) thisArg (JsHeap.toString input)

        and regexExec (thisArg: JsHeap.Value) (input: JsHeap.Value) =
            let globalObj = JsHeap.globalThis()
            let str = JsHeap.toString input
            let isGlobalFn = JsHeap.get globalObj (JsHeap.nameLiteral "regexIsGlobalNative")
            let getLastIndexFn = JsHeap.get globalObj (JsHeap.nameLiteral "regexGetLastIndexNative")
            let setLastIndexFn = JsHeap.get globalObj (JsHeap.nameLiteral "regexSetLastIndexNative")
            let execFn = JsHeap.get globalObj (JsHeap.nameLiteral "regexExecFromNative")
            let isGlobal = JsHeap.call1 isGlobalFn (JsHeap.undefined()) thisArg
            let start =
                if truthy isGlobal then
                    JsHeap.call1 getLastIndexFn (JsHeap.undefined()) thisArg
                else
                    JsHeap.int 0L
            let result = JsHeap.call3 execFn (JsHeap.undefined()) thisArg str start
            if result = JsHeap.null_() && truthy isGlobal then
                JsHeap.call2 setLastIndexFn (JsHeap.undefined()) thisArg (JsHeap.int 0L) |> ignore
            result

        let globalObj = JsHeap.globalThis()
        let managedRegExpCtor = JsHeap.get globalObj (JsHeap.nameLiteral "RegExp")
        let regExpProto = JsHeap.get managedRegExpCtor (JsHeap.nameLiteral "prototype")
        if not (isUndefinedOrNull regExpProto) then
            let regExpCtor = JsHeap.functionValue regExpConstructor (JsHeap.nameLiteral "RegExp")
            JsObjectDef.ofValue<RegExpConstructorBrand> regExpCtor
            |> JsObjectDef.defineProperty
                (JsHeap.nameLiteral "prototype")
                regExpProto
                false
                false
                false
            |> JsObjectDef.value
            |> ignore

            JsObjectDef.ofValue<RegExpPrototypeBrand> regExpProto
            |> JsObjectDef.defineProperty
                (JsHeap.nameLiteral "constructor")
                regExpCtor
                true
                false
                true
            |> JsObjectDef.value
            |> ignore

            JsHeap.defineOwnData globalObj (JsHeap.nameLiteral "RegExp") regExpCtor |> ignore
            JsHeap.setGlobal (JsHeap.nameLiteral "RegExp") regExpCtor |> ignore

            let sourceGetter = JsHeap.functionValue regexSource (JsHeap.nameLiteral "RegExp.prototype.source.get")
            let flagsGetter = JsHeap.functionValue regexFlagsText (JsHeap.nameLiteral "RegExp.prototype.flags.get")
            JsObjectDef.ofValue<RegExpPrototypeBrand> regExpProto
            |> JsObjectDef.defineNamedMethod
                (JsHeap.nameLiteral "toString")
                (JsHeap.nameLiteral "RegExp.prototype.toString")
                regexToString
            |> JsObjectDef.defineNamedMethod
                (JsHeap.nameLiteral "test")
                (JsHeap.nameLiteral "RegExp.prototype.test")
                regexTest
            |> JsObjectDef.defineNamedMethod
                (JsHeap.nameLiteral "exec")
                (JsHeap.nameLiteral "RegExp.prototype.exec")
                regexExec
            |> JsObjectDef.defineAccessor
                (JsHeap.nameLiteral "source")
                sourceGetter
                (JsHeap.undefined())
                false
                true
            |> JsObjectDef.defineAccessor
                (JsHeap.nameLiteral "flags")
                flagsGetter
                (JsHeap.undefined())
                false
                true
            |> JsObjectDef.value
            |> ignore

        JsHeap.undefined()
    @>
