/// GC-mode QuoteLang replacements for small core prototype methods that used
/// to be installed from source snippets or managed callbacks.
module Js.QuoteLang.CorePrototypeRuntime

open Microsoft.FSharp.Quotations
module JsHeap = Js.QuoteLang.JsHeap
module JsObjectDef = Js.QuoteLang.JsObjectDef

type CorePrototypeBrand = class end

let corePrototypeMethodsQuotation : Expr<JsHeap.Value> =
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

        and objectToString (thisArg: JsHeap.Value) =
            let kind = JsHeap.kind thisArg
            if kind = JsHeap.ValueKind.undefined then
                JsHeap.stringLiteral "[object Undefined]"
            elif kind = JsHeap.ValueKind.null_ then
                JsHeap.stringLiteral "[object Null]"
            elif kind = JsHeap.ValueKind.array then
                JsHeap.stringLiteral "[object Array]"
            elif kind = JsHeap.ValueKind.function_ then
                JsHeap.stringLiteral "[object Function]"
            elif kind = JsHeap.ValueKind.string then
                JsHeap.stringLiteral "[object String]"
            elif kind = JsHeap.ValueKind.number then
                JsHeap.stringLiteral "[object Number]"
            elif kind = JsHeap.ValueKind.false_ || kind = JsHeap.ValueKind.true_ then
                JsHeap.stringLiteral "[object Boolean]"
            else
                JsHeap.stringLiteral "[object Object]"

        and booleanToString (thisArg: JsHeap.Value) =
            if truthy thisArg then
                JsHeap.stringLiteral "true"
            else
                JsHeap.stringLiteral "false"

        and booleanValueOf (thisArg: JsHeap.Value) =
            JsHeap.bool (truthy thisArg)

        and objectKeys (_thisArg: JsHeap.Value) (obj: JsHeap.Value) =
            JsHeap.ownEnumerableStringKeys obj

        and objectValues (_thisArg: JsHeap.Value) (obj: JsHeap.Value) =
            let keys = JsHeap.ownEnumerableStringKeys obj
            let len = JsHeap.arrayLength keys
            let values = JsHeap.newArray 0L
            let mutable i = 0L
            while i < len do
                let key = JsHeap.arrayGetIndex keys i
                JsHeap.arrayPush values (JsHeap.getOwnValueByKey obj key) |> ignore
                i <- i + 1L
            values

        and objectEntries (_thisArg: JsHeap.Value) (obj: JsHeap.Value) =
            let keys = JsHeap.ownEnumerableStringKeys obj
            let len = JsHeap.arrayLength keys
            let entries = JsHeap.newArray 0L
            let mutable i = 0L
            while i < len do
                let key = JsHeap.arrayGetIndex keys i
                let pair = JsHeap.newArray 0L
                JsHeap.arrayPush pair key |> ignore
                JsHeap.arrayPush pair (JsHeap.getOwnValueByKey obj key) |> ignore
                JsHeap.arrayPush entries pair |> ignore
                i <- i + 1L
            entries

        let globalObj = JsHeap.globalThis()
        let objectCtor = JsHeap.get globalObj (JsHeap.nameLiteral "Object")
        if not (isUndefinedOrNull objectCtor) then
            JsObjectDef.ofValue<CorePrototypeBrand> objectCtor
            |> JsObjectDef.defineNamedMethod
                (JsHeap.nameLiteral "keys")
                (JsHeap.nameLiteral "Object.keys")
                objectKeys
            |> JsObjectDef.defineNamedMethod
                (JsHeap.nameLiteral "values")
                (JsHeap.nameLiteral "Object.values")
                objectValues
            |> JsObjectDef.defineNamedMethod
                (JsHeap.nameLiteral "entries")
                (JsHeap.nameLiteral "Object.entries")
                objectEntries
            |> JsObjectDef.value
            |> ignore

        let objectProto = JsHeap.get objectCtor (JsHeap.nameLiteral "prototype")
        if not (isUndefinedOrNull objectProto) then
            JsObjectDef.ofValue<CorePrototypeBrand> objectProto
            |> JsObjectDef.defineNamedMethod
                (JsHeap.nameLiteral "toString")
                (JsHeap.nameLiteral "Object.prototype.toString")
                objectToString
            |> JsObjectDef.value
            |> ignore

        let booleanCtor = JsHeap.get globalObj (JsHeap.nameLiteral "Boolean")
        let booleanProto = JsHeap.get booleanCtor (JsHeap.nameLiteral "prototype")
        if not (isUndefinedOrNull booleanProto) then
            JsObjectDef.ofValue<CorePrototypeBrand> booleanProto
            |> JsObjectDef.defineNamedMethod
                (JsHeap.nameLiteral "toString")
                (JsHeap.nameLiteral "Boolean.prototype.toString")
                booleanToString
            |> JsObjectDef.defineNamedMethod
                (JsHeap.nameLiteral "valueOf")
                (JsHeap.nameLiteral "Boolean.prototype.valueOf")
                booleanValueOf
            |> JsObjectDef.value
            |> ignore

        JsHeap.undefined()
    @>
