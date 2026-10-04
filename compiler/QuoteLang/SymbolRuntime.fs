/// GC-mode QuoteLang Symbol runtime.
///
/// Symbol construction, registry state, well-known values, and prototype
/// methods are ordinary JIT-owned heap code. Managed bootstrap may still build
/// an early scaffold during transition, but the modern surface installed by
/// this module does not inspect JS value tags or heap layout from managed code.
module Js.QuoteLang.SymbolRuntime

open Microsoft.FSharp.Quotations
module JsArgs = Js.QuoteLang.JsArgs
module JsClass = Js.QuoteLang.JsClass
module JsHeap = Js.QuoteLang.JsHeap

type SymbolBrand = SymbolBrand

let symbolGlobalsQuotation : Expr<JsHeap.Value> =
    <@
        let rec isUndefined (value: JsHeap.Value) =
            JsHeap.kind value = JsHeap.ValueKind.undefined

        and isUndefinedOrNull (value: JsHeap.Value) =
            let kind = JsHeap.kind value
            kind = JsHeap.ValueKind.undefined || kind = JsHeap.ValueKind.null_

        and usable (value: JsHeap.Value) =
            not (isUndefinedOrNull value)

        and ensureGlobalAliases () =
            let globalObj = JsHeap.globalThis()
            JsHeap.defineOwnData globalObj (JsHeap.nameLiteral "globalThis") globalObj |> ignore
            globalObj

        and publish (name: JsHeap.Name) (value: JsHeap.Value) =
            let globalObj = ensureGlobalAliases()
            JsHeap.defineOwnData globalObj name value |> ignore
            JsHeap.setGlobal name value |> ignore
            value

        and objectPrototypeValue () =
            let objectCtor = JsHeap.get (ensureGlobalAliases()) (JsHeap.nameLiteral "Object")
            let prototype = JsHeap.get objectCtor (JsHeap.nameLiteral "prototype")
            if usable prototype then prototype else JsHeap.null_()

        and truthy (value: JsHeap.Value) =
            value = JsHeap.bool true

        and createSymbolWithDescription (description: JsHeap.Value) =
            let symbol = JsHeap.symbolAlloc()
            if not (isUndefined description) then
                JsHeap.defineOwnData symbol (JsHeap.nameLiteral "description") description |> ignore
            symbol

        and symbolConstructor (_thisArg: JsHeap.Value) (_description: JsHeap.Value) =
            let args = JsArgs.current()
            if JsArgs.count args = 0L then
                createSymbolWithDescription (JsHeap.undefined())
            else
                let rawDescription = JsArgs.at args 0L
                let description =
                    if isUndefined rawDescription then
                        JsHeap.undefined()
                    else
                        JsHeap.toString rawDescription
                createSymbolWithDescription description

        and symbolToString (thisArg: JsHeap.Value) =
            let description = JsHeap.get thisArg (JsHeap.nameLiteral "description")
            if isUndefined description then
                JsHeap.stringLiteral "Symbol()"
            else
                JsHeap.concat
                    (JsHeap.concat (JsHeap.stringLiteral "Symbol(") (JsHeap.toString description))
                    (JsHeap.stringLiteral ")")

        and symbolValueOf (thisArg: JsHeap.Value) =
            thisArg

        let registryKeys = JsHeap.newArray 0L
        let registryValues = JsHeap.newArray 0L

        let rec registryIndexOf (symbol: JsHeap.Value) =
            let len = JsHeap.arrayLength registryValues
            let mutable i = 0L
            let mutable found = -1L
            while i < len && found < 0L do
                if truthy (JsHeap.strictEquals (JsHeap.arrayGetIndex registryValues i) symbol) then
                    found <- i
                i <- i + 1L
            found

        and registryKeyIndexOf (key: JsHeap.Value) =
            let len = JsHeap.arrayLength registryKeys
            let mutable i = 0L
            let mutable found = -1L
            while i < len && found < 0L do
                if truthy (JsHeap.strictEquals (JsHeap.arrayGetIndex registryKeys i) key) then
                    found <- i
                i <- i + 1L
            found

        and symbolFor (_thisArg: JsHeap.Value) (keyArg: JsHeap.Value) =
            let key = JsHeap.toString keyArg
            let index = registryKeyIndexOf key
            if index >= 0L then
                JsHeap.arrayGetIndex registryValues index
            else
                let symbol = createSymbolWithDescription key
                JsHeap.arrayPush registryKeys key |> ignore
                JsHeap.arrayPush registryValues symbol |> ignore
                symbol

        and symbolKeyFor (_thisArg: JsHeap.Value) (symbol: JsHeap.Value) =
            let index = registryIndexOf symbol
            if index >= 0L then JsHeap.arrayGetIndex registryKeys index else JsHeap.undefined()

        let iterator = JsHeap.wellKnownSymbol 1L
        let toPrimitive = JsHeap.wellKnownSymbol 2L
        let toStringTag = JsHeap.wellKnownSymbol 3L
        let hasInstance = JsHeap.wellKnownSymbol 4L

        let symbolClass =
            JsClass.defineNamedClass<SymbolBrand, _>
                (JsHeap.nameLiteral "Symbol")
                (JsHeap.nameLiteral "Symbol")
                symbolConstructor
                (objectPrototypeValue())
            |> JsClass.defineNamedClassMethod
                (JsHeap.nameLiteral "toString")
                (JsHeap.nameLiteral "Symbol.prototype.toString")
                symbolToString
            |> JsClass.defineNamedClassMethod
                (JsHeap.nameLiteral "valueOf")
                (JsHeap.nameLiteral "Symbol.prototype.valueOf")
                symbolValueOf
            |> JsClass.defineStaticValue (JsHeap.nameLiteral "iterator") iterator
            |> JsClass.defineStaticValue (JsHeap.nameLiteral "toPrimitive") toPrimitive
            |> JsClass.defineStaticValue (JsHeap.nameLiteral "toStringTag") toStringTag
            |> JsClass.defineStaticValue (JsHeap.nameLiteral "hasInstance") hasInstance
            |> JsClass.defineNamedStaticMethod
                (JsHeap.nameLiteral "for")
                (JsHeap.nameLiteral "Symbol.for")
                symbolFor
            |> JsClass.defineNamedStaticMethod
                (JsHeap.nameLiteral "keyFor")
                (JsHeap.nameLiteral "Symbol.keyFor")
                symbolKeyFor

        let symbolCtor = JsClass.classConstructor symbolClass
        // The well-known symbols are constants of Symbol: not writable, enumerable or configurable.
        JsHeap.setOwnPropertyFlagsByValue symbolCtor (JsHeap.stringLiteral "iterator") 0L |> ignore
        JsHeap.setOwnPropertyFlagsByValue symbolCtor (JsHeap.stringLiteral "toPrimitive") 0L |> ignore
        JsHeap.setOwnPropertyFlagsByValue symbolCtor (JsHeap.stringLiteral "toStringTag") 0L |> ignore
        JsHeap.setOwnPropertyFlagsByValue symbolCtor (JsHeap.stringLiteral "hasInstance") 0L |> ignore
        let symbolProto = JsClass.prototypeValue (JsClass.classPrototype symbolClass)

        JsHeap.defineOwnData symbolProto (JsHeap.nameLiteral "@@3") (JsHeap.stringLiteral "Symbol") |> ignore
        JsHeap.publishSymbolContext symbolCtor symbolProto iterator toPrimitive toStringTag hasInstance |> ignore
        publish (JsHeap.nameLiteral "Symbol") symbolCtor |> ignore
        symbolCtor
    @>
