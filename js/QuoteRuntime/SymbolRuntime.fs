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

        /// Key string ("@@s<id>") -> symbol, for Object.getOwnPropertySymbols: a property
        /// key is a string, and the symbol it stands for is found here. Held in a runtime
        /// context slot (a GC root); every symbol created is entered.
        and symbolsByKey () =
            let existing = JsHeap.runtimeContextGet JsHeap.RuntimeContextSlot.symbolsByKey
            if JsHeap.kind existing = JsHeap.ValueKind.object then existing
            else
                let created = JsHeap.newObjectWithPrototype (JsHeap.null_())
                JsHeap.runtimeContextSet JsHeap.RuntimeContextSlot.symbolsByKey created |> ignore
                created

        and createSymbolWithDescription (description: JsHeap.Value) =
            let symbol = JsHeap.symbolAlloc()
            if not (isUndefined description) then
                JsHeap.defineOwnData symbol (JsHeap.nameLiteral "description") description |> ignore
            JsHeap.setByValue (symbolsByKey()) (JsHeap.symbolKey symbol) symbol |> ignore
            symbol

        /// The description of a well-known symbol that is an immediate (no object to
        /// hold a `description` property), else undefined.
        and wellKnownDescription (symbol: JsHeap.Value) =
            if symbol = JsHeap.wellKnownSymbol 1L then JsHeap.stringLiteral "Symbol.iterator"
            elif symbol = JsHeap.wellKnownSymbol 2L then JsHeap.stringLiteral "Symbol.toPrimitive"
            elif symbol = JsHeap.wellKnownSymbol 3L then JsHeap.stringLiteral "Symbol.toStringTag"
            elif symbol = JsHeap.wellKnownSymbol 4L then JsHeap.stringLiteral "Symbol.hasInstance"
            elif symbol = JsHeap.wellKnownSymbol 0L then JsHeap.stringLiteral "Symbol.matchAll"
            else JsHeap.undefined()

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

        and isSymbolValue (value: JsHeap.Value) =
            JsHeap.kind value = JsHeap.ValueKind.other && JsHeap.isRegex value <> JsHeap.bool true

        and thisSymbolValue (thisArg: JsHeap.Value) =
            if isSymbolValue thisArg then
                thisArg
            else
                let stored =
                    if JsHeap.kind thisArg = JsHeap.ValueKind.object then
                        JsHeap.hiddenGet thisArg JsHeap.HiddenSlot.primitiveValue
                    else
                        JsHeap.undefined()
                if isSymbolValue stored then
                    stored
                else
                    let error =
                        JsHeap.newObjectWithPrototype
                            (JsHeap.runtimeContextGet Js.QuoteLang.CoroutineLayout.ContextSlot.typeErrorPrototype)
                    JsHeap.defineOwnData error (JsHeap.nameLiteral "message")
                        (JsHeap.stringLiteral "Symbol.prototype method requires that 'this' be a Symbol") |> ignore
                    JsHeap.throwValue error

        and symbolToString (thisArg: JsHeap.Value) =
            let sym = thisSymbolValue thisArg
            // The description is an own data property of the symbol; a symbol without one
            // must not read the `description` accessor of Symbol.prototype here.
            let wellKnown = wellKnownDescription sym
            let description =
                if not (isUndefined wellKnown) then wellKnown
                else
                    let descriptor = JsHeap.getOwnPropertyDescriptor sym (JsHeap.stringLiteral "description")
                    if usable descriptor then JsHeap.get descriptor (JsHeap.nameLiteral "value") else JsHeap.undefined()
            if isUndefined description then
                JsHeap.stringLiteral "Symbol()"
            else
                JsHeap.concat
                    (JsHeap.concat (JsHeap.stringLiteral "Symbol(") (JsHeap.toString description))
                    (JsHeap.stringLiteral ")")

        and symbolValueOf (thisArg: JsHeap.Value) =
            thisSymbolValue thisArg

        /// The TypeError thrower hand-written builtins call (through its context slot):
        /// ToString / ToNumber of a symbol, and - by the reason passed as `this` - 1: a
        /// named write on undefined or null (baseline_named_set), 2: Function.prototype.toString
        /// on a value that is not a function, 6 / 7: the right-hand side of `instanceof`.
        and symbolCoercionThrower (thisArg: JsHeap.Value) =
            let error =
                JsHeap.newObjectWithPrototype
                    (JsHeap.runtimeContextGet Js.QuoteLang.CoroutineLayout.ContextSlot.typeErrorPrototype)
            let message =
                if thisArg = JsHeap.int 1L then JsHeap.stringLiteral "Cannot set properties of undefined or null"
                elif thisArg = JsHeap.int 2L then JsHeap.stringLiteral "Function.prototype.toString requires that 'this' be a Function"
                elif thisArg = JsHeap.int 3L then JsHeap.stringLiteral "Proxy ownKeys trap must return unique string or symbol keys"
                elif thisArg = JsHeap.int 4L then JsHeap.stringLiteral "Cannot convert a BigInt to Number"
                elif thisArg = JsHeap.int 5L then JsHeap.stringLiteral "Cannot convert object to primitive value"
                elif thisArg = JsHeap.int 6L then JsHeap.stringLiteral "Right-hand side of 'instanceof' is not callable"
                elif thisArg = JsHeap.int 7L then JsHeap.stringLiteral "Right-hand side of 'instanceof' is not an object"
                else JsHeap.stringLiteral "Cannot convert a Symbol value to a string"
            JsHeap.defineOwnData error (JsHeap.nameLiteral "message") message |> ignore
            JsHeap.throwValue error

        // The Symbol.for registry lives in runtime context slots (GC roots), not in
        // values captured by these functions: a collection moves the arrays.
        let rec registryArray (slot: int64) =
            let existing = JsHeap.runtimeContextGet slot
            if JsHeap.kind existing = JsHeap.ValueKind.array then existing
            else
                let created = JsHeap.newArray 0L
                JsHeap.runtimeContextSet slot created |> ignore
                created

        and registryIndexOf (symbol: JsHeap.Value) =
            let registryValues = registryArray JsHeap.RuntimeContextSlot.symbolForValues
            let len = JsHeap.arrayLength registryValues
            let mutable i = 0L
            let mutable found = -1L
            while i < len && found < 0L do
                if truthy (JsHeap.strictEquals (JsHeap.arrayGetIndex registryValues i) symbol) then
                    found <- i
                i <- i + 1L
            found

        and registryKeyIndexOf (key: JsHeap.Value) =
            let registryKeys = registryArray JsHeap.RuntimeContextSlot.symbolForKeys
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
                JsHeap.arrayGetIndex (registryArray JsHeap.RuntimeContextSlot.symbolForValues) index
            else
                let symbol = createSymbolWithDescription key
                JsHeap.arrayPush (registryArray JsHeap.RuntimeContextSlot.symbolForKeys) key |> ignore
                JsHeap.arrayPush (registryArray JsHeap.RuntimeContextSlot.symbolForValues) symbol |> ignore
                symbol

        and symbolKeyFor (_thisArg: JsHeap.Value) (symbol: JsHeap.Value) =
            let index = registryIndexOf symbol
            if index >= 0L then JsHeap.arrayGetIndex (registryArray JsHeap.RuntimeContextSlot.symbolForKeys) index else JsHeap.undefined()

        and disposeIterator (receiver: JsHeap.Value) =
            let finish = JsHeap.getInvokingAccessors receiver (JsHeap.nameLiteral "return")
            if usable finish then JsHeap.call0 finish receiver |> ignore
            JsHeap.undefined()

        let iterator = JsHeap.wellKnownSymbol 1L
        let toPrimitive = JsHeap.wellKnownSymbol 2L
        let toStringTag = JsHeap.wellKnownSymbol 3L
        let hasInstance = JsHeap.wellKnownSymbol 4L
        let intrinsics = JsHeap.runtimeContextGet JsHeap.RuntimeContextSlot.iteratorIntrinsics
        let asyncIterator =
            // The bootstrap installs Symbol again after the iterator intrinsics exist.
            if JsHeap.kind intrinsics = JsHeap.ValueKind.array then
                let symbol = createSymbolWithDescription (JsHeap.stringLiteral "Symbol.asyncIterator")
                JsHeap.arraySet intrinsics JsHeap.IteratorIntrinsic.asyncIteratorSymbol symbol |> ignore
                symbol
            else JsHeap.undefined()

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
            |> JsClass.defineStaticValue (JsHeap.nameLiteral "asyncIterator") asyncIterator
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

        // Symbol has a prototype and static methods, but only [[Call]].
        let symbolCtor = JsHeap.setConstructor (JsClass.classConstructor symbolClass) false
        JsHeap.runtimeContextSet JsHeap.RuntimeContextSlot.symbolCoercionThrower
            (JsHeap.functionValue symbolCoercionThrower (JsHeap.nameLiteral "symbolCoercionThrower")) |> ignore
        JsHeap.runtimeContextSet JsHeap.RuntimeContextSlot.symbolDescriptiveString
            (JsHeap.functionValue symbolToString (JsHeap.nameLiteral "Symbol.prototype.toString")) |> ignore
        // The well-known symbols are constants of Symbol: not writable, enumerable or configurable.
        // Promise captures the key at installation, before SpecGapsRuntime.
        if JsHeap.kind intrinsics = JsHeap.ValueKind.array then
            let species = createSymbolWithDescription (JsHeap.stringLiteral "Symbol.species")
            JsHeap.defineOwnDataWithFlags symbolCtor (JsHeap.stringLiteral "species") species 0L |> ignore
            let dispose = createSymbolWithDescription (JsHeap.stringLiteral "Symbol.dispose")
            JsHeap.defineOwnDataWithFlags symbolCtor (JsHeap.stringLiteral "dispose") dispose 0L |> ignore
            let prototype = JsHeap.arrayGetIndex intrinsics JsHeap.IteratorIntrinsic.iteratorPrototype
            let method = JsHeap.functionValue disposeIterator (JsHeap.nameLiteral "[Symbol.dispose]")
            JsHeap.defineOwnDataWithFlags prototype (JsHeap.symbolKey dispose) method 5L |> ignore
        JsHeap.setOwnPropertyFlagsByValue symbolCtor (JsHeap.stringLiteral "iterator") 0L |> ignore
        JsHeap.setOwnPropertyFlagsByValue symbolCtor (JsHeap.stringLiteral "asyncIterator") 0L |> ignore
        JsHeap.setOwnPropertyFlagsByValue symbolCtor (JsHeap.stringLiteral "toPrimitive") 0L |> ignore
        JsHeap.setOwnPropertyFlagsByValue symbolCtor (JsHeap.stringLiteral "toStringTag") 0L |> ignore
        JsHeap.setOwnPropertyFlagsByValue symbolCtor (JsHeap.stringLiteral "hasInstance") 0L |> ignore
        // Symbol.matchAll: the well-known symbol with id 0 (property key "@@0").
        JsHeap.defineOwnData symbolCtor (JsHeap.nameLiteral "matchAll") (JsHeap.wellKnownSymbol 0L) |> ignore
        JsHeap.setOwnPropertyFlagsByValue symbolCtor (JsHeap.stringLiteral "matchAll") 0L |> ignore
        let symbolProto = JsClass.prototypeValue (JsClass.classPrototype symbolClass)

        JsHeap.defineOwnData symbolProto (JsHeap.nameLiteral "@@3") (JsHeap.stringLiteral "Symbol") |> ignore
        JsHeap.publishSymbolContext symbolCtor symbolProto iterator toPrimitive toStringTag hasInstance |> ignore
        publish (JsHeap.nameLiteral "Symbol") symbolCtor |> ignore
        symbolCtor
    @>
