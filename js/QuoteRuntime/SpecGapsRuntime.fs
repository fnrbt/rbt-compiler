/// GC-mode QuoteLang natives that feature-detecting polyfills (core-js) look for and
/// found missing or deviating: well-known symbols, `Symbol.prototype.description`,
/// `@@species` getters, `Object.getOwnPropertyDescriptors`, `Array.prototype.at` /
/// `copyWithin` / `lastIndexOf`, `String.fromCodePoint` / `String.raw`, and
/// array-like argument lists and mutators.
///
/// Installed after the other runtime modules and before the name/length table
/// (FunctionMetaRuntime), which gives every function here its spec name and length.
module Js.QuoteLang.SpecGapsRuntime

open Microsoft.FSharp.Quotations
module Float = Js.QuoteLang.Float
module JsArgs = Js.QuoteLang.JsArgs
module JsHeap = Js.QuoteLang.JsHeap
module JsObjectDef = Js.QuoteLang.JsObjectDef

type SpecGapsBrand = class end

let specGapsQuotation : Expr<JsHeap.Value> =
    <@
        let rec isUndefined (value: JsHeap.Value) =
            JsHeap.kind value = JsHeap.ValueKind.undefined

        and usable (value: JsHeap.Value) =
            let kind = JsHeap.kind value
            kind <> JsHeap.ValueKind.undefined && kind <> JsHeap.ValueKind.null_

        and isObjectLike (value: JsHeap.Value) =
            let kind = JsHeap.kind value
            kind = JsHeap.ValueKind.object || kind = JsHeap.ValueKind.function_ || kind = JsHeap.ValueKind.array

        and typeError (message: JsHeap.Value) =
            let error =
                JsHeap.newObjectWithPrototype
                    (JsHeap.runtimeContextGet Js.QuoteLang.CoroutineLayout.ContextSlot.typeErrorPrototype)
            JsHeap.defineOwnData error (JsHeap.nameLiteral "message") message |> ignore
            error

        and rangeError (message: JsHeap.Value) =
            let ctor = JsHeap.get (JsHeap.globalThis()) (JsHeap.nameLiteral "RangeError")
            JsHeap.call1 ctor (JsHeap.undefined()) message

        /// ToIntegerOrInfinity, saturated to +/-2^53 (NaN is 0).
        and toIntegerOr (fallback: int64) (value: JsHeap.Value) =
            if isUndefined value then fallback
            else
                let bits = JsHeap.float64Bits value
                let expMask = 9218868437227405312L
                let exponent = (bits &&& expMask) >>> 52
                if (bits &&& expMask) = expMask then
                    // NaN is 0; +/-Infinity saturates.
                    if (bits &&& 4503599627370495L) <> 0L then 0L
                    elif bits < 0L then -9007199254740992L
                    else 9007199254740992L
                elif exponent >= 1076L then
                    (if bits < 0L then -9007199254740992L else 9007199254740992L)
                else
                    Float.toInt bits

        and arrayLikeLength (obj: JsHeap.Value) =
            let len = toIntegerOr 0L (JsHeap.getInvokingAccessors obj (JsHeap.nameLiteral "length"))
            if len < 0L then 0L
            elif len > 9007199254740991L then 9007199254740991L
            else len

        and lengthOf (obj: JsHeap.Value) =
            if JsHeap.kind obj = JsHeap.ValueKind.array then JsHeap.arrayLength obj
            else arrayLikeLength obj

        and ordinaryArray (value: JsHeap.Value) =
            JsHeap.kind value = JsHeap.ValueKind.array
            && JsHeap.hiddenGet value JsHeap.HiddenSlot.argumentsObject <> JsHeap.int 1L

        and indexNumber (index: int64) =
            if index <= 268435455L then JsHeap.int index
            else JsHeap.numberFromFloat64Bits (Float.fromInt index)

        and requireObjectCoercible (value: JsHeap.Value) =
            if usable value then value
            else JsHeap.throwValue (typeError (JsHeap.stringLiteral "Cannot convert undefined or null to object"))

        /// A well-known symbol the engine has no immediate for: an ordinary symbol,
        /// created once and held by the (constant) property of `Symbol`.
        and ensureSymbol (symbolCtor: JsHeap.Value) (name: JsHeap.Name) (key: JsHeap.Value) (description: JsHeap.Value) =
            let existing = JsHeap.get symbolCtor name
            if isUndefined existing then
                let symbol = JsHeap.symbolAlloc()
                JsHeap.defineOwnData symbol (JsHeap.nameLiteral "description") description |> ignore
                // Key string -> symbol, for Object.getOwnPropertySymbols (see SymbolRuntime).
                let existingByKey = JsHeap.runtimeContextGet JsHeap.RuntimeContextSlot.symbolsByKey
                let byKey =
                    if JsHeap.kind existingByKey = JsHeap.ValueKind.object then existingByKey
                    else
                        let created = JsHeap.newObjectWithPrototype (JsHeap.null_())
                        JsHeap.runtimeContextSet JsHeap.RuntimeContextSlot.symbolsByKey created |> ignore
                        created
                JsHeap.setByValue byKey (JsHeap.symbolKey symbol) symbol |> ignore
                JsHeap.defineOwnData symbolCtor name symbol |> ignore
                JsHeap.setOwnPropertyFlagsByValue symbolCtor key 0L |> ignore
                symbol
            else
                existing

        /// Define `key` as a configurable, non-enumerable getter-only accessor.
        and defineGetterByValue (obj: JsHeap.Value) (key: JsHeap.Value) (getter: JsHeap.Value) =
            if isObjectLike obj && usable key then
                let descriptor = JsHeap.newObject()
                JsHeap.set descriptor (JsHeap.nameLiteral "get") getter |> ignore
                JsHeap.set descriptor (JsHeap.nameLiteral "configurable") (JsHeap.bool true) |> ignore
                JsHeap.defineProperty obj key descriptor |> ignore

        /// Define a method: writable, non-enumerable, configurable.
        and defineMethodByValue (obj: JsHeap.Value) (name: JsHeap.Name) (key: JsHeap.Value) (fn: JsHeap.Value) =
            if isObjectLike obj then
                JsHeap.defineOwnData obj name fn |> ignore
                JsHeap.setOwnPropertyFlagsByValue obj key 5L |> ignore

        // ---- Symbol.prototype.description / [Symbol.toPrimitive] ----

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
                    JsHeap.throwValue (typeError (JsHeap.stringLiteral "Symbol.prototype method requires that 'this' be a Symbol"))

        /// The description is an own data property of the symbol; a symbol created
        /// without one has no such property and reads this getter: undefined.
        and symbolDescriptionGetter (thisArg: JsHeap.Value) =
            let sym = thisSymbolValue thisArg
            // The well-known symbols that are immediates have no object to hold the property.
            if sym = JsHeap.wellKnownSymbol 1L then JsHeap.stringLiteral "Symbol.iterator"
            elif sym = JsHeap.wellKnownSymbol 2L then JsHeap.stringLiteral "Symbol.toPrimitive"
            elif sym = JsHeap.wellKnownSymbol 3L then JsHeap.stringLiteral "Symbol.toStringTag"
            elif sym = JsHeap.wellKnownSymbol 4L then JsHeap.stringLiteral "Symbol.hasInstance"
            elif sym = JsHeap.wellKnownSymbol 0L then JsHeap.stringLiteral "Symbol.matchAll"
            else
                let descriptor = JsHeap.getOwnPropertyDescriptor sym (JsHeap.stringLiteral "description")
                if isObjectLike descriptor then JsHeap.get descriptor (JsHeap.nameLiteral "value")
                else JsHeap.undefined()

        and symbolToPrimitive (thisArg: JsHeap.Value) (_hint: JsHeap.Value) =
            thisSymbolValue thisArg

        and speciesGetter (thisArg: JsHeap.Value) =
            thisArg

        // ---- Object.getOwnPropertyDescriptors ----

        and objectGetOwnPropertyDescriptors (_thisArg: JsHeap.Value) (objArg: JsHeap.Value) =
            let obj = requireObjectCoercible objArg
            let result = JsHeap.newObject()
            let keys = JsHeap.ownStringKeys obj
            let keyCount = JsHeap.arrayLength keys
            let mutable i = 0L
            while i < keyCount do
                let key = JsHeap.arrayGetIndex keys i
                let descriptor = JsHeap.getOwnPropertyDescriptor obj key
                if not (isUndefined descriptor) then
                    JsHeap.defineOwnDataByValue result key descriptor |> ignore
                i <- i + 1L
            let symbolsFn = JsHeap.get (JsHeap.get (JsHeap.globalThis()) (JsHeap.nameLiteral "Object")) (JsHeap.nameLiteral "getOwnPropertySymbols")
            if JsHeap.kind symbolsFn = JsHeap.ValueKind.function_ && isObjectLike obj then
                let symbols = JsHeap.call1 symbolsFn (JsHeap.undefined()) obj
                if JsHeap.kind symbols = JsHeap.ValueKind.array then
                    let symbolCount = JsHeap.arrayLength symbols
                    let mutable j = 0L
                    while j < symbolCount do
                        let key = JsHeap.arrayGetIndex symbols j
                        let descriptor = JsHeap.getOwnPropertyDescriptor obj key
                        if not (isUndefined descriptor) then
                            JsHeap.setByValue result key descriptor |> ignore
                        j <- j + 1L
            result

        // ---- Array.prototype.at / lastIndexOf / copyWithin ----

        and arrayAt (thisArg: JsHeap.Value) (indexArg: JsHeap.Value) =
            let obj = requireObjectCoercible thisArg
            let len = lengthOf obj
            let relative = toIntegerOr 0L indexArg
            let k = if relative >= 0L then relative else len + relative
            if k < 0L || k >= len then JsHeap.undefined()
            else JsHeap.getByValue obj (JsHeap.int k)

        and hasIndex (obj: JsHeap.Value) (index: int64) =
            if JsHeap.kind obj = JsHeap.ValueKind.array then JsHeap.arrayHasIndex obj index
            else usable (JsHeap.getOwnPropertyDescriptor obj (JsHeap.toString (JsHeap.int index)))

        and arrayLastIndexOf (thisArg: JsHeap.Value) (searchElement: JsHeap.Value) (fromIndexArg: JsHeap.Value) =
            let obj = requireObjectCoercible thisArg
            let len = lengthOf obj
            let mutable result = -1L
            if len > 0L then
                let n = if JsArgs.count (JsArgs.current()) > 1L then toIntegerOr 0L fromIndexArg else len - 1L
                let mutable k = if n >= 0L then (if n < len - 1L then n else len - 1L) else len + n
                while k >= 0L && result < 0L do
                    if hasIndex obj k
                       && JsHeap.strictEquals (JsHeap.getByValue obj (JsHeap.int k)) searchElement = JsHeap.bool true then
                        result <- k
                    k <- k - 1L
            JsHeap.int result

        and clampRelative (relative: int64) (len: int64) =
            if relative < 0L then (if len + relative > 0L then len + relative else 0L)
            elif relative < len then relative
            else len

        and copyElement (obj: JsHeap.Value) (fromIndex: int64) (toIndex: int64) =
            if hasIndex obj fromIndex then
                JsHeap.setByValue obj (JsHeap.int toIndex) (JsHeap.getByValue obj (JsHeap.int fromIndex)) |> ignore
            elif JsHeap.kind obj = JsHeap.ValueKind.array then
                JsHeap.arraySetHole obj toIndex |> ignore
            else
                // An array-like with a missing source element: the spec deletes the
                // target; there is no delete-by-value entry here, so it reads undefined.
                JsHeap.setByValue obj (JsHeap.int toIndex) (JsHeap.undefined()) |> ignore

        and arrayCopyWithin (thisArg: JsHeap.Value) (targetArg: JsHeap.Value) (startArg: JsHeap.Value) (endArg: JsHeap.Value) =
            let obj = requireObjectCoercible thisArg
            let len = lengthOf obj
            let mutable target = clampRelative (toIntegerOr 0L targetArg) len
            let mutable from = clampRelative (toIntegerOr 0L startArg) len
            let final = clampRelative (toIntegerOr len endArg) len
            let mutable count = if final - from < len - target then final - from else len - target
            // A frozen array's elements are read-only (Object.freeze).
            if count > 0L && JsHeap.obj_integrity_level obj >= 3L then
                JsHeap.throwValue
                    (typeError (JsHeap.stringLiteral "Cannot assign to read only element of a frozen array")) |> ignore
            if count > 0L then
                if from < target && target < from + count then
                    // Overlapping, destination after source: copy backwards.
                    from <- from + count - 1L
                    target <- target + count - 1L
                    while count > 0L do
                        copyElement obj from target
                        from <- from - 1L
                        target <- target - 1L
                        count <- count - 1L
                else
                    while count > 0L do
                        copyElement obj from target
                        from <- from + 1L
                        target <- target + 1L
                        count <- count - 1L
            obj

        // ---- String.fromCodePoint / String.raw ----

        and stringFromCodePoint (_thisArg: JsHeap.Value) (_first: JsHeap.Value) =
            let args = JsArgs.current()
            let count = JsArgs.count args
            let mutable out = JsHeap.stringLiteral ""
            let mutable invalid = false
            let mutable invalidArg = JsHeap.undefined()
            let mutable i = 0L
            while i < count do
                let arg = JsArgs.at args i
                let bits = JsHeap.float64Bits arg
                let codePoint = Float.toInt bits
                // Not an integer in 0..0x10FFFF (NaN, a fraction, out of range): RangeError.
                if codePoint < 0L || codePoint > 1114111L
                   || JsHeap.float64Bits (JsHeap.int codePoint) <> bits then
                    invalid <- true
                    invalidArg <- arg
                    i <- count
                elif codePoint < 65536L then
                    out <- JsHeap.concat out (JsHeap.stringFromCodeUnit codePoint)
                else
                    let offset = codePoint - 65536L
                    out <- JsHeap.concat out (JsHeap.stringFromCodeUnit (55296L + (offset >>> 10)))
                    out <- JsHeap.concat out (JsHeap.stringFromCodeUnit (56320L + (offset &&& 1023L)))
                i <- i + 1L
            if invalid then
                JsHeap.throwValue
                    (rangeError (JsHeap.concat (JsHeap.stringLiteral "Invalid code point ") (JsHeap.toString invalidArg)))
            else
                out

        and stringRaw (_thisArg: JsHeap.Value) (template: JsHeap.Value) =
            let args = JsArgs.current()
            let substitutionCount = JsArgs.count args - 1L
            let cooked = requireObjectCoercible template
            let raw = requireObjectCoercible (JsHeap.getInvokingAccessors cooked (JsHeap.nameLiteral "raw"))
            let literalCount = lengthOf raw
            let mutable out = JsHeap.stringLiteral ""
            let mutable i = 0L
            while i < literalCount do
                out <- JsHeap.concat out (JsHeap.toString (JsHeap.getByValue raw (JsHeap.int i)))
                if i + 1L < literalCount && i < substitutionCount then
                    out <- JsHeap.concat out (JsHeap.toString (JsArgs.at args (i + 1L)))
                i <- i + 1L
            out

        let globalObj = JsHeap.globalThis()
        let symbolCtor = JsHeap.get globalObj (JsHeap.nameLiteral "Symbol")
        let objectCtor = JsHeap.get globalObj (JsHeap.nameLiteral "Object")
        let arrayCtor = JsHeap.get globalObj (JsHeap.nameLiteral "Array")
        let stringCtor = JsHeap.get globalObj (JsHeap.nameLiteral "String")
        let reflectObj = JsHeap.get globalObj (JsHeap.nameLiteral "Reflect")
        let originalReflectConstruct =
            if isObjectLike reflectObj then JsHeap.get reflectObj (JsHeap.nameLiteral "construct") else JsHeap.undefined()
        let originalReflectGopd =
            if isObjectLike reflectObj then JsHeap.get reflectObj (JsHeap.nameLiteral "getOwnPropertyDescriptor") else JsHeap.undefined()
        let originalReflectDefineProperty =
            if isObjectLike reflectObj then JsHeap.get reflectObj (JsHeap.nameLiteral "defineProperty") else JsHeap.undefined()

        // ---- Function.prototype.apply / Reflect.apply / Reflect.construct ----

        let originalGetOwnPropertySymbols = JsHeap.get objectCtor (JsHeap.nameLiteral "getOwnPropertySymbols")

        let rec listFromArrayLikeWithLen (argumentsList: JsHeap.Value) (len: int64) =
            if len >= Js.QuoteLang.TypedPtr.Offsets.LargeArrayLengthSentinel then
                JsHeap.throwValue (rangeError (JsHeap.stringLiteral "Maximum call argument count exceeded"))
            else
                let list = JsHeap.newArray len
                let isArr = JsHeap.kind argumentsList = JsHeap.ValueKind.array
                let mutable i = 0L
                while i < len do
                    let elem =
                        if isArr && JsHeap.arrayHasIndex argumentsList i then
                            JsHeap.arrayGetIndex argumentsList i
                        else
                            let key = JsHeap.toString (JsHeap.int i)
                            JsHeap.getByStringInvokingAccessors argumentsList key
                    JsHeap.arraySet list i elem |> ignore
                    i <- i + 1L
                list

        and arrayLikeElement (argumentsList: JsHeap.Value) (isArr: bool) (index: int64) (keyLiteral: JsHeap.Value) =
            if isArr && JsHeap.arrayHasIndex argumentsList index then
                JsHeap.arrayGetIndex argumentsList index
            else
                JsHeap.getByStringInvokingAccessors argumentsList keyLiteral

        /// The usual Array path passes its rooted storage straight to the JS call adapter.
        /// Other objects need indexed Gets, not array-header decoding or the iterator protocol.
        and listFromArrayLike (argumentsList: JsHeap.Value) =
            if ordinaryArray argumentsList then argumentsList
            else listFromArrayLikeWithLen argumentsList (arrayLikeLength argumentsList)

        and applyTo (target: JsHeap.Value) (thisArgument: JsHeap.Value) (argumentsList: JsHeap.Value) allowEmpty =
            if JsHeap.kind target <> JsHeap.ValueKind.function_ then
                JsHeap.throwValue (typeError (JsHeap.stringLiteral "Function.prototype.apply was called on a value that is not a function"))
            elif allowEmpty && not (usable argumentsList) then
                JsHeap.call0 target thisArgument
            elif not (isObjectLike argumentsList) then
                JsHeap.throwValue (typeError (JsHeap.stringLiteral "CreateListFromArrayLike called on non-object"))
            elif ordinaryArray argumentsList then
                let len = JsHeap.arrayLength argumentsList
                if len = 0L then
                    JsHeap.call0 target thisArgument
                elif len = 1L && JsHeap.arrayHasIndex argumentsList 0L then
                    JsHeap.call1 target thisArgument (JsHeap.arrayGetIndex argumentsList 0L)
                elif len = 2L && JsHeap.arrayHasIndex argumentsList 0L && JsHeap.arrayHasIndex argumentsList 1L then
                    JsHeap.call2 target thisArgument (JsHeap.arrayGetIndex argumentsList 0L) (JsHeap.arrayGetIndex argumentsList 1L)
                elif len = 3L && JsHeap.arrayHasIndex argumentsList 0L && JsHeap.arrayHasIndex argumentsList 1L && JsHeap.arrayHasIndex argumentsList 2L then
                    JsHeap.call3 target thisArgument (JsHeap.arrayGetIndex argumentsList 0L) (JsHeap.arrayGetIndex argumentsList 1L) (JsHeap.arrayGetIndex argumentsList 2L)
                else
                    JsHeap.call target thisArgument argumentsList
            else
                let isArr = JsHeap.kind argumentsList = JsHeap.ValueKind.array
                let len = arrayLikeLength argumentsList
                if len = 0L then
                    JsHeap.call0 target thisArgument
                elif len = 1L then
                    let a0 = arrayLikeElement argumentsList isArr 0L (JsHeap.stringLiteral "0")
                    JsHeap.call1 target thisArgument a0
                elif len = 2L then
                    let a0 = arrayLikeElement argumentsList isArr 0L (JsHeap.stringLiteral "0")
                    let a1 = arrayLikeElement argumentsList isArr 1L (JsHeap.stringLiteral "1")
                    JsHeap.call2 target thisArgument a0 a1
                elif len = 3L then
                    let a0 = arrayLikeElement argumentsList isArr 0L (JsHeap.stringLiteral "0")
                    let a1 = arrayLikeElement argumentsList isArr 1L (JsHeap.stringLiteral "1")
                    let a2 = arrayLikeElement argumentsList isArr 2L (JsHeap.stringLiteral "2")
                    JsHeap.call3 target thisArgument a0 a1 a2
                else
                    JsHeap.call target thisArgument (listFromArrayLikeWithLen argumentsList len)

        and functionApply (target: JsHeap.Value) (thisArgument: JsHeap.Value) (argumentsList: JsHeap.Value) =
            applyTo target thisArgument argumentsList true

        and reflectApply (_thisArg: JsHeap.Value) (target: JsHeap.Value) (thisArgument: JsHeap.Value) (argumentsList: JsHeap.Value) =
            applyTo target thisArgument argumentsList false

        /// Reflect.ownKeys: the own string keys (integer keys ascending, then strings in
        /// creation order), then the own symbols in creation order.
        and reflectOwnKeys (_thisArg: JsHeap.Value) (target: JsHeap.Value) =
            if not (isObjectLike target) then
                JsHeap.throwValue (typeError (JsHeap.stringLiteral "Reflect.ownKeys called on non-object"))
            else
                let keys = JsHeap.ownStringKeys target
                let result = JsHeap.newArray 0L
                let keyCount = JsHeap.arrayLength keys
                let mutable i = 0L
                while i < keyCount do
                    JsHeap.arrayPush result (JsHeap.arrayGetIndex keys i) |> ignore
                    i <- i + 1L
                if JsHeap.kind originalGetOwnPropertySymbols = JsHeap.ValueKind.function_ then
                    let symbols = JsHeap.call1 originalGetOwnPropertySymbols (JsHeap.undefined()) target
                    if JsHeap.kind symbols = JsHeap.ValueKind.array then
                        let symbolCount = JsHeap.arrayLength symbols
                        let mutable j = 0L
                        while j < symbolCount do
                            JsHeap.arrayPush result (JsHeap.arrayGetIndex symbols j) |> ignore
                            j <- j + 1L
                result

        and reflectConstruct (_thisArg: JsHeap.Value) (target: JsHeap.Value) (argumentsList: JsHeap.Value) (newTarget: JsHeap.Value) =
            if JsHeap.kind target <> JsHeap.ValueKind.function_ then
                JsHeap.throwValue (typeError (JsHeap.stringLiteral "Reflect.construct: target is not a constructor"))
            elif not (isObjectLike argumentsList) then
                JsHeap.throwValue (typeError (JsHeap.stringLiteral "CreateListFromArrayLike called on non-object"))
            elif JsArgs.count (JsArgs.current()) > 2L then
                if JsHeap.kind newTarget <> JsHeap.ValueKind.function_ then
                    JsHeap.throwValue (typeError (JsHeap.stringLiteral "Reflect.construct: newTarget is not a constructor"))
                else
                    JsHeap.call3 originalReflectConstruct (JsHeap.undefined()) target (listFromArrayLike argumentsList) newTarget
            else
                JsHeap.call2 originalReflectConstruct (JsHeap.undefined()) target (listFromArrayLike argumentsList)

        if isObjectLike symbolCtor then
            let species = ensureSymbol symbolCtor (JsHeap.nameLiteral "species") (JsHeap.stringLiteral "species") (JsHeap.stringLiteral "Symbol.species")
            ensureSymbol symbolCtor (JsHeap.nameLiteral "match") (JsHeap.stringLiteral "match") (JsHeap.stringLiteral "Symbol.match") |> ignore
            ensureSymbol symbolCtor (JsHeap.nameLiteral "replace") (JsHeap.stringLiteral "replace") (JsHeap.stringLiteral "Symbol.replace") |> ignore
            ensureSymbol symbolCtor (JsHeap.nameLiteral "search") (JsHeap.stringLiteral "search") (JsHeap.stringLiteral "Symbol.search") |> ignore
            ensureSymbol symbolCtor (JsHeap.nameLiteral "split") (JsHeap.stringLiteral "split") (JsHeap.stringLiteral "Symbol.split") |> ignore
            ensureSymbol symbolCtor (JsHeap.nameLiteral "isConcatSpreadable") (JsHeap.stringLiteral "isConcatSpreadable") (JsHeap.stringLiteral "Symbol.isConcatSpreadable") |> ignore
            ensureSymbol symbolCtor (JsHeap.nameLiteral "unscopables") (JsHeap.stringLiteral "unscopables") (JsHeap.stringLiteral "Symbol.unscopables") |> ignore

            let symbolProto = JsHeap.get symbolCtor (JsHeap.nameLiteral "prototype")
            if isObjectLike symbolProto then
                defineGetterByValue
                    symbolProto
                    (JsHeap.stringLiteral "description")
                    (JsHeap.functionValue symbolDescriptionGetter (JsHeap.nameLiteral "get description"))
                // Symbol.prototype[Symbol.toPrimitive]: not writable, not enumerable, configurable.
                JsHeap.defineOwnData symbolProto (JsHeap.nameLiteral "@@2")
                    (JsHeap.functionValue symbolToPrimitive (JsHeap.nameLiteral "[Symbol.toPrimitive]")) |> ignore
                JsHeap.setOwnPropertyFlagsByValue symbolProto (JsHeap.stringLiteral "@@2") 4L |> ignore

            // get [Symbol.species]() { return this } on the constructors that have one.
            let speciesFn = JsHeap.functionValue speciesGetter (JsHeap.nameLiteral "get [Symbol.species]")
            defineGetterByValue arrayCtor species speciesFn
            defineGetterByValue (JsHeap.get globalObj (JsHeap.nameLiteral "Map")) species speciesFn
            defineGetterByValue (JsHeap.get globalObj (JsHeap.nameLiteral "Set")) species speciesFn
            defineGetterByValue (JsHeap.get globalObj (JsHeap.nameLiteral "Promise")) species speciesFn
            defineGetterByValue (JsHeap.get globalObj (JsHeap.nameLiteral "RegExp")) species speciesFn
            defineGetterByValue (JsHeap.get globalObj (JsHeap.nameLiteral "ArrayBuffer")) species speciesFn

        defineMethodByValue objectCtor (JsHeap.nameLiteral "getOwnPropertyDescriptors") (JsHeap.stringLiteral "getOwnPropertyDescriptors")
            (JsHeap.functionValue objectGetOwnPropertyDescriptors (JsHeap.nameLiteral "getOwnPropertyDescriptors"))

        let arrayProto = JsHeap.get arrayCtor (JsHeap.nameLiteral "prototype")
        defineMethodByValue arrayProto (JsHeap.nameLiteral "at") (JsHeap.stringLiteral "at")
            (JsHeap.functionValue arrayAt (JsHeap.nameLiteral "at"))
        defineMethodByValue arrayProto (JsHeap.nameLiteral "lastIndexOf") (JsHeap.stringLiteral "lastIndexOf")
            (JsHeap.functionValue arrayLastIndexOf (JsHeap.nameLiteral "lastIndexOf"))
        defineMethodByValue arrayProto (JsHeap.nameLiteral "copyWithin") (JsHeap.stringLiteral "copyWithin")
            (JsHeap.functionValue arrayCopyWithin (JsHeap.nameLiteral "copyWithin"))
        // Array.prototype[@@unscopables]: the names a `with` over an array does not bind
        // (withHasBinding reads it).
        let unscopablesKey = JsHeap.get symbolCtor (JsHeap.nameLiteral "unscopables")
        let blocked = JsHeap.newObjectWithPrototype (JsHeap.null_())
        JsHeap.defineOwnData blocked (JsHeap.nameLiteral "at") (JsHeap.bool true) |> ignore
        JsHeap.defineOwnData blocked (JsHeap.nameLiteral "copyWithin") (JsHeap.bool true) |> ignore
        JsHeap.defineOwnData blocked (JsHeap.nameLiteral "entries") (JsHeap.bool true) |> ignore
        JsHeap.defineOwnData blocked (JsHeap.nameLiteral "fill") (JsHeap.bool true) |> ignore
        JsHeap.defineOwnData blocked (JsHeap.nameLiteral "find") (JsHeap.bool true) |> ignore
        JsHeap.defineOwnData blocked (JsHeap.nameLiteral "findIndex") (JsHeap.bool true) |> ignore
        JsHeap.defineOwnData blocked (JsHeap.nameLiteral "findLast") (JsHeap.bool true) |> ignore
        JsHeap.defineOwnData blocked (JsHeap.nameLiteral "findLastIndex") (JsHeap.bool true) |> ignore
        JsHeap.defineOwnData blocked (JsHeap.nameLiteral "flat") (JsHeap.bool true) |> ignore
        JsHeap.defineOwnData blocked (JsHeap.nameLiteral "flatMap") (JsHeap.bool true) |> ignore
        JsHeap.defineOwnData blocked (JsHeap.nameLiteral "includes") (JsHeap.bool true) |> ignore
        JsHeap.defineOwnData blocked (JsHeap.nameLiteral "keys") (JsHeap.bool true) |> ignore
        JsHeap.defineOwnData blocked (JsHeap.nameLiteral "toReversed") (JsHeap.bool true) |> ignore
        JsHeap.defineOwnData blocked (JsHeap.nameLiteral "toSorted") (JsHeap.bool true) |> ignore
        JsHeap.defineOwnData blocked (JsHeap.nameLiteral "toSpliced") (JsHeap.bool true) |> ignore
        JsHeap.defineOwnData blocked (JsHeap.nameLiteral "values") (JsHeap.bool true) |> ignore
        JsHeap.defineOwnDataByValue arrayProto (JsHeap.symbolKey unscopablesKey) blocked |> ignore
        JsHeap.setOwnPropertyFlagsByValue arrayProto (JsHeap.symbolKey unscopablesKey) 4L |> ignore

        defineMethodByValue stringCtor (JsHeap.nameLiteral "fromCodePoint") (JsHeap.stringLiteral "fromCodePoint")
            (JsHeap.functionValue stringFromCodePoint (JsHeap.nameLiteral "fromCodePoint"))
        defineMethodByValue stringCtor (JsHeap.nameLiteral "raw") (JsHeap.stringLiteral "raw")
            (JsHeap.functionValue stringRaw (JsHeap.nameLiteral "raw"))

        defineMethodByValue reflectObj (JsHeap.nameLiteral "apply") (JsHeap.stringLiteral "apply")
            (JsHeap.functionValue reflectApply (JsHeap.nameLiteral "apply"))
        if isObjectLike reflectObj then
            defineMethodByValue reflectObj (JsHeap.nameLiteral "ownKeys") (JsHeap.stringLiteral "ownKeys")
                (JsHeap.functionValue reflectOwnKeys (JsHeap.nameLiteral "ownKeys"))
        if JsHeap.kind originalReflectConstruct = JsHeap.ValueKind.function_ then
            defineMethodByValue reflectObj (JsHeap.nameLiteral "construct") (JsHeap.stringLiteral "construct")
                (JsHeap.functionValue reflectConstruct (JsHeap.nameLiteral "construct"))


        // ====================================================================
        // Natives core-js feature-detects and replaces (polyfill-detection cases `corejs-*`).
        // Each wrapper keeps the engine's native for the common case and adds the
        // spec behaviour the detection probes.
        // ====================================================================
        let stringProto = JsHeap.get stringCtor (JsHeap.nameLiteral "prototype")
        let functionProto = JsHeap.get (JsHeap.get globalObj (JsHeap.nameLiteral "Function")) (JsHeap.nameLiteral "prototype")
        let promiseCtor = JsHeap.get globalObj (JsHeap.nameLiteral "Promise")
        let mapCtor = JsHeap.get globalObj (JsHeap.nameLiteral "Map")
        let numberCtor = JsHeap.get globalObj (JsHeap.nameLiteral "Number")
        let regExpCtor = JsHeap.get globalObj (JsHeap.nameLiteral "RegExp")
        let matchSymbol = JsHeap.get symbolCtor (JsHeap.nameLiteral "match")
        let speciesSymbol = JsHeap.get symbolCtor (JsHeap.nameLiteral "species")
        let spreadableSymbol = JsHeap.get symbolCtor (JsHeap.nameLiteral "isConcatSpreadable")
        let originalArrayFrom = JsHeap.get arrayCtor (JsHeap.nameLiteral "from")
        let originalIsArray = JsHeap.get arrayCtor (JsHeap.nameLiteral "isArray")
        let originalAssign = JsHeap.get objectCtor (JsHeap.nameLiteral "assign")
        let originalPropertyIsEnumerable =
            JsHeap.get (JsHeap.get objectCtor (JsHeap.nameLiteral "prototype")) (JsHeap.nameLiteral "propertyIsEnumerable")
        let originalReflectSet =
            if isObjectLike reflectObj then JsHeap.get reflectObj (JsHeap.nameLiteral "set") else JsHeap.undefined()
        let mapProto = if isObjectLike mapCtor then JsHeap.get mapCtor (JsHeap.nameLiteral "prototype") else JsHeap.undefined()
        let originalMapGet = if isObjectLike mapProto then JsHeap.get mapProto (JsHeap.nameLiteral "get") else JsHeap.undefined()
        let originalMapSet = if isObjectLike mapProto then JsHeap.get mapProto (JsHeap.nameLiteral "set") else JsHeap.undefined()

        let numberPrototype = JsHeap.get (JsHeap.get globalObj (JsHeap.nameLiteral "Number")) (JsHeap.nameLiteral "prototype")
        let booleanPrototype = JsHeap.get (JsHeap.get globalObj (JsHeap.nameLiteral "Boolean")) (JsHeap.nameLiteral "prototype")
        let symbolPrototype =
            if isObjectLike symbolCtor then JsHeap.get symbolCtor (JsHeap.nameLiteral "prototype") else JsHeap.undefined()
        let objectPrototype = JsHeap.get objectCtor (JsHeap.nameLiteral "prototype")
        // %Array.prototype.values%: an Arguments object's own @@iterator.
        let arrayValuesIntrinsic = JsHeap.get arrayProto (JsHeap.nameLiteral "values")
        let iteratorKey = JsHeap.symbolKey (JsHeap.get symbolCtor (JsHeap.nameLiteral "iterator"))

        let rec truthyValue (value: JsHeap.Value) =
            let kind = JsHeap.kind value
            if kind = JsHeap.ValueKind.undefined || kind = JsHeap.ValueKind.null_ || kind = JsHeap.ValueKind.false_ then false
            elif kind = JsHeap.ValueKind.string then JsHeap.stringLength value <> 0L
            elif kind = JsHeap.ValueKind.number then
                let bits = JsHeap.float64Bits value
                let expMask = 9218868437227405312L
                let isNaN = (bits &&& expMask) = expMask && (bits &&& 4503599627370495L) <> 0L
                (bits &&& 9223372036854775807L) <> 0L && not isNaN
            else true

        /// `new C(length)` through Reflect.construct.
        and constructWithLength (ctor: JsHeap.Value) (length: int64) =
            let args = JsHeap.newArray 0L
            JsHeap.arrayPush args (JsHeap.int length) |> ignore
            JsHeap.call2 originalReflectConstruct (JsHeap.undefined()) ctor args

        /// Array.of: generic in `this` (a constructor other than Array builds the result).
        and arrayOf (thisArg: JsHeap.Value) (_first: JsHeap.Value) =
            let args = JsArgs.current()
            let count = JsArgs.count args
            if JsHeap.kind thisArg = JsHeap.ValueKind.function_ && thisArg <> arrayCtor then
                let result = constructWithLength thisArg count
                let mutable i = 0L
                while i < count do
                    JsHeap.setByValue result (JsHeap.int i) (JsArgs.at args i) |> ignore
                    i <- i + 1L
                JsHeap.set result (JsHeap.nameLiteral "length") (JsHeap.int count) |> ignore
                result
            else
                let result = JsHeap.newArray 0L
                let mutable i = 0L
                while i < count do
                    JsHeap.arrayPush result (JsArgs.at args i) |> ignore
                    i <- i + 1L
                result

        // ---- Array.prototype.concat: @@isConcatSpreadable and @@species ----

        and isConcatSpreadable (value: JsHeap.Value) =
            if isObjectLike value then
                let spreadable = JsHeap.getByValue value spreadableSymbol
                if isUndefined spreadable then isArrayValue value else truthyValue spreadable
            else
                false

        /// Get(obj, key) for a key held as a value, running a getter (the by-value read
        /// answers an accessor property with its accessor pair).
        and getWithAccessors (obj: JsHeap.Value) (key: JsHeap.Value) =
            let mutable holder = obj
            let mutable descriptor = JsHeap.undefined()
            while isObjectLike holder && isUndefined descriptor do
                descriptor <- JsHeap.getOwnPropertyDescriptor holder key
                if isUndefined descriptor then
                    holder <- JsHeap.prototypeOf holder
            if not (isObjectLike descriptor) then JsHeap.undefined()
            else
                let getter = JsHeap.get descriptor (JsHeap.nameLiteral "get")
                if JsHeap.kind getter = JsHeap.ValueKind.function_ then JsHeap.call0 getter obj
                else JsHeap.get descriptor (JsHeap.nameLiteral "value")

        /// ArraySpeciesCreate(original, 0).
        and concatTarget (original: JsHeap.Value) =
            if isArrayValue original then
                let ctor = JsHeap.getInvokingAccessors original (JsHeap.nameLiteral "constructor")
                if ctor = arrayCtor || not (isObjectLike ctor) then
                    JsHeap.newArray 0L
                else
                    let species = getWithAccessors ctor speciesSymbol
                    if JsHeap.kind species = JsHeap.ValueKind.function_ && species <> arrayCtor then constructWithLength species 0L
                    else JsHeap.newArray 0L
            else
                JsHeap.newArray 0L

        /// Concat spreads a proxy of an array too; only storage operations require ordinaryArray.
        and isArrayValue (value: JsHeap.Value) =
            if JsHeap.kind value = JsHeap.ValueKind.object then
                JsHeap.call1 originalIsArray (JsHeap.undefined()) value = JsHeap.bool true
            else ordinaryArray value

        /// The Arguments object of a function call, made in place from its arguments
        /// array (Ast.Intrinsic.MakeArguments): [[Prototype]] %Object.prototype%, no
        /// Array (HiddenSlot.argumentsObject), own @@iterator %Array.prototype.values%
        /// and own `callee`: the function (writable, configurable, not enumerable), or for
        /// a strict function an accessor whose getter and setter are %ThrowTypeError%.
        and makeArguments (_thisArg: JsHeap.Value) (array: JsHeap.Value) (callee: JsHeap.Value) (strict: JsHeap.Value) =
            if JsHeap.kind array = JsHeap.ValueKind.array then
                JsHeap.setPrototype array objectPrototype |> ignore
                JsHeap.hiddenSet array JsHeap.HiddenSlot.argumentsObject (JsHeap.int 1L) |> ignore
                // An array's own non-index properties live on its companion, which the
                // hidden-slot write above created. Writable, configurable, not
                // enumerable (5): shared transitions, no shape per call.
                JsHeap.defineOwnDataWithFlags array iteratorKey arrayValuesIntrinsic 5L |> ignore
                if strict = JsHeap.bool true then
                    let intrinsics = JsHeap.runtimeContextGet JsHeap.RuntimeContextSlot.iteratorIntrinsics
                    let descriptor = JsHeap.arrayGet intrinsics JsHeap.IteratorIntrinsic.strictCalleeDescriptor
                    JsHeap.defineProperty array (JsHeap.stringLiteral "callee") descriptor |> ignore
                else
                    JsHeap.defineOwnDataWithFlags array (JsHeap.stringLiteral "callee") callee 5L |> ignore
            JsHeap.undefined()

        /// %ThrowTypeError%.
        and throwTypeErrorIntrinsic (_thisArg: JsHeap.Value) =
            JsHeap.throwValue (typeError (JsHeap.stringLiteral "'caller', 'callee', and 'arguments' properties may not be accessed on strict mode functions or the arguments objects for calls to them"))

        and concatAppend (target: JsHeap.Value) (next: int64) (item: JsHeap.Value) =
            if isConcatSpreadable item then
                let len = lengthOf item
                let mutable k = 0L
                while k < len do
                    if hasIndex item k then
                        JsHeap.setByValue target (JsHeap.int (next + k)) (JsHeap.getByValue item (JsHeap.int k)) |> ignore
                    k <- k + 1L
                next + len
            else
                JsHeap.setByValue target (JsHeap.int next) item |> ignore
                next + 1L

        /// ArraySpeciesCreate(original, length) for an array `original` (ArrayRuntime asks
        /// only when it cannot tell that the result is a plain array): the array the
        /// species constructor made, or undefined when it is %Array% or absent.
        and arraySpeciesCreate (_thisArg: JsHeap.Value) (original: JsHeap.Value) (lengthArg: JsHeap.Value) =
            let ctor0 = JsHeap.getInvokingAccessors original (JsHeap.nameLiteral "constructor")
            let ctor =
                if isObjectLike ctor0 then
                    let species = getWithAccessors ctor0 speciesSymbol
                    if JsHeap.kind species = JsHeap.ValueKind.null_ then JsHeap.undefined() else species
                else ctor0
            if isUndefined ctor || ctor = arrayCtor then JsHeap.undefined()
            elif JsHeap.kind ctor <> JsHeap.ValueKind.function_ then
                JsHeap.throwValue (typeError (JsHeap.stringLiteral "object.constructor[Symbol.species] is not a constructor"))
            else constructWithLength ctor (JsHeap.intValue lengthArg)

        /// Array.from with a `this` that is a constructor other than Array (a subclass):
        /// the elements as Array.from collects them, stored into `new C()`.
        and arrayFrom (thisArg: JsHeap.Value) (items: JsHeap.Value) =
            let args = JsArgs.current()
            let mapper = JsArgs.at args 1L
            let mapThis = JsArgs.at args 2L
            let plain = JsHeap.call3 originalArrayFrom arrayCtor items mapper mapThis
            if JsHeap.kind thisArg = JsHeap.ValueKind.function_ && thisArg <> arrayCtor then
                let result = JsHeap.call2 originalReflectConstruct (JsHeap.undefined()) thisArg (JsHeap.newArray 0L)
                let len = JsHeap.arrayLength plain
                let mutable i = 0L
                while i < len do
                    JsHeap.setByValue result (JsHeap.int i) (JsHeap.arrayGetIndex plain i) |> ignore
                    i <- i + 1L
                JsHeap.set result (JsHeap.nameLiteral "length") (JsHeap.int len) |> ignore
                result
            else
                plain

        /// The generic Array.prototype.concat (IsConcatSpreadable, ArraySpeciesCreate):
        /// what the native in ArrayRuntime calls when its fast test declines.
        and arrayConcat (thisArg: JsHeap.Value) (_first: JsHeap.Value) =
            let args = JsArgs.current()
            let count = JsArgs.count args
            let source = requireObjectCoercible thisArg
            let target = concatTarget source
            let mutable next = concatAppend target 0L source
            let mutable j = 0L
            while j < count do
                next <- concatAppend target next (JsArgs.at args j)
                j <- j + 1L
            // Trailing holes of the last operand, and a target that is not an array.
            if JsHeap.kind target <> JsHeap.ValueKind.array || JsHeap.arrayLength target <> next then
                JsHeap.set target (JsHeap.nameLiteral "length") (JsHeap.int next) |> ignore
            target

        // ---- Object.assign: symbol keys, and enumerability checked when a key is copied ----

        /// CopyDataProperties(target, source) for object spread `{...source}`: every own
        /// enumerable property of source becomes an own data property of target
        /// (CreateDataProperty: a setter or a read-only property up target's prototype
        /// chain is never consulted). A source with no accessor (objectAssignSourcePlainFast)
        /// runs no page code while it is read, so its string keys need no re-check.
        and copyDataProperties (_thisArg: JsHeap.Value) (target: JsHeap.Value) (source: JsHeap.Value) =
            // The usual pair: nothing up target's chain a store could run or be refused
            // by, and a source with no accessor - plain stores are definitions then.
            if JsHeap.objectAssignTargetPlainFast target && JsHeap.objectAssignSourcePlainFast source then
                JsHeap.objectAssignNative target source |> ignore
            elif isObjectLike source then
                let sourcePlain = JsHeap.objectAssignSourcePlainFast source
                let keys = JsHeap.ownEnumerableStringKeys source
                let keyCount = JsHeap.arrayLength keys
                let mutable k = 0L
                while k < keyCount do
                    let key = JsHeap.arrayGetIndex keys k
                    // A getter run for an earlier key may have changed this one.
                    if sourcePlain || k = 0L || JsHeap.call1 originalPropertyIsEnumerable source key = JsHeap.bool true then
                        JsHeap.defineOwnDataByValue target key (JsHeap.getOwnValueByKey source key) |> ignore
                    k <- k + 1L
                // Read when called: Object.getOwnPropertySymbols is installed after this
                // runtime (SymbolRuntime).
                let getOwnPropertySymbols = JsHeap.get objectCtor (JsHeap.nameLiteral "getOwnPropertySymbols")
                if JsHeap.kind getOwnPropertySymbols = JsHeap.ValueKind.function_ then
                    let symbols = JsHeap.call1 getOwnPropertySymbols (JsHeap.undefined()) source
                    if JsHeap.kind symbols = JsHeap.ValueKind.array then
                        let symbolCount = JsHeap.arrayLength symbols
                        let mutable j = 0L
                        while j < symbolCount do
                            let symbol = JsHeap.arrayGetIndex symbols j
                            if JsHeap.call1 originalPropertyIsEnumerable source symbol = JsHeap.bool true then
                                // Defined by its property key string ("@@s<id>").
                                JsHeap.defineOwnDataByValue target (JsHeap.symbolKey symbol) (JsHeap.getByValue source symbol) |> ignore
                            j <- j + 1L
            elif JsHeap.kind source = JsHeap.ValueKind.string then
                // A string's indices.
                let len = JsHeap.stringLength source
                let mutable i = 0L
                while i < len do
                    JsHeap.defineOwnDataByValue target (JsHeap.toString (JsHeap.int i)) (JsHeap.stringSlice source i 1L) |> ignore
                    i <- i + 1L
            target

        /// An object literal's `__proto__: value` (B.3.1 __proto__ Property Names in Object
        /// Initializers): an object or null becomes the literal's [[Prototype]].
        and objectLiteralProto (_thisArg: JsHeap.Value) (target: JsHeap.Value) (value: JsHeap.Value) =
            if isObjectLike value || JsHeap.kind value = JsHeap.ValueKind.null_ then
                JsHeap.setPrototype target value |> ignore
            target

        /// HasBinding of an object environment record (`with (obj)`, Ast.Intrinsic.WithHasBinding):
        /// HasProperty(obj, name), unless obj[@@unscopables] is an object whose `name` is truthy.
        and withHasBinding (_thisArg: JsHeap.Value) (obj: JsHeap.Value) (name: JsHeap.Value) =
            if not (JsHeap.hasByValue obj name = JsHeap.bool true) then JsHeap.bool false
            else
                let intrinsics = JsHeap.runtimeContextGet JsHeap.RuntimeContextSlot.iteratorIntrinsics
                let symbol = JsHeap.arrayGet intrinsics JsHeap.IteratorIntrinsic.unscopablesSymbol
                if isUndefined symbol then JsHeap.bool true
                else
                    let unscopables = JsHeap.getByStringInvokingAccessors obj symbol
                    if not (isObjectLike unscopables) then JsHeap.bool true
                    else
                        let blocked = JsHeap.getByStringInvokingAccessors unscopables name
                        JsHeap.bool (not (truthyValue blocked))

        /// ToObject of a primitive (not undefined / null): a wrapper holding it, with the
        /// prototype of its type as installed; an object is itself.
        and toObject (_thisArg: JsHeap.Value) (value: JsHeap.Value) =
            let kind = JsHeap.kind value
            let proto =
                if kind = JsHeap.ValueKind.number then numberPrototype
                elif kind = JsHeap.ValueKind.string then JsHeap.intrinsicStringPrototype()
                elif kind = JsHeap.ValueKind.true_ || kind = JsHeap.ValueKind.false_ then booleanPrototype
                // Both Symbols and RegExps have kind `other`. A RegExp is
                // already an object; wrapping it loses its indexed properties.
                elif kind = JsHeap.ValueKind.other && JsHeap.isRegex value <> JsHeap.bool true then symbolPrototype
                elif kind = JsHeap.ValueKind.bigint then JsHeap.runtimeContextGet JsHeap.RuntimeContextSlot.bigIntPrototype
                else JsHeap.undefined()
            if isUndefined proto then value
            else
                let wrapper = JsHeap.newObjectWithPrototype proto
                JsHeap.hiddenSet wrapper JsHeap.HiddenSlot.primitiveValue value |> ignore
                if kind = JsHeap.ValueKind.string then
                    let descriptor = JsHeap.newObjectWithPrototype (JsHeap.null_())
                    JsHeap.defineOwnData descriptor (JsHeap.nameLiteral "value") (JsHeap.int (JsHeap.stringLength value)) |> ignore
                    JsHeap.defineOwnData descriptor (JsHeap.nameLiteral "writable") (JsHeap.bool false) |> ignore
                    JsHeap.defineOwnData descriptor (JsHeap.nameLiteral "enumerable") (JsHeap.bool false) |> ignore
                    JsHeap.defineOwnData descriptor (JsHeap.nameLiteral "configurable") (JsHeap.bool false) |> ignore
                    JsHeap.defineProperty wrapper (JsHeap.stringLiteral "length") descriptor |> ignore
                wrapper

        /// The indexed storage primitive accepts only Arrays. Array.prototype.push
        /// also accepts objects with ordinary indexed properties and a length.
        and arrayPush (receiver: JsHeap.Value) =
            let args = JsArgs.current()
            let count = JsArgs.count args
            if ordinaryArray receiver && count > 0L then
                let mutable result = JsHeap.undefined()
                let mutable i = 0L
                while i < count do
                    result <- JsHeap.arrayPush receiver (JsArgs.at args i)
                    i <- i + 1L
                result
            else
                let target = toObject (JsHeap.undefined()) (requireObjectCoercible receiver)
                let len = arrayLikeLength target
                let nextLength = len + count
                if nextLength > 9007199254740991L then
                    JsHeap.throwValue (typeError (JsHeap.stringLiteral "Array.prototype.push exceeds the maximum length"))
                else
                    let mutable i = 0L
                    while i < count do
                        let key = JsHeap.toString (indexNumber (len + i))
                        if JsHeap.call3 originalReflectSet (JsHeap.undefined()) target key (JsArgs.at args i) <> JsHeap.bool true then
                            JsHeap.throwValue (typeError (JsHeap.stringLiteral "Array.prototype.push could not set an item")) |> ignore
                        i <- i + 1L
                    let result = indexNumber nextLength
                    if JsHeap.call3 originalReflectSet (JsHeap.undefined()) target (JsHeap.stringLiteral "length") result <> JsHeap.bool true then
                        JsHeap.throwValue (typeError (JsHeap.stringLiteral "Array.prototype.push could not set length"))
                    else result

        /// The TypeError of a strict-mode assignment or delete the object refused: `this` is
        /// the reason (obj_set_strict_reason: 2 an accessor without a setter, 3 a read-only
        /// property, 4 a new property on an object that is not extensible, 5 a property
        /// created on a primitive; 6 a delete of a non-configurable property).
        and strictFailure (reason: JsHeap.Value) (key: JsHeap.Value) (obj: JsHeap.Value) =
            let keyKind = JsHeap.kind key
            let keyText =
                if keyKind = JsHeap.ValueKind.string || keyKind = JsHeap.ValueKind.number then JsHeap.toString key
                elif keyKind = JsHeap.ValueKind.undefined then JsHeap.stringLiteral "<computed>"
                else JsHeap.stringLiteral "Symbol()"
            let objKind = JsHeap.kind obj
            let objText =
                if objKind = JsHeap.ValueKind.array then JsHeap.stringLiteral "[object Array]"
                elif objKind = JsHeap.ValueKind.function_ then JsHeap.stringLiteral "#<Function>"
                else JsHeap.stringLiteral "#<Object>"
            let primitiveType =
                if objKind = JsHeap.ValueKind.number then JsHeap.stringLiteral "number"
                elif objKind = JsHeap.ValueKind.string then JsHeap.stringLiteral "string"
                elif objKind = JsHeap.ValueKind.true_ || objKind = JsHeap.ValueKind.false_ then JsHeap.stringLiteral "boolean"
                elif objKind = JsHeap.ValueKind.bigint then JsHeap.stringLiteral "bigint"
                else JsHeap.stringLiteral "symbol"
            // Only reason 5 has a primitive base; converting an object here would run its
            // toString (or a proxy's traps) while building the message.
            let primitiveText =
                if objKind = JsHeap.ValueKind.other then JsHeap.stringLiteral "Symbol()"
                elif reason = JsHeap.int 5L then JsHeap.toString obj
                else JsHeap.stringLiteral ""
            let message =
                if reason = JsHeap.int 2L then
                    JsHeap.concat (JsHeap.concat (JsHeap.concat (JsHeap.concat (JsHeap.stringLiteral "Cannot set property ") keyText) (JsHeap.stringLiteral " of ")) objText) (JsHeap.stringLiteral " which has only a getter")
                elif reason = JsHeap.int 3L then
                    JsHeap.concat (JsHeap.concat (JsHeap.concat (JsHeap.concat (JsHeap.stringLiteral "Cannot assign to read only property '") keyText) (JsHeap.stringLiteral "' of object '")) objText) (JsHeap.stringLiteral "'")
                elif reason = JsHeap.int 4L then
                    JsHeap.concat (JsHeap.concat (JsHeap.stringLiteral "Cannot add property ") keyText) (JsHeap.stringLiteral ", object is not extensible")
                elif reason = JsHeap.int 5L then
                    JsHeap.concat (JsHeap.concat (JsHeap.concat (JsHeap.concat (JsHeap.stringLiteral "Cannot create property '") keyText) (JsHeap.stringLiteral "' on ")) primitiveType) (JsHeap.concat (JsHeap.concat (JsHeap.stringLiteral " '") primitiveText) (JsHeap.stringLiteral "'"))
                else
                    JsHeap.concat (JsHeap.concat (JsHeap.concat (JsHeap.stringLiteral "Cannot delete property '") keyText) (JsHeap.stringLiteral "' of ")) objText
            JsHeap.throwValue (typeError message)

        and objectAssign (_thisArg: JsHeap.Value) (target: JsHeap.Value) (_firstSource: JsHeap.Value) =
            let args = JsArgs.current()
            let count = JsArgs.count args
            if not (usable target) then
                JsHeap.throwValue (typeError (JsHeap.stringLiteral "Cannot convert undefined or null to object"))
            else
                let receiver = if isObjectLike target then target else JsHeap.call1 objectCtor (JsHeap.undefined()) target
                let targetPlain = JsHeap.objectAssignTargetPlainFast receiver
                let mutable i = 1L
                while i < count do
                    let source = JsArgs.at args i
                    // The usual pair - ordinary objects, nothing that runs page code,
                    // no symbol key - is the native copy (a few loads decide).
                    if targetPlain && JsHeap.objectAssignSourcePlainFast source then
                        JsHeap.objectAssignNative receiver source |> ignore
                    elif isObjectLike source then
                        let keys = JsHeap.ownEnumerableStringKeys source
                        let keyCount = JsHeap.arrayLength keys
                        let mutable k = 0L
                        while k < keyCount do
                            let key = JsHeap.arrayGetIndex keys k
                            // A getter run for an earlier key may have changed this one.
                            if k = 0L || JsHeap.call1 originalPropertyIsEnumerable source key = JsHeap.bool true then
                                JsHeap.setByValue receiver key (JsHeap.getOwnValueByKey source key) |> ignore
                            k <- k + 1L
                        if JsHeap.kind originalGetOwnPropertySymbols = JsHeap.ValueKind.function_ then
                            let symbols = JsHeap.call1 originalGetOwnPropertySymbols (JsHeap.undefined()) source
                            if JsHeap.kind symbols = JsHeap.ValueKind.array then
                                let symbolCount = JsHeap.arrayLength symbols
                                let mutable j = 0L
                                while j < symbolCount do
                                    let symbol = JsHeap.arrayGetIndex symbols j
                                    if JsHeap.call1 originalPropertyIsEnumerable source symbol = JsHeap.bool true then
                                        JsHeap.setByValue receiver symbol (JsHeap.getByValue source symbol) |> ignore
                                    j <- j + 1L
                    elif usable source then
                        // A primitive source (a string's indices): the native copy.
                        JsHeap.call2 originalAssign (JsHeap.undefined()) receiver source |> ignore
                    i <- i + 1L
                receiver

        // ---- Reflect.set with a receiver (OrdinarySetWithOwnDescriptor) ----

        /// A typed array's canonical numeric key (CanonicalNumericIndexString): -1 when
        /// `holder` is no typed array or `key` no such string, -2 for a key that is no valid
        /// integer index of it, 0 for a valid one. (The native own-property lookup this
        /// runtime uses does not see typed-array elements.)
        and typedArrayKeyState (holder: JsHeap.Value) (key: JsHeap.Value) =
            let keyKind = JsHeap.kind key
            if keyKind = JsHeap.ValueKind.other then -1L
            elif JsHeap.kind (JsHeap.hiddenGet holder JsHeap.HiddenSlot.typedArrayBuffer) <> JsHeap.ValueKind.object then -1L
            else
                let text = if keyKind = JsHeap.ValueKind.string then key else JsHeap.toString key
                if JsHeap.strictEquals text (JsHeap.stringLiteral "-0") = JsHeap.bool true then -2L
                else
                    let number = JsHeap.call1 numberCtor (JsHeap.undefined()) text
                    if JsHeap.strictEquals (JsHeap.toString number) text <> JsHeap.bool true then -1L
                    else
                        let bits = JsHeap.float64Bits number
                        let whole = Float.toInt bits
                        let length = JsHeap.getInvokingAccessors holder (JsHeap.nameLiteral "length")
                        if Float.fromInt whole = bits && whole >= 0L && JsHeap.kind length = JsHeap.ValueKind.number
                           && whole < Float.toInt (JsHeap.float64Bits length) then 0L
                        else -2L

        and reflectSet (_thisArg: JsHeap.Value) (target: JsHeap.Value) (key: JsHeap.Value) (value: JsHeap.Value) (receiver: JsHeap.Value) =
            if not (isObjectLike target) then
                JsHeap.throwValue (typeError (JsHeap.stringLiteral "Reflect.set called on non-object"))
            elif JsArgs.count (JsArgs.current()) < 4L || receiver = target then
                JsHeap.call3 originalReflectSet (JsHeap.undefined()) target key value
            else
                // ToPropertyKey: a number key is its string.
                let key = if JsHeap.kind key = JsHeap.ValueKind.number then JsHeap.toString key else key
                let mutable holder = target
                let mutable descriptor = JsHeap.undefined()
                let mutable typedState = -1L
                while isObjectLike holder && isUndefined descriptor && typedState = -1L do
                    descriptor <- JsHeap.getOwnPropertyDescriptor holder key
                    if isUndefined descriptor then
                        typedState <- typedArrayKeyState holder key
                        if typedState = -1L then holder <- JsHeap.prototypeOf holder
                let typedInvalid = typedState = -2L
                // A valid index of a typed array: a writable data property.
                let found = isObjectLike descriptor
                let writable = if found then JsHeap.get descriptor (JsHeap.nameLiteral "writable") else JsHeap.bool true
                if typedInvalid then
                    // A typed array's [[Set]] for a canonical numeric key that is no valid
                    // index of it: true, nothing stored (on the receiver neither).
                    JsHeap.bool true
                elif found && isUndefined writable then
                    // An accessor: its setter runs with the receiver.
                    let setter = JsHeap.get descriptor (JsHeap.nameLiteral "set")
                    if JsHeap.kind setter = JsHeap.ValueKind.function_ then
                        JsHeap.call1 setter receiver value |> ignore
                        JsHeap.bool true
                    else
                        JsHeap.bool false
                elif writable = JsHeap.bool false || not (isObjectLike receiver) then
                    JsHeap.bool false
                else
                    let existing = JsHeap.call2 originalReflectGopd reflectObj receiver key
                    if isObjectLike existing then
                        if JsHeap.get existing (JsHeap.nameLiteral "writable") = JsHeap.bool true then
                            let valueDesc = JsHeap.newObject()
                            JsHeap.defineOwnData valueDesc (JsHeap.nameLiteral "value") value |> ignore
                            JsHeap.call3 originalReflectDefineProperty reflectObj receiver key valueDesc
                        else
                            // Read-only, or an accessor on the receiver.
                            JsHeap.bool false
                    else
                        let fullDesc = JsHeap.newObject()
                        JsHeap.defineOwnData fullDesc (JsHeap.nameLiteral "value") value |> ignore
                        JsHeap.defineOwnData fullDesc (JsHeap.nameLiteral "writable") (JsHeap.bool true) |> ignore
                        JsHeap.defineOwnData fullDesc (JsHeap.nameLiteral "enumerable") (JsHeap.bool true) |> ignore
                        JsHeap.defineOwnData fullDesc (JsHeap.nameLiteral "configurable") (JsHeap.bool true) |> ignore
                        JsHeap.call3 originalReflectDefineProperty reflectObj receiver key fullDesc

        // ---- Function.prototype[Symbol.hasInstance] (OrdinaryHasInstance) ----

        and functionHasInstance (thisArg: JsHeap.Value) (value: JsHeap.Value) =
            if JsHeap.kind thisArg <> JsHeap.ValueKind.function_ || not (isObjectLike value) then
                JsHeap.bool false
            else
                let prototype = JsHeap.getInvokingAccessors thisArg (JsHeap.nameLiteral "prototype")
                if not (isObjectLike prototype) then
                    JsHeap.throwValue (typeError (JsHeap.stringLiteral "Function has non-object prototype in instanceof check"))
                else
                    let mutable current = JsHeap.prototypeOf value
                    while isObjectLike current && current <> prototype do
                        current <- JsHeap.prototypeOf current
                    JsHeap.bool (current = prototype)

        // ---- Object.groupBy / Map.groupBy ----

        and groupItems (items: JsHeap.Value) (callback: JsHeap.Value) =
            if JsHeap.kind callback <> JsHeap.ValueKind.function_ then
                JsHeap.throwValue (typeError (JsHeap.stringLiteral "callback is not a function"))
            elif JsHeap.kind items = JsHeap.ValueKind.array then
                items
            else
                JsHeap.call1 originalArrayFrom arrayCtor (requireObjectCoercible items)

        and objectGroupBy (_thisArg: JsHeap.Value) (items: JsHeap.Value) (callback: JsHeap.Value) =
            let list = groupItems items callback
            let result = JsHeap.newObjectWithPrototype (JsHeap.null_())
            let len = JsHeap.arrayLength list
            let mutable i = 0L
            while i < len do
                let value = JsHeap.arrayGetIndex list i
                let rawKey = JsHeap.call2 callback (JsHeap.undefined()) value (JsHeap.int i)
                let rawKind = JsHeap.kind rawKey
                // A string or a symbol is a property key as it is.
                let key = if rawKind = JsHeap.ValueKind.string || rawKind = JsHeap.ValueKind.other then rawKey else JsHeap.toString rawKey
                let existing = JsHeap.getByValue result key
                if JsHeap.kind existing = JsHeap.ValueKind.array then
                    JsHeap.arrayPush existing value |> ignore
                else
                    let group = JsHeap.newArray 0L
                    JsHeap.arrayPush group value |> ignore
                    JsHeap.setByValue result key group |> ignore
                i <- i + 1L
            result

        and mapGroupBy (_thisArg: JsHeap.Value) (items: JsHeap.Value) (callback: JsHeap.Value) =
            let list = groupItems items callback
            let result = JsHeap.call2 originalReflectConstruct (JsHeap.undefined()) mapCtor (JsHeap.newArray 0L)
            let len = JsHeap.arrayLength list
            let mutable i = 0L
            while i < len do
                let value = JsHeap.arrayGetIndex list i
                let key = JsHeap.call2 callback (JsHeap.undefined()) value (JsHeap.int i)
                let existing = JsHeap.call1 originalMapGet result key
                if JsHeap.kind existing = JsHeap.ValueKind.array then
                    JsHeap.arrayPush existing value |> ignore
                else
                    let group = JsHeap.newArray 0L
                    JsHeap.arrayPush group value |> ignore
                    JsHeap.call2 originalMapSet result key group |> ignore
                i <- i + 1L
            result

        // ---- Promise.try ----

        and promiseTry (thisArg: JsHeap.Value) (callback: JsHeap.Value) =
            let args = JsArgs.current()
            let count = JsArgs.count args
            let ctor = if JsHeap.kind thisArg = JsHeap.ValueKind.function_ then thisArg else promiseCtor
            let list = JsHeap.newArray 0L
            let mutable i = 1L
            while i < count do
                JsHeap.arrayPush list (JsArgs.at args i) |> ignore
                i <- i + 1L
            let result = JsHeap.callProtected callback (JsHeap.undefined()) list
            if JsHeap.hasException() then
                JsHeap.call1 (JsHeap.get ctor (JsHeap.nameLiteral "reject")) ctor (JsHeap.takeException())
            else
                JsHeap.call1 (JsHeap.get ctor (JsHeap.nameLiteral "resolve")) ctor result

        // ---- RegExp.escape ----

        and hexDigitUnit (value: int64) =
            JsHeap.stringFromCodeUnit (if value < 10L then 48L + value else 87L + value)

        and escapedCodeUnit (code: int64) =
            if code <= 255L then
                JsHeap.concat (JsHeap.concat (JsHeap.stringLiteral "\\x") (hexDigitUnit (code >>> 4))) (hexDigitUnit (code &&& 15L))
            else
                JsHeap.concat
                    (JsHeap.concat
                        (JsHeap.concat
                            (JsHeap.concat (JsHeap.stringLiteral "\\u") (hexDigitUnit ((code >>> 12) &&& 15L)))
                            (hexDigitUnit ((code >>> 8) &&& 15L)))
                        (hexDigitUnit ((code >>> 4) &&& 15L)))
                    (hexDigitUnit (code &&& 15L))

        and isEscapeWhitespace (code: int64) =
            code = 32L || code = 160L || code = 5760L || (code >= 8192L && code <= 8202L)
            || code = 8232L || code = 8233L || code = 8239L || code = 8287L || code = 12288L || code = 65279L

        and regExpEscape (_thisArg: JsHeap.Value) (text: JsHeap.Value) =
            if JsHeap.kind text <> JsHeap.ValueKind.string then
                JsHeap.throwValue (typeError (JsHeap.stringLiteral "RegExp.escape requires a string argument"))
            else
                let len = JsHeap.stringLength text
                let mutable out = JsHeap.stringLiteral ""
                let mutable i = 0L
                while i < len do
                    let code = JsHeap.stringCharCodeAt text i
                    let alphanumeric = (code >= 48L && code <= 57L) || (code >= 65L && code <= 90L) || (code >= 97L && code <= 122L)
                    if i = 0L && alphanumeric then
                        out <- JsHeap.concat out (escapedCodeUnit code)
                    elif code = 94L || code = 36L || code = 92L || code = 46L || code = 42L || code = 43L || code = 63L
                         || code = 40L || code = 41L || code = 91L || code = 93L || code = 123L || code = 125L || code = 124L || code = 47L then
                        // SyntaxCharacter or "/": a backslash before it.
                        out <- JsHeap.concat (JsHeap.concat out (JsHeap.stringLiteral "\\")) (JsHeap.stringFromCodeUnit code)
                    elif code = 9L then out <- JsHeap.concat out (JsHeap.stringLiteral "\\t")
                    elif code = 10L then out <- JsHeap.concat out (JsHeap.stringLiteral "\\n")
                    elif code = 11L then out <- JsHeap.concat out (JsHeap.stringLiteral "\\v")
                    elif code = 12L then out <- JsHeap.concat out (JsHeap.stringLiteral "\\f")
                    elif code = 13L then out <- JsHeap.concat out (JsHeap.stringLiteral "\\r")
                    elif code = 44L || code = 45L || code = 61L || code = 60L || code = 62L || code = 35L || code = 38L
                         || code = 33L || code = 37L || code = 58L || code = 59L || code = 64L || code = 126L || code = 39L
                         || code = 96L || code = 34L || isEscapeWhitespace code then
                        out <- JsHeap.concat out (escapedCodeUnit code)
                    elif code >= 55296L && code <= 56319L && i + 1L < len
                         && JsHeap.stringCharCodeAt text (i + 1L) >= 56320L && JsHeap.stringCharCodeAt text (i + 1L) <= 57343L then
                        // A surrogate pair stays as it is.
                        out <- JsHeap.concat out (JsHeap.stringSlice text i 2L)
                        i <- i + 1L
                    elif code >= 55296L && code <= 57343L then
                        out <- JsHeap.concat out (escapedCodeUnit code)
                    else
                        out <- JsHeap.concat out (JsHeap.stringFromCodeUnit code)
                    i <- i + 1L
                out

        if JsHeap.kind originalReflectConstruct = JsHeap.ValueKind.function_ then
            defineMethodByValue arrayCtor (JsHeap.nameLiteral "of") (JsHeap.stringLiteral "of")
                (JsHeap.functionValue arrayOf (JsHeap.nameLiteral "of"))
            if JsHeap.kind originalArrayFrom = JsHeap.ValueKind.function_ then
                defineMethodByValue arrayCtor (JsHeap.nameLiteral "from") (JsHeap.stringLiteral "from")
                    (JsHeap.functionValue arrayFrom (JsHeap.nameLiteral "from"))
            if isObjectLike mapProto then
                defineMethodByValue mapCtor (JsHeap.nameLiteral "groupBy") (JsHeap.stringLiteral "groupBy")
                    (JsHeap.functionValue mapGroupBy (JsHeap.nameLiteral "groupBy"))
            // Array.prototype.concat stays the native (ArrayRuntime); what its fast test
            // declines comes here. The symbols and the Array constructor it and the
            // string search methods compare against are published the same way.
            let intrinsics = JsHeap.runtimeContextGet JsHeap.RuntimeContextSlot.iteratorIntrinsics
            if JsHeap.kind intrinsics = JsHeap.ValueKind.array then
                JsHeap.arraySet intrinsics JsHeap.IteratorIntrinsic.matchSymbol matchSymbol |> ignore
                JsHeap.arraySet intrinsics JsHeap.IteratorIntrinsic.isConcatSpreadableSymbol spreadableSymbol |> ignore
                JsHeap.arraySet intrinsics JsHeap.IteratorIntrinsic.arrayConstructor arrayCtor |> ignore
                JsHeap.arraySet intrinsics JsHeap.IteratorIntrinsic.concatGeneric
                    (JsHeap.functionValue arrayConcat (JsHeap.nameLiteral "concat")) |> ignore
                JsHeap.arraySet intrinsics JsHeap.IteratorIntrinsic.arraySpeciesCreate
                    (JsHeap.functionValue arraySpeciesCreate (JsHeap.nameLiteral "arraySpeciesCreate")) |> ignore
                JsHeap.arraySet intrinsics JsHeap.IteratorIntrinsic.copyDataProperties
                    (JsHeap.functionValue copyDataProperties (JsHeap.nameLiteral "copyDataProperties")) |> ignore
                JsHeap.arraySet intrinsics JsHeap.IteratorIntrinsic.strictFailure
                    (JsHeap.functionValue strictFailure (JsHeap.nameLiteral "strictFailure")) |> ignore
                JsHeap.arraySet intrinsics JsHeap.IteratorIntrinsic.objectLiteralProto
                    (JsHeap.functionValue objectLiteralProto (JsHeap.nameLiteral "objectLiteralProto")) |> ignore
                JsHeap.arraySet intrinsics JsHeap.IteratorIntrinsic.unscopablesSymbol
                    (JsHeap.get symbolCtor (JsHeap.nameLiteral "unscopables")) |> ignore
                JsHeap.arraySet intrinsics JsHeap.IteratorIntrinsic.withHasBinding
                    (JsHeap.functionValue withHasBinding (JsHeap.nameLiteral "withHasBinding")) |> ignore
                JsHeap.arraySet intrinsics JsHeap.IteratorIntrinsic.toObject
                    (JsHeap.functionValue toObject (JsHeap.nameLiteral "toObject")) |> ignore
                JsHeap.arraySet intrinsics JsHeap.IteratorIntrinsic.objectFreeze
                    (JsHeap.get objectCtor (JsHeap.nameLiteral "freeze")) |> ignore
                JsHeap.arraySet intrinsics JsHeap.IteratorIntrinsic.makeArguments
                    (JsHeap.functionValue makeArguments (JsHeap.nameLiteral "makeArguments")) |> ignore
                let thrower = JsHeap.functionValue throwTypeErrorIntrinsic (JsHeap.nameLiteral "")
                JsHeap.arraySet intrinsics JsHeap.IteratorIntrinsic.throwTypeError thrower |> ignore
                let strictCalleeDesc = JsHeap.newObjectWithPrototype (JsHeap.null_())
                JsHeap.defineOwnData strictCalleeDesc (JsHeap.nameLiteral "get") thrower |> ignore
                JsHeap.defineOwnData strictCalleeDesc (JsHeap.nameLiteral "set") thrower |> ignore
                JsHeap.defineOwnData strictCalleeDesc (JsHeap.nameLiteral "enumerable") (JsHeap.bool false) |> ignore
                JsHeap.defineOwnData strictCalleeDesc (JsHeap.nameLiteral "configurable") (JsHeap.bool false) |> ignore
                JsHeap.arraySet intrinsics JsHeap.IteratorIntrinsic.strictCalleeDescriptor strictCalleeDesc |> ignore
        if JsHeap.kind originalAssign = JsHeap.ValueKind.function_ then
            defineMethodByValue objectCtor (JsHeap.nameLiteral "assign") (JsHeap.stringLiteral "assign")
                (JsHeap.functionValue objectAssign (JsHeap.nameLiteral "assign"))
        defineMethodByValue objectCtor (JsHeap.nameLiteral "groupBy") (JsHeap.stringLiteral "groupBy")
            (JsHeap.functionValue objectGroupBy (JsHeap.nameLiteral "groupBy"))
        if JsHeap.kind originalReflectSet = JsHeap.ValueKind.function_ then
            defineMethodByValue reflectObj (JsHeap.nameLiteral "set") (JsHeap.stringLiteral "set")
                (JsHeap.functionValue reflectSet (JsHeap.nameLiteral "set"))
        if isObjectLike functionProto then
            defineMethodByValue functionProto (JsHeap.nameLiteral "apply") (JsHeap.stringLiteral "apply")
                (JsHeap.functionValue functionApply (JsHeap.nameLiteral "apply"))
            // Not writable, not enumerable, not configurable.
            let hasInstance = JsHeap.functionValue functionHasInstance (JsHeap.nameLiteral "[Symbol.hasInstance]")
            JsHeap.defineOwnData functionProto (JsHeap.nameLiteral "@@4") hasInstance |> ignore
            JsHeap.arraySet (JsHeap.runtimeContextGet JsHeap.RuntimeContextSlot.iteratorIntrinsics)
                JsHeap.IteratorIntrinsic.functionHasInstance hasInstance |> ignore
            JsHeap.setOwnPropertyFlagsByValue functionProto (JsHeap.stringLiteral "@@4") 0L |> ignore
        defineMethodByValue arrayProto (JsHeap.nameLiteral "push") (JsHeap.stringLiteral "push")
            (JsHeap.functionValue arrayPush (JsHeap.nameLiteral "push"))
        if isObjectLike promiseCtor then
            defineMethodByValue promiseCtor (JsHeap.nameLiteral "try") (JsHeap.stringLiteral "try")
                (JsHeap.functionValue promiseTry (JsHeap.nameLiteral "try"))
        if isObjectLike regExpCtor then
            defineMethodByValue regExpCtor (JsHeap.nameLiteral "escape") (JsHeap.stringLiteral "escape")
                (JsHeap.functionValue regExpEscape (JsHeap.nameLiteral "escape"))
        let proxyCtor = JsHeap.get globalObj (JsHeap.nameLiteral "Proxy")
        if isObjectLike proxyCtor && isObjectLike reflectObj then
            let rGet = JsHeap.get reflectObj (JsHeap.nameLiteral "get")
            let rSet = JsHeap.get reflectObj (JsHeap.nameLiteral "set")
            let rHas = JsHeap.get reflectObj (JsHeap.nameLiteral "has")
            let rDeleteProperty = JsHeap.get reflectObj (JsHeap.nameLiteral "deleteProperty")
            let rOwnKeys = JsHeap.get reflectObj (JsHeap.nameLiteral "ownKeys")
            let rGetOwnPropertyDescriptor = JsHeap.get reflectObj (JsHeap.nameLiteral "getOwnPropertyDescriptor")
            let rDefineProperty = JsHeap.get reflectObj (JsHeap.nameLiteral "defineProperty")
            let rGetPrototypeOf = JsHeap.get reflectObj (JsHeap.nameLiteral "getPrototypeOf")
            let rSetPrototypeOf = JsHeap.get reflectObj (JsHeap.nameLiteral "setPrototypeOf")
            let rIsExtensible = JsHeap.get reflectObj (JsHeap.nameLiteral "isExtensible")
            let rPreventExtensions = JsHeap.get reflectObj (JsHeap.nameLiteral "preventExtensions")
            let rApply = JsHeap.get reflectObj (JsHeap.nameLiteral "apply")
            let rConstruct = JsHeap.get reflectObj (JsHeap.nameLiteral "construct")
            let proxyRevocable (_thisArg: JsHeap.Value) (target: JsHeap.Value) (handler: JsHeap.Value) =
                let isTargetObj = isObjectLike target || JsHeap.isRegex target = JsHeap.bool true
                let isHandlerObj = isObjectLike handler || JsHeap.isRegex handler = JsHeap.bool true
                if not isTargetObj || not isHandlerObj then
                    JsHeap.throwValue (typeError (JsHeap.stringLiteral "Cannot create proxy with a non-object as target or handler"))
                else
                    // Share revocation state across all trap closures and revoke() via a heap array:
                    // [0] = revoked (bool), [1] = target, [2] = handler.
                    let state = JsHeap.newArray 3L
                    JsHeap.arraySet state 0L (JsHeap.bool false) |> ignore
                    JsHeap.arraySet state 1L target |> ignore
                    JsHeap.arraySet state 2L handler |> ignore
                    let addTrap (wrapper: JsHeap.Value) (trapLabel: JsHeap.Value) (fallbackFn: JsHeap.Value) =
                        let trapFn (_trapThis: JsHeap.Value) =
                            if JsHeap.arrayGetIndex state 0L = JsHeap.bool true then
                                JsHeap.throwValue (typeError (JsHeap.concat (JsHeap.stringLiteral "Cannot perform '") (JsHeap.concat trapLabel (JsHeap.stringLiteral "' on a proxy that has been revoked"))))
                            else
                                let callArgs = JsArgs.current()
                                let count = JsArgs.count callArgs
                                let argList = JsHeap.newArray 0L
                                let mutable i = 0L
                                while i < count do
                                    JsHeap.arrayPush argList (JsArgs.at callArgs i) |> ignore
                                    i <- i + 1L
                                let liveHandler = JsHeap.arrayGetIndex state 2L
                                let userTrap = JsHeap.getByStringInvokingAccessors liveHandler trapLabel
                                if not (usable userTrap) then
                                    JsHeap.call fallbackFn reflectObj argList
                                elif JsHeap.kind userTrap <> JsHeap.ValueKind.function_ then
                                    JsHeap.throwValue (typeError (JsHeap.stringLiteral "Proxy trap is not a function"))
                                else
                                    JsHeap.call userTrap liveHandler argList
                        JsHeap.defineOwnDataByValue wrapper trapLabel (JsHeap.functionValue trapFn (JsHeap.nameLiteral "Proxy.revocable.trap")) |> ignore
                    let wrapperHandler = JsHeap.newObjectWithPrototype (JsHeap.null_())
                    addTrap wrapperHandler (JsHeap.stringLiteral "get") rGet
                    addTrap wrapperHandler (JsHeap.stringLiteral "set") rSet
                    addTrap wrapperHandler (JsHeap.stringLiteral "has") rHas
                    addTrap wrapperHandler (JsHeap.stringLiteral "deleteProperty") rDeleteProperty
                    addTrap wrapperHandler (JsHeap.stringLiteral "ownKeys") rOwnKeys
                    addTrap wrapperHandler (JsHeap.stringLiteral "getOwnPropertyDescriptor") rGetOwnPropertyDescriptor
                    addTrap wrapperHandler (JsHeap.stringLiteral "defineProperty") rDefineProperty
                    addTrap wrapperHandler (JsHeap.stringLiteral "getPrototypeOf") rGetPrototypeOf
                    addTrap wrapperHandler (JsHeap.stringLiteral "setPrototypeOf") rSetPrototypeOf
                    addTrap wrapperHandler (JsHeap.stringLiteral "isExtensible") rIsExtensible
                    addTrap wrapperHandler (JsHeap.stringLiteral "preventExtensions") rPreventExtensions
                    addTrap wrapperHandler (JsHeap.stringLiteral "apply") rApply
                    addTrap wrapperHandler (JsHeap.stringLiteral "construct") rConstruct
                    let ctorArgs = JsHeap.newArray 0L
                    JsHeap.arrayPush ctorArgs target |> ignore
                    JsHeap.arrayPush ctorArgs wrapperHandler |> ignore
                    let proxy = JsHeap.call2 originalReflectConstruct (JsHeap.undefined()) proxyCtor ctorArgs
                    let revokeFn (_revokeThis: JsHeap.Value) =
                        JsHeap.arraySet state 0L (JsHeap.bool true) |> ignore
                        JsHeap.arraySet state 1L (JsHeap.undefined()) |> ignore
                        JsHeap.arraySet state 2L (JsHeap.undefined()) |> ignore
                        JsHeap.undefined()
                    let result = JsHeap.newObject()
                    JsHeap.defineOwnData result (JsHeap.nameLiteral "proxy") proxy |> ignore
                    JsHeap.defineOwnData result (JsHeap.nameLiteral "revoke")
                        (JsHeap.functionValue revokeFn (JsHeap.nameLiteral "revoke")) |> ignore
                    result
            defineMethodByValue proxyCtor (JsHeap.nameLiteral "revocable") (JsHeap.stringLiteral "revocable")
                (JsHeap.functionValue proxyRevocable (JsHeap.nameLiteral "revocable"))

        JsHeap.undefined()
    @>
