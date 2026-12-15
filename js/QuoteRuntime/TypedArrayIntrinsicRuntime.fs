/// GC-mode QuoteLang: the %TypedArray% intrinsic and ArrayBuffer detaching.
///
/// The nine typed-array constructors are built by ObjectDef with their own prototypes. This
/// module, installed after the other runtime modules (and before the name/length table,
/// FunctionMetaRuntime), gives them the shared parent the specification has:
///   * %TypedArray%: a function that throws when called or constructed, with `from`, `of`
///     and a `@@species` getter; every `XArray` constructor inherits from it.
///   * %TypedArray%.prototype (an ordinary object, [[Prototype]] Object.prototype) holds the
///     `buffer` / `byteLength` / `byteOffset` / `length` getters and `set` / `subarray` /
///     `slice` that were on each `XArray.prototype`, the `@@toStringTag` getter, and the
///     Array.prototype methods typed arrays used to inherit (the same functions:
///     they are generic over length and indices). Each `XArray.prototype` keeps only
///     `constructor` and `BYTES_PER_ELEMENT`.
///   * ArrayBuffer.prototype.transfer / transferToFixedLength and the `detached` getter.
///     A detached buffer has a null backing store (HiddenSlot.arrayBufferData), which every
///     view getter and byte consumer already treats as detached.
/// Typed-array instances have no own `length` / `byteLength` / `byteOffset` / `buffer` / `set` /
/// `subarray` / `slice` (Builtins initializeTypedArrayBounds and the view constructors).
module Js.QuoteLang.TypedArrayIntrinsicRuntime

open Microsoft.FSharp.Quotations
module JsArgs = Js.QuoteLang.JsArgs
module JsHeap = Js.QuoteLang.JsHeap
module Float = Js.QuoteLang.Float

let typedArrayIntrinsicQuotation : Expr<JsHeap.Value> =
    <@
        let globalObj = JsHeap.globalThis()
        let symbolCtor = JsHeap.get globalObj (JsHeap.nameLiteral "Symbol")
        let objectProto = JsHeap.get (JsHeap.get globalObj (JsHeap.nameLiteral "Object")) (JsHeap.nameLiteral "prototype")
        let arrayCtor = JsHeap.get globalObj (JsHeap.nameLiteral "Array")
        let arrayProto = JsHeap.get arrayCtor (JsHeap.nameLiteral "prototype")
        let originalArrayFrom = JsHeap.get arrayCtor (JsHeap.nameLiteral "from")
        let arrayFill = JsHeap.get arrayProto (JsHeap.nameLiteral "fill")
        let arrayCopyWithin = JsHeap.get arrayProto (JsHeap.nameLiteral "copyWithin")
        let reflectObj = JsHeap.get globalObj (JsHeap.nameLiteral "Reflect")
        let originalReflectConstruct = JsHeap.get reflectObj (JsHeap.nameLiteral "construct")
        let arrayBufferCtor = JsHeap.get globalObj (JsHeap.nameLiteral "ArrayBuffer")
        let uint8Ctor = JsHeap.get globalObj (JsHeap.nameLiteral "Uint8Array")
        let uint8Proto = JsHeap.get uint8Ctor (JsHeap.nameLiteral "prototype")
        let typedArraySet = JsHeap.get uint8Proto (JsHeap.nameLiteral "set")
        let typedArraySubarray = JsHeap.get uint8Proto (JsHeap.nameLiteral "subarray")
        let numberCtor = JsHeap.get globalObj (JsHeap.nameLiteral "Number")
        let bigIntCtor = JsHeap.get globalObj (JsHeap.nameLiteral "BigInt")
        let objectCtor = JsHeap.get globalObj (JsHeap.nameLiteral "Object")
        let originalObjectDefineProperty = JsHeap.get objectCtor (JsHeap.nameLiteral "defineProperty")
        let originalObjectGetOwnPropertyDescriptor = JsHeap.get objectCtor (JsHeap.nameLiteral "getOwnPropertyDescriptor")
        let originalReflectDefineProperty = JsHeap.get reflectObj (JsHeap.nameLiteral "defineProperty")
        let originalReflectGetOwnPropertyDescriptor = JsHeap.get reflectObj (JsHeap.nameLiteral "getOwnPropertyDescriptor")
        let originalObjectKeys = JsHeap.get objectCtor (JsHeap.nameLiteral "keys")
        let originalObjectGetOwnPropertyNames = JsHeap.get objectCtor (JsHeap.nameLiteral "getOwnPropertyNames")
        let originalReflectOwnKeys = JsHeap.get reflectObj (JsHeap.nameLiteral "ownKeys")
        let speciesSymbol = JsHeap.get symbolCtor (JsHeap.nameLiteral "species")
        let lengthDescriptor = JsHeap.getOwnPropertyDescriptor uint8Proto (JsHeap.stringLiteral "length")
        let lengthGetter = JsHeap.get lengthDescriptor (JsHeap.nameLiteral "get")


        let rec isUndefined (value: JsHeap.Value) =
            JsHeap.kind value = JsHeap.ValueKind.undefined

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

        /// Define `key` as a configurable, non-enumerable getter-only accessor.
        and defineGetter (obj: JsHeap.Value) (key: JsHeap.Value) (getter: JsHeap.Value) =
            let descriptor = JsHeap.newObject()
            JsHeap.set descriptor (JsHeap.nameLiteral "get") getter |> ignore
            JsHeap.set descriptor (JsHeap.nameLiteral "configurable") (JsHeap.bool true) |> ignore
            JsHeap.defineProperty obj key descriptor |> ignore

        /// Define a method: writable, non-enumerable, configurable.
        and defineMethod (obj: JsHeap.Value) (name: JsHeap.Name) (key: JsHeap.Value) (fn: JsHeap.Value) =
            JsHeap.defineOwnData obj name fn |> ignore
            JsHeap.setOwnPropertyFlagsByValue obj key 5L |> ignore

        /// A data property that is neither writable, enumerable nor configurable.
        and defineConstant (obj: JsHeap.Value) (name: JsHeap.Name) (key: JsHeap.Value) (value: JsHeap.Value) =
            JsHeap.defineOwnData obj name value |> ignore
            JsHeap.setOwnPropertyFlagsByValue obj key 0L |> ignore

        /// Move (or copy) an own property from one object to another, attributes and all.
        and copyOwn (source: JsHeap.Value) (target: JsHeap.Value) (key: JsHeap.Value) =
            let descriptor = JsHeap.getOwnPropertyDescriptor source key
            if isObjectLike descriptor then
                JsHeap.defineProperty target key descriptor |> ignore

        // ---- %TypedArray% ----

        and typedArrayAbstract (_thisArg: JsHeap.Value) =
            JsHeap.throwValue (typeError (JsHeap.stringLiteral "Abstract class TypedArray not directly constructable"))

        and speciesGetter (thisArg: JsHeap.Value) = thisArg

        and requireConstructor (ctor: JsHeap.Value) =
            if JsHeap.kind ctor <> JsHeap.ValueKind.function_ then
                JsHeap.throwValue (typeError (JsHeap.stringLiteral "TypedArray.from / of: this is not a constructor"))
            else ctor

        and constructWith (ctor: JsHeap.Value) (argument: JsHeap.Value) =
            let args = JsHeap.newArray 0L
            JsHeap.arrayPush args argument |> ignore
            JsHeap.call2 originalReflectConstruct (JsHeap.undefined()) ctor args

        /// TypedArrayCreate(C, [length]): `new C(length)`, which must be a typed array that is
        /// not detached and holds at least `length` elements.
        and typedArrayCreate (ctor: JsHeap.Value) (length: int64) =
            let created = constructWith ctor (JsHeap.int length)
            if not (isObjectLike created)
               || JsHeap.kind (JsHeap.hiddenGet created JsHeap.HiddenSlot.typedArrayBuffer) <> JsHeap.ValueKind.object then
                JsHeap.throwValue (typeError (JsHeap.stringLiteral "the constructor did not create a typed array"))
            else
                requireAttached created
                if typedLength created < length then
                    JsHeap.throwValue (typeError (JsHeap.stringLiteral "the constructor created a typed array that is too small"))
                else created

        /// Set target[0..] from a list of values (ToNumber each: a symbol or a BigInt throws).
        and fillFromList (target: JsHeap.Value) (list: JsHeap.Value) =
            let len = JsHeap.arrayLength list
            let mutable i = 0L
            while i < len do
                // The element write converts (ToNumber / ToBigInt) and throws on a mismatch.
                JsHeap.setByValue target (JsHeap.int i) (JsHeap.arrayGetIndex list i) |> ignore
                i <- i + 1L
            target

        /// %TypedArray%.from(source [, mapFn [, thisArg]]): the values as Array.from gives
        /// them, then TypedArrayCreate(C, len) and Set of each.
        and typedArrayFrom (thisArg: JsHeap.Value) (source: JsHeap.Value) (mapFn: JsHeap.Value) (mapThis: JsHeap.Value) =
            let ctor = requireConstructor thisArg
            if not (isUndefined mapFn) && JsHeap.kind mapFn <> JsHeap.ValueKind.function_ then
                JsHeap.throwValue (typeError (JsHeap.stringLiteral "TypedArray.from: mapFn is not callable"))
            else
                let list =
                    if isUndefined mapFn then JsHeap.call1 originalArrayFrom arrayCtor source
                    else JsHeap.call3 originalArrayFrom arrayCtor source mapFn mapThis
                fillFromList (typedArrayCreate ctor (JsHeap.arrayLength list)) list

        and typedArrayOf (thisArg: JsHeap.Value) =
            let ctor = requireConstructor thisArg
            let args = JsArgs.current()
            let count = JsArgs.count args
            let list = JsHeap.newArray 0L
            let mutable i = 0L
            while i < count do
                JsHeap.arrayPush list (JsArgs.at args i) |> ignore
                i <- i + 1L
            fillFromList (typedArrayCreate ctor count) list

        /// A typed array whose buffer was detached (its backing store is null) throws.
        and requireAttached (array: JsHeap.Value) =
            let buffer = JsHeap.hiddenGet array JsHeap.HiddenSlot.typedArrayBuffer
            if JsHeap.kind (JsHeap.hiddenGet buffer JsHeap.HiddenSlot.arrayBufferData) = JsHeap.ValueKind.null_ then
                JsHeap.throwValue (typeError (JsHeap.stringLiteral "the typed array's buffer is detached")) |> ignore

        and isBigIntArray (array: JsHeap.Value) =
            let name = JsHeap.hiddenGet array JsHeap.HiddenSlot.typedArrayCtorName
            JsHeap.kind name = JsHeap.ValueKind.string
            && (isTrue (JsHeap.strictEquals name (JsHeap.stringLiteral "BigInt64Array"))
                || isTrue (JsHeap.strictEquals name (JsHeap.stringLiteral "BigUint64Array")))

        /// ToBigInt for fill: what an element write would do, once.
        and toBigIntValue (value: JsHeap.Value) =
            let kind = JsHeap.kind value
            if kind = JsHeap.ValueKind.bigint then value
            elif kind = JsHeap.ValueKind.number || kind = JsHeap.ValueKind.undefined
                 || kind = JsHeap.ValueKind.null_ || kind = JsHeap.ValueKind.other then
                JsHeap.throwValue (typeError (JsHeap.stringLiteral "Cannot convert the value to a BigInt"))
            else JsHeap.call1 bigIntCtor (JsHeap.undefined()) value

        /// ToNumber, keeping undefined (an omitted argument) as it is.
        and toNumberOrUndefined (value: JsHeap.Value) =
            if isUndefined value then value else JsHeap.call1 numberCtor (JsHeap.undefined()) value

        /// %TypedArray%.prototype.fill: the arguments are coerced first, and coercing them
        /// may detach the buffer.
        and typedArrayFill (thisArg: JsHeap.Value) (value: JsHeap.Value) (start: JsHeap.Value) (finish: JsHeap.Value) =
            let target = requireTypedArray thisArg
            requireAttached target
            let numericValue = if isBigIntArray target then toBigIntValue value else JsHeap.call1 numberCtor (JsHeap.undefined()) value
            let startNumber = toNumberOrUndefined start
            let endNumber = toNumberOrUndefined finish
            requireAttached target
            JsHeap.call3 arrayFill target numericValue startNumber endNumber

        /// ToIntegerOrInfinity clamped to +/-2^53 (NaN -> 0).
        and toIntegerOr (fallback: int64) (value: JsHeap.Value) =
            if isUndefined value then fallback
            else
                let bits = JsHeap.float64Bits value
                let expMask = 9218868437227405312L
                let exponent = (bits &&& expMask) >>> 52
                if (bits &&& expMask) = expMask then
                    if (bits &&& 4503599627370495L) <> 0L then 0L
                    elif bits < 0L then -9007199254740992L
                    else 9007199254740992L
                elif exponent >= 1076L then
                    (if bits < 0L then -9007199254740992L else 9007199254740992L)
                else
                    Float.toInt bits

        and clampRelative (relative: int64) (len: int64) =
            if relative < 0L then (if len + relative > 0L then len + relative else 0L)
            elif relative < len then relative
            else len

        and indexNumber (index: int64) =
            if index <= 268435455L then JsHeap.int index
            else JsHeap.numberFromFloat64Bits (Float.fromInt index)

        /// %TypedArray%.prototype.copyWithin: clamp indices and copy through TypedArray.set(subarray).
        and typedArrayCopyWithin (thisArg: JsHeap.Value) (targetIndex: JsHeap.Value) (start: JsHeap.Value) (finish: JsHeap.Value) =
            let target = requireTypedArray thisArg
            requireAttached target
            let targetNumber = toNumberOrUndefined targetIndex
            let startNumber = toNumberOrUndefined start
            let endNumber = toNumberOrUndefined finish
            requireAttached target
            let len = typedLength target
            let toIdx = clampRelative (toIntegerOr 0L targetNumber) len
            let fromIdx = clampRelative (toIntegerOr 0L startNumber) len
            let finalIdx = clampRelative (toIntegerOr len endNumber) len
            let fromFinalDiff = finalIdx - fromIdx
            let lenToDiff = len - toIdx
            let count = if fromFinalDiff < lenToDiff then fromFinalDiff else lenToDiff
            if count > 0L then
                let slice = JsHeap.call2 typedArraySubarray target (indexNumber fromIdx) (indexNumber (fromIdx + count))
                JsHeap.call2 typedArraySet target slice (indexNumber toIdx) |> ignore
            target

        /// get %TypedArray%.prototype[@@toStringTag]: the kind's name for a typed array,
        /// undefined for anything else.
        and toStringTagGetter (thisArg: JsHeap.Value) =
            if not (isObjectLike thisArg) then JsHeap.undefined()
            elif JsHeap.kind (JsHeap.hiddenGet thisArg JsHeap.HiddenSlot.typedArrayBuffer) <> JsHeap.ValueKind.object then
                JsHeap.undefined()
            else
                let name = JsHeap.hiddenGet thisArg JsHeap.HiddenSlot.typedArrayCtorName
                if JsHeap.kind name = JsHeap.ValueKind.string then name else JsHeap.undefined()

        /// TypedArraySpeciesCreate: this.constructor[@@species], or the kind's constructor.
        and speciesConstructor (exemplar: JsHeap.Value) =
            let name = JsHeap.hiddenGet exemplar JsHeap.HiddenSlot.typedArrayCtorName
            let defaultCtor =
                if JsHeap.kind name = JsHeap.ValueKind.string then JsHeap.getByValue globalObj name
                else uint8Ctor
            let ctor = JsHeap.getInvokingAccessors exemplar (JsHeap.nameLiteral "constructor")
            if isUndefined ctor then defaultCtor
            elif not (isObjectLike ctor) then
                JsHeap.throwValue (typeError (JsHeap.stringLiteral "object.constructor is not an object"))
            else
                let species = getWithAccessors ctor speciesSymbol
                if isUndefined species || JsHeap.kind species = JsHeap.ValueKind.null_ then defaultCtor
                else requireConstructor species

        /// Get(obj, key) for a key held as a value, running a getter.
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

        and requireTypedArray (value: JsHeap.Value) =
            if not (isObjectLike value)
               || JsHeap.kind (JsHeap.hiddenGet value JsHeap.HiddenSlot.typedArrayBuffer) <> JsHeap.ValueKind.object then
                JsHeap.throwValue (typeError (JsHeap.stringLiteral "this is not a typed array")) |> ignore
            value

        and requireCallable (fn: JsHeap.Value) =
            if JsHeap.kind fn <> JsHeap.ValueKind.function_ then
                JsHeap.throwValue (typeError (JsHeap.stringLiteral "callback is not a function")) |> ignore
            fn

        and truthyValue (value: JsHeap.Value) =
            let kind = JsHeap.kind value
            if kind = JsHeap.ValueKind.undefined || kind = JsHeap.ValueKind.null_ || kind = JsHeap.ValueKind.false_ then false
            elif kind = JsHeap.ValueKind.string then JsHeap.stringLength value <> 0L
            elif kind = JsHeap.ValueKind.number then
                let bits = JsHeap.float64Bits value
                let expMask = 9218868437227405312L
                let isNaN = (bits &&& expMask) = expMask && (bits &&& 4503599627370495L) <> 0L
                (bits &&& 9223372036854775807L) <> 0L && not isNaN
            else true

        and typedLength (array: JsHeap.Value) =
            JsHeap.intValue (JsHeap.call0 lengthGetter array)

        /// %TypedArray%.prototype.map: a typed array of the species, not an Array.
        and typedArrayMap (thisArg: JsHeap.Value) (callback: JsHeap.Value) (callbackThis: JsHeap.Value) =
            let source = requireTypedArray thisArg
            let fn = requireCallable callback
            let len = typedLength source
            let result = constructWith (speciesConstructor source) (JsHeap.int len)
            let mutable i = 0L
            while i < len do
                let value = JsHeap.getByValue source (JsHeap.int i)
                JsHeap.setByValue result (JsHeap.int i) (JsHeap.call3 fn callbackThis value (JsHeap.int i) source) |> ignore
                i <- i + 1L
            result

        /// %TypedArray%.prototype.filter.
        and typedArrayFilter (thisArg: JsHeap.Value) (callback: JsHeap.Value) (callbackThis: JsHeap.Value) =
            let source = requireTypedArray thisArg
            let fn = requireCallable callback
            let len = typedLength source
            let kept = JsHeap.newArray 0L
            let mutable i = 0L
            while i < len do
                let value = JsHeap.getByValue source (JsHeap.int i)
                if truthyValue (JsHeap.call3 fn callbackThis value (JsHeap.int i) source) then
                    JsHeap.arrayPush kept value |> ignore
                i <- i + 1L
            constructWith (speciesConstructor source) kept

        // ---- Integer-indexed exotic objects: canonical numeric string keys ----
        // (The property builtins handle [[Get]], [[Set]], [[HasProperty]] and own flags:
        // Builtins.typedArrayKeyState. [[GetOwnProperty]] and [[DefineOwnProperty]] are
        // here, around Object / Reflect .getOwnPropertyDescriptor and .defineProperty.)

        and isTypedArrayValue (value: JsHeap.Value) =
            isObjectLike value
            && JsHeap.kind (JsHeap.hiddenGet value JsHeap.HiddenSlot.typedArrayBuffer) = JsHeap.ValueKind.object

        and isTrue (value: JsHeap.Value) = JsHeap.kind value = JsHeap.ValueKind.true_

        /// ToPropertyKey, a symbol kept as it is.
        and propertyKeyOf (key: JsHeap.Value) =
            let kind = JsHeap.kind key
            if kind = JsHeap.ValueKind.string || kind = JsHeap.ValueKind.other then key else JsHeap.toString key

        /// -1: not a canonical numeric string (an ordinary key); -2: canonical, but not a
        /// valid integer index of the typed array; else the index.
        and canonicalKeyState (array: JsHeap.Value) (key: JsHeap.Value) =
            if isTrue (JsHeap.strictEquals key (JsHeap.stringLiteral "-0")) then -2L
            else
                let number = JsHeap.call1 numberCtor (JsHeap.undefined()) key
                if not (isTrue (JsHeap.strictEquals (JsHeap.toString number) key)) then -1L
                else
                    let bits = JsHeap.float64Bits number
                    let whole = Float.toInt bits
                    if Float.fromInt whole <> bits || whole < 0L then -2L
                    elif whole < typedLength array then whole
                    else -2L

        and elementDescriptor (array: JsHeap.Value) (index: int64) =
            let descriptor = JsHeap.newObject()
            JsHeap.set descriptor (JsHeap.nameLiteral "value") (JsHeap.getByValue array (JsHeap.int index)) |> ignore
            JsHeap.set descriptor (JsHeap.nameLiteral "writable") (JsHeap.bool true) |> ignore
            JsHeap.set descriptor (JsHeap.nameLiteral "enumerable") (JsHeap.bool true) |> ignore
            JsHeap.set descriptor (JsHeap.nameLiteral "configurable") (JsHeap.bool true) |> ignore
            descriptor

        and getOwnPropertyDescriptorVia (original: JsHeap.Value) (thisValue: JsHeap.Value) (target: JsHeap.Value) (key: JsHeap.Value) =
            if not (isTypedArrayValue target) then JsHeap.call2 original thisValue target key
            else
                let propertyKey = propertyKeyOf key
                if JsHeap.kind propertyKey <> JsHeap.ValueKind.string then JsHeap.call2 original thisValue target propertyKey
                else
                    let state = canonicalKeyState target propertyKey
                    if state >= 0L then elementDescriptor target state
                    elif state = -2L then JsHeap.undefined()
                    else JsHeap.call2 original thisValue target propertyKey

        and objectGetOwnPropertyDescriptor (_thisArg: JsHeap.Value) (target: JsHeap.Value) (key: JsHeap.Value) =
            getOwnPropertyDescriptorVia originalObjectGetOwnPropertyDescriptor objectCtor target key

        and reflectGetOwnPropertyDescriptor (_thisArg: JsHeap.Value) (target: JsHeap.Value) (key: JsHeap.Value) =
            getOwnPropertyDescriptorVia originalReflectGetOwnPropertyDescriptor reflectObj target key

        /// A descriptor field: absent (undefined, `present` false) or its value.
        and descriptorHas (descriptor: JsHeap.Value) (field: JsHeap.Value) =
            isTrue (JsHeap.hasByValue descriptor field)

        /// [[DefineOwnProperty]] of a canonical numeric key: 1 defined, 0 refused.
        and defineElement (array: JsHeap.Value) (state: int64) (descriptor: JsHeap.Value) =
            if not (isObjectLike descriptor) then
                JsHeap.throwValue (typeError (JsHeap.stringLiteral "Property description must be an object")) |> ignore
            // ToPropertyDescriptor, in its order, before the index is checked.
            let hasEnumerable = descriptorHas descriptor (JsHeap.stringLiteral "enumerable")
            let enumerable = if hasEnumerable then truthyValue (JsHeap.getByValue descriptor (JsHeap.stringLiteral "enumerable")) else true
            let hasConfigurable = descriptorHas descriptor (JsHeap.stringLiteral "configurable")
            let configurable = if hasConfigurable then truthyValue (JsHeap.getByValue descriptor (JsHeap.stringLiteral "configurable")) else true
            let hasValue = descriptorHas descriptor (JsHeap.stringLiteral "value")
            let value = if hasValue then JsHeap.getByValue descriptor (JsHeap.stringLiteral "value") else JsHeap.undefined()
            let hasWritable = descriptorHas descriptor (JsHeap.stringLiteral "writable")
            let writable = if hasWritable then truthyValue (JsHeap.getByValue descriptor (JsHeap.stringLiteral "writable")) else true
            let hasGet = descriptorHas descriptor (JsHeap.stringLiteral "get")
            let getter = if hasGet then JsHeap.getByValue descriptor (JsHeap.stringLiteral "get") else JsHeap.undefined()
            if hasGet && not (isUndefined getter) && JsHeap.kind getter <> JsHeap.ValueKind.function_ then
                JsHeap.throwValue (typeError (JsHeap.stringLiteral "Getter must be a function")) |> ignore
            let hasSet = descriptorHas descriptor (JsHeap.stringLiteral "set")
            let setter = if hasSet then JsHeap.getByValue descriptor (JsHeap.stringLiteral "set") else JsHeap.undefined()
            if hasSet && not (isUndefined setter) && JsHeap.kind setter <> JsHeap.ValueKind.function_ then
                JsHeap.throwValue (typeError (JsHeap.stringLiteral "Setter must be a function")) |> ignore
            if (hasGet || hasSet) && (hasValue || hasWritable) then
                JsHeap.throwValue (typeError (JsHeap.stringLiteral "Invalid property descriptor")) |> ignore
            // The index is checked after the descriptor: a getter above may have detached it.
            let index = if state >= 0L && state < typedLength array then state else -2L
            if index < 0L || not configurable || not enumerable || hasGet || hasSet || not writable then 0L
            else
                if hasValue then JsHeap.setByValue array (JsHeap.int index) value |> ignore
                1L

        and definePropertyVia (original: JsHeap.Value) (thisValue: JsHeap.Value) (target: JsHeap.Value) (key: JsHeap.Value) (descriptor: JsHeap.Value) (reflect: bool) =
            if not (isTypedArrayValue target) then JsHeap.call3 original thisValue target key descriptor
            else
                let propertyKey = propertyKeyOf key
                if JsHeap.kind propertyKey <> JsHeap.ValueKind.string then JsHeap.call3 original thisValue target propertyKey descriptor
                else
                    let state = canonicalKeyState target propertyKey
                    if state = -1L then JsHeap.call3 original thisValue target propertyKey descriptor
                    else
                        let defined = defineElement target state descriptor
                        if reflect then JsHeap.bool (defined = 1L)
                        elif defined = 1L then target
                        else JsHeap.throwValue (typeError (JsHeap.stringLiteral "Cannot redefine property of a typed array"))

        and objectDefineProperty (_thisArg: JsHeap.Value) (target: JsHeap.Value) (key: JsHeap.Value) (descriptor: JsHeap.Value) =
            definePropertyVia originalObjectDefineProperty objectCtor target key descriptor false

        and reflectDefineProperty (_thisArg: JsHeap.Value) (target: JsHeap.Value) (key: JsHeap.Value) (descriptor: JsHeap.Value) =
            definePropertyVia originalReflectDefineProperty reflectObj target key descriptor true

        /// [[OwnPropertyKeys]]: a typed array's indices come first, as strings.
        and ownKeysVia (original: JsHeap.Value) (thisValue: JsHeap.Value) (target: JsHeap.Value) =
            let ordinary = JsHeap.call1 original thisValue target
            if not (isTypedArrayValue target) || JsHeap.kind ordinary <> JsHeap.ValueKind.array then ordinary
            else
                let length = typedLength target
                let keys = JsHeap.newArray 0L
                let mutable i = 0L
                while i < length do
                    JsHeap.arrayPush keys (JsHeap.toString (JsHeap.int i)) |> ignore
                    i <- i + 1L
                let count = JsHeap.arrayLength ordinary
                let mutable k = 0L
                while k < count do
                    JsHeap.arrayPush keys (JsHeap.arrayGetIndex ordinary k) |> ignore
                    k <- k + 1L
                keys

        and objectKeys (_thisArg: JsHeap.Value) (target: JsHeap.Value) = ownKeysVia originalObjectKeys objectCtor target

        and objectGetOwnPropertyNames (_thisArg: JsHeap.Value) (target: JsHeap.Value) =
            ownKeysVia originalObjectGetOwnPropertyNames objectCtor target

        and reflectOwnKeys (_thisArg: JsHeap.Value) (target: JsHeap.Value) = ownKeysVia originalReflectOwnKeys reflectObj target

        // ---- ArrayBuffer detaching ----

        /// The ArrayBuffer brand: a heap backing store, a host-backed lazy one, or null (detached).
        and arrayBufferState (buffer: JsHeap.Value) =
            if not (isObjectLike buffer) then 0L
            else
                let data = JsHeap.hiddenGet buffer JsHeap.HiddenSlot.arrayBufferData
                let dataKind = JsHeap.kind data
                if dataKind = JsHeap.ValueKind.array || JsHeap.bytesBlockLength data >= 0L then 1L
                elif dataKind = JsHeap.ValueKind.null_ then 2L
                elif dataKind = JsHeap.ValueKind.undefined
                     && JsHeap.kind (JsHeap.hiddenGet buffer JsHeap.HiddenSlot.arrayBufferHostChain) <> JsHeap.ValueKind.undefined then 1L
                else 0L

        and requireArrayBuffer (buffer: JsHeap.Value) =
            let state = arrayBufferState buffer
            if state = 0L then
                JsHeap.throwValue (typeError (JsHeap.stringLiteral "Receiver is not an ArrayBuffer")) |> ignore
            state

        and detachedGetter (thisArg: JsHeap.Value) =
            JsHeap.bool (requireArrayBuffer thisArg = 2L)

        and byteLengthOf (buffer: JsHeap.Value) =
            JsHeap.intValue (JsHeap.getInvokingAccessors buffer (JsHeap.nameLiteral "byteLength"))

        /// ToIndex for the new length (undefined: the current length).
        and newLengthOf (requested: JsHeap.Value) (current: int64) =
            if isUndefined requested then current
            else
                let number = JsHeap.call1 numberCtor (JsHeap.undefined()) requested
                let bits = JsHeap.float64Bits number
                let expMask = 9218868437227405312L
                if (bits &&& expMask) = expMask && (bits &&& 4503599627370495L) <> 0L then 0L
                elif (bits &&& expMask) = expMask || ((bits &&& expMask) >>> 52) >= 1076L || Float.toInt bits < 0L then
                    JsHeap.throwValue (rangeError (JsHeap.stringLiteral "Invalid array buffer length")) |> ignore
                    0L
                else
                    let n = Float.toInt bits
                    if n > 268435455L then
                        JsHeap.throwValue (rangeError (JsHeap.stringLiteral "Invalid array buffer length")) |> ignore
                    n

        and detach (buffer: JsHeap.Value) =
            JsHeap.hiddenSet buffer JsHeap.HiddenSlot.arrayBufferData (JsHeap.null_()) |> ignore
            // The constructors give a buffer an own `byteLength` data property.
            if isObjectLike (JsHeap.getOwnPropertyDescriptor buffer (JsHeap.stringLiteral "byteLength")) then
                JsHeap.set buffer (JsHeap.nameLiteral "byteLength") (JsHeap.int 0L) |> ignore

        /// ArrayBuffer.prototype.transfer / transferToFixedLength: a new buffer with the bytes
        /// (cut or zero-extended to the new length); this one is detached.
        and transfer (thisArg: JsHeap.Value) (requested: JsHeap.Value) =
            let state = requireArrayBuffer thisArg
            if state = 2L then
                JsHeap.throwValue (typeError (JsHeap.stringLiteral "Cannot transfer a detached ArrayBuffer"))
            else
                let oldLength = byteLengthOf thisArg
                let newLength = newLengthOf requested oldLength
                let result = constructWith arrayBufferCtor (JsHeap.int newLength)
                let copyLength = if newLength < oldLength then newLength else oldLength
                if copyLength > 0L then
                    let target = constructWith uint8Ctor result
                    let source = constructWith uint8Ctor thisArg
                    let piece =
                        if copyLength < oldLength then JsHeap.call2 typedArraySubarray source (JsHeap.int 0L) (JsHeap.int copyLength)
                        else source
                    JsHeap.call1 typedArraySet target piece |> ignore
                detach thisArg
                result

        and arrayBufferTransfer (thisArg: JsHeap.Value) (requested: JsHeap.Value) = transfer thisArg requested

        and arrayBufferTransferToFixedLength (thisArg: JsHeap.Value) (requested: JsHeap.Value) = transfer thisArg requested

        if JsHeap.kind uint8Ctor = JsHeap.ValueKind.function_ && JsHeap.kind originalReflectConstruct = JsHeap.ValueKind.function_ then
            // %TypedArray% and its prototype.
            let typedArrayCtor = JsHeap.functionValue typedArrayAbstract (JsHeap.nameLiteral "TypedArray")
            let typedArrayProto = JsHeap.newObjectWithPrototype objectProto
            defineConstant typedArrayCtor (JsHeap.nameLiteral "prototype") (JsHeap.stringLiteral "prototype") typedArrayProto
            defineMethod typedArrayProto (JsHeap.nameLiteral "constructor") (JsHeap.stringLiteral "constructor") typedArrayCtor
            defineMethod typedArrayCtor (JsHeap.nameLiteral "from") (JsHeap.stringLiteral "from")
                (JsHeap.functionValue typedArrayFrom (JsHeap.nameLiteral "from"))
            defineMethod typedArrayCtor (JsHeap.nameLiteral "of") (JsHeap.stringLiteral "of")
                (JsHeap.functionValue typedArrayOf (JsHeap.nameLiteral "of"))
            if JsHeap.kind speciesSymbol <> JsHeap.ValueKind.undefined then
                defineGetter typedArrayCtor speciesSymbol (JsHeap.functionValue speciesGetter (JsHeap.nameLiteral "get [Symbol.species]"))
            defineGetter typedArrayProto (JsHeap.wellKnownSymbol 3L)
                (JsHeap.functionValue toStringTagGetter (JsHeap.nameLiteral "get [Symbol.toStringTag]"))

            // What each XArray.prototype had of its own moves to the shared prototype.
            let moved = JsHeap.newArray 0L
            JsHeap.arrayPush moved (JsHeap.stringLiteral "buffer") |> ignore
            JsHeap.arrayPush moved (JsHeap.stringLiteral "byteLength") |> ignore
            JsHeap.arrayPush moved (JsHeap.stringLiteral "byteOffset") |> ignore
            JsHeap.arrayPush moved (JsHeap.stringLiteral "length") |> ignore
            JsHeap.arrayPush moved (JsHeap.stringLiteral "set") |> ignore
            JsHeap.arrayPush moved (JsHeap.stringLiteral "subarray") |> ignore
            JsHeap.arrayPush moved (JsHeap.stringLiteral "slice") |> ignore
            let movedCount = JsHeap.arrayLength moved
            let mutable m = 0L
            while m < movedCount do
                copyOwn uint8Proto typedArrayProto (JsHeap.arrayGetIndex moved m)
                m <- m + 1L

            // map and filter create a typed array of the species (TypedArraySpeciesCreate).
            defineMethod typedArrayProto (JsHeap.nameLiteral "map") (JsHeap.stringLiteral "map")
                (JsHeap.functionValue typedArrayMap (JsHeap.nameLiteral "map"))
            defineMethod typedArrayProto (JsHeap.nameLiteral "filter") (JsHeap.stringLiteral "filter")
                (JsHeap.functionValue typedArrayFilter (JsHeap.nameLiteral "filter"))
            defineMethod typedArrayProto (JsHeap.nameLiteral "fill") (JsHeap.stringLiteral "fill")
                (JsHeap.functionValue typedArrayFill (JsHeap.nameLiteral "fill"))
            defineMethod typedArrayProto (JsHeap.nameLiteral "copyWithin") (JsHeap.stringLiteral "copyWithin")
                (JsHeap.functionValue typedArrayCopyWithin (JsHeap.nameLiteral "copyWithin"))
            // The other Array.prototype methods typed arrays inherited until now.
            let inherited = JsHeap.newArray 0L
            JsHeap.arrayPush inherited (JsHeap.stringLiteral "at") |> ignore
            JsHeap.arrayPush inherited (JsHeap.stringLiteral "copyWithin") |> ignore
            JsHeap.arrayPush inherited (JsHeap.stringLiteral "entries") |> ignore
            JsHeap.arrayPush inherited (JsHeap.stringLiteral "every") |> ignore
            JsHeap.arrayPush inherited (JsHeap.stringLiteral "fill") |> ignore
            JsHeap.arrayPush inherited (JsHeap.stringLiteral "filter") |> ignore
            JsHeap.arrayPush inherited (JsHeap.stringLiteral "find") |> ignore
            JsHeap.arrayPush inherited (JsHeap.stringLiteral "findIndex") |> ignore
            JsHeap.arrayPush inherited (JsHeap.stringLiteral "findLast") |> ignore
            JsHeap.arrayPush inherited (JsHeap.stringLiteral "findLastIndex") |> ignore
            JsHeap.arrayPush inherited (JsHeap.stringLiteral "forEach") |> ignore
            JsHeap.arrayPush inherited (JsHeap.stringLiteral "includes") |> ignore
            JsHeap.arrayPush inherited (JsHeap.stringLiteral "indexOf") |> ignore
            JsHeap.arrayPush inherited (JsHeap.stringLiteral "join") |> ignore
            JsHeap.arrayPush inherited (JsHeap.stringLiteral "keys") |> ignore
            JsHeap.arrayPush inherited (JsHeap.stringLiteral "lastIndexOf") |> ignore
            JsHeap.arrayPush inherited (JsHeap.stringLiteral "map") |> ignore
            JsHeap.arrayPush inherited (JsHeap.stringLiteral "reduce") |> ignore
            JsHeap.arrayPush inherited (JsHeap.stringLiteral "reduceRight") |> ignore
            JsHeap.arrayPush inherited (JsHeap.stringLiteral "reverse") |> ignore
            JsHeap.arrayPush inherited (JsHeap.stringLiteral "some") |> ignore
            JsHeap.arrayPush inherited (JsHeap.stringLiteral "sort") |> ignore
            JsHeap.arrayPush inherited (JsHeap.stringLiteral "toLocaleString") |> ignore
            JsHeap.arrayPush inherited (JsHeap.stringLiteral "toReversed") |> ignore
            JsHeap.arrayPush inherited (JsHeap.stringLiteral "toSorted") |> ignore
            JsHeap.arrayPush inherited (JsHeap.stringLiteral "toString") |> ignore
            JsHeap.arrayPush inherited (JsHeap.stringLiteral "values") |> ignore
            JsHeap.arrayPush inherited (JsHeap.stringLiteral "with") |> ignore
            JsHeap.arrayPush inherited (JsHeap.wellKnownSymbol 1L) |> ignore
            let inheritedCount = JsHeap.arrayLength inherited
            let mutable a = 0L
            while a < inheritedCount do
                let key = JsHeap.arrayGetIndex inherited a
                if not (isObjectLike (JsHeap.getOwnPropertyDescriptor typedArrayProto key)) then
                    copyOwn arrayProto typedArrayProto key
                a <- a + 1L

            // The nine constructors.
            let kinds = JsHeap.newArray 0L
            let widths = JsHeap.newArray 0L
            JsHeap.arrayPush kinds (JsHeap.stringLiteral "Int8Array") |> ignore
            JsHeap.arrayPush widths (JsHeap.int 1L) |> ignore
            JsHeap.arrayPush kinds (JsHeap.stringLiteral "Uint8Array") |> ignore
            JsHeap.arrayPush widths (JsHeap.int 1L) |> ignore
            JsHeap.arrayPush kinds (JsHeap.stringLiteral "Uint8ClampedArray") |> ignore
            JsHeap.arrayPush widths (JsHeap.int 1L) |> ignore
            JsHeap.arrayPush kinds (JsHeap.stringLiteral "Int16Array") |> ignore
            JsHeap.arrayPush widths (JsHeap.int 2L) |> ignore
            JsHeap.arrayPush kinds (JsHeap.stringLiteral "Uint16Array") |> ignore
            JsHeap.arrayPush widths (JsHeap.int 2L) |> ignore
            JsHeap.arrayPush kinds (JsHeap.stringLiteral "Int32Array") |> ignore
            JsHeap.arrayPush widths (JsHeap.int 4L) |> ignore
            JsHeap.arrayPush kinds (JsHeap.stringLiteral "Uint32Array") |> ignore
            JsHeap.arrayPush widths (JsHeap.int 4L) |> ignore
            JsHeap.arrayPush kinds (JsHeap.stringLiteral "Float32Array") |> ignore
            JsHeap.arrayPush widths (JsHeap.int 4L) |> ignore
            JsHeap.arrayPush kinds (JsHeap.stringLiteral "Float64Array") |> ignore
            JsHeap.arrayPush widths (JsHeap.int 8L) |> ignore
            JsHeap.arrayPush kinds (JsHeap.stringLiteral "BigInt64Array") |> ignore
            JsHeap.arrayPush widths (JsHeap.int 8L) |> ignore
            JsHeap.arrayPush kinds (JsHeap.stringLiteral "BigUint64Array") |> ignore
            JsHeap.arrayPush widths (JsHeap.int 8L) |> ignore
            let kindCount = JsHeap.arrayLength kinds
            let mutable k = 0L
            while k < kindCount do
                let ctor = JsHeap.getByValue globalObj (JsHeap.arrayGetIndex kinds k)
                if JsHeap.kind ctor = JsHeap.ValueKind.function_ then
                    let proto = JsHeap.get ctor (JsHeap.nameLiteral "prototype")
                    JsHeap.deleteOwn proto (JsHeap.nameLiteral "buffer") |> ignore
                    JsHeap.deleteOwn proto (JsHeap.nameLiteral "byteLength") |> ignore
                    JsHeap.deleteOwn proto (JsHeap.nameLiteral "byteOffset") |> ignore
                    JsHeap.deleteOwn proto (JsHeap.nameLiteral "length") |> ignore
                    JsHeap.deleteOwn proto (JsHeap.nameLiteral "set") |> ignore
                    JsHeap.deleteOwn proto (JsHeap.nameLiteral "subarray") |> ignore
                    JsHeap.deleteOwn proto (JsHeap.nameLiteral "slice") |> ignore
                    JsHeap.setPrototype proto typedArrayProto |> ignore
                    JsHeap.setPrototype ctor typedArrayCtor |> ignore
                    let width = JsHeap.arrayGetIndex widths k
                    defineConstant ctor (JsHeap.nameLiteral "BYTES_PER_ELEMENT") (JsHeap.stringLiteral "BYTES_PER_ELEMENT") width
                    defineConstant proto (JsHeap.nameLiteral "BYTES_PER_ELEMENT") (JsHeap.stringLiteral "BYTES_PER_ELEMENT") width
                k <- k + 1L

            // [[GetOwnProperty]] / [[DefineOwnProperty]] of typed arrays' canonical numeric keys.
            defineMethod objectCtor (JsHeap.nameLiteral "defineProperty") (JsHeap.stringLiteral "defineProperty")
                (JsHeap.functionValue objectDefineProperty (JsHeap.nameLiteral "defineProperty"))
            defineMethod objectCtor (JsHeap.nameLiteral "getOwnPropertyDescriptor") (JsHeap.stringLiteral "getOwnPropertyDescriptor")
                (JsHeap.functionValue objectGetOwnPropertyDescriptor (JsHeap.nameLiteral "getOwnPropertyDescriptor"))
            defineMethod reflectObj (JsHeap.nameLiteral "defineProperty") (JsHeap.stringLiteral "defineProperty")
                (JsHeap.functionValue reflectDefineProperty (JsHeap.nameLiteral "defineProperty"))
            defineMethod reflectObj (JsHeap.nameLiteral "getOwnPropertyDescriptor") (JsHeap.stringLiteral "getOwnPropertyDescriptor")
                (JsHeap.functionValue reflectGetOwnPropertyDescriptor (JsHeap.nameLiteral "getOwnPropertyDescriptor"))

            defineMethod objectCtor (JsHeap.nameLiteral "keys") (JsHeap.stringLiteral "keys")
                (JsHeap.functionValue objectKeys (JsHeap.nameLiteral "keys"))
            defineMethod objectCtor (JsHeap.nameLiteral "getOwnPropertyNames") (JsHeap.stringLiteral "getOwnPropertyNames")
                (JsHeap.functionValue objectGetOwnPropertyNames (JsHeap.nameLiteral "getOwnPropertyNames"))
            defineMethod reflectObj (JsHeap.nameLiteral "ownKeys") (JsHeap.stringLiteral "ownKeys")
                (JsHeap.functionValue reflectOwnKeys (JsHeap.nameLiteral "ownKeys"))

            // ArrayBuffer.prototype: transfer, transferToFixedLength, detached.
            let arrayBufferProto = JsHeap.get arrayBufferCtor (JsHeap.nameLiteral "prototype")
            if isObjectLike arrayBufferProto then
                defineMethod arrayBufferProto (JsHeap.nameLiteral "transfer") (JsHeap.stringLiteral "transfer")
                    (JsHeap.functionValue arrayBufferTransfer (JsHeap.nameLiteral "transfer"))
                defineMethod arrayBufferProto (JsHeap.nameLiteral "transferToFixedLength") (JsHeap.stringLiteral "transferToFixedLength")
                    (JsHeap.functionValue arrayBufferTransferToFixedLength (JsHeap.nameLiteral "transferToFixedLength"))
                defineGetter arrayBufferProto (JsHeap.stringLiteral "detached")
                    (JsHeap.functionValue detachedGetter (JsHeap.nameLiteral "get detached"))
        JsHeap.undefined()
    @>
