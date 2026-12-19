/// GC-mode QuoteLang Array prototype methods.
///
/// This is the stdlib direction: JS semantics expressed in F# over opaque
/// JsHeap values. Managed code compiles and installs this code, but it does not
/// inspect JS values, call JS callbacks, or know the heap representation.
module Js.QuoteLang.ArrayRuntime

open Microsoft.FSharp.Quotations
module Float = Js.QuoteLang.Float
module JsArgs = Js.QuoteLang.JsArgs
module JsHeap = Js.QuoteLang.JsHeap
module JsObjectDef = Js.QuoteLang.JsObjectDef

type ArrayPrototypeBrand = ArrayPrototypeBrand
type ArrayConstructorBrand = ArrayConstructorBrand
type ArrayIteratorPrototypeBrand = ArrayIteratorPrototypeBrand

let prototypeMethodsQuotation : Expr<JsHeap.Value> =
    <@
        let reflect = JsHeap.get (JsHeap.globalThis()) (JsHeap.nameLiteral "Reflect")
        let reflectSet = JsHeap.get reflect (JsHeap.nameLiteral "set")
        let reflectDelete = JsHeap.get reflect (JsHeap.nameLiteral "deleteProperty")
        let arrayPrototype = JsHeap.intrinsicArrayPrototype()
        let densePop = JsHeap.get arrayPrototype (JsHeap.nameLiteral "pop")
        let denseShift = JsHeap.get arrayPrototype (JsHeap.nameLiteral "shift")
        let rec isUndefinedOrNull (value: JsHeap.Value) =
            let kind = JsHeap.kind value
            kind = JsHeap.ValueKind.undefined || kind = JsHeap.ValueKind.null_

        and usable (value: JsHeap.Value) =
            not (isUndefinedOrNull value)

        and isFunction (value: JsHeap.Value) =
            JsHeap.kind value = JsHeap.ValueKind.function_

        and isArray (value: JsHeap.Value) =
            JsHeap.kind value = JsHeap.ValueKind.array

        /// IsArray of the spec: an array that is not an Arguments object (SpecGapsRuntime
        /// makeArguments keeps a function's arguments array and marks it). `isArray` is
        /// the storage test of the element fast paths.
        and isArraySpec (value: JsHeap.Value) =
            if isArray value then
                not (JsHeap.hiddenGet value JsHeap.HiddenSlot.argumentsObject = JsHeap.int 1L)
            elif JsHeap.kind value = JsHeap.ValueKind.object then
                let target = JsHeap.proxyTarget value
                usable target && isArraySpec target
            else false

        and isString (value: JsHeap.Value) =
            JsHeap.kind value = JsHeap.ValueKind.string

        and truthy (value: JsHeap.Value) =
            if value = JsHeap.bool true then
                true
            elif value = JsHeap.bool false || value = JsHeap.undefined() || value = JsHeap.null_() then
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

        /// ToIntegerOrInfinity, saturated beyond every valid array-like index.
        and intOrZero (value: JsHeap.Value) =
            let bits = JsHeap.float64Bits value
            let expMask = 9218868437227405312L
            let exponent = (bits &&& expMask) >>> 52
            if (bits &&& expMask) = expMask then
                if (bits &&& 4503599627370495L) <> 0L then 0L
                elif bits < 0L then -9007199254740992L
                else 9007199254740992L
            elif exponent >= 1076L then
                if bits < 0L then -9007199254740992L else 9007199254740992L
            else
                Float.toInt bits

        and lengthOf (value: JsHeap.Value) =
            let lengthValue = JsHeap.getInvokingAccessors value (JsHeap.nameLiteral "length")
            let length = intOrZero lengthValue
            if length < 0L then 0L
            elif length > 9007199254740991L then 9007199254740991L
            else length

        and indexNumber (index: int64) =
            if index <= 268435455L then JsHeap.int index
            else JsHeap.numberFromFloat64Bits (Float.fromInt index)

        and indexKey (index: int64) =
            JsHeap.toString (indexNumber index)

        and itemAt (arrayLike: JsHeap.Value) (index: int64) =
            if isArray arrayLike then
                if JsHeap.arrayHasIndex arrayLike index then
                    JsHeap.arrayGetIndex arrayLike index
                else
                    JsHeap.getFromPrototypeByString (JsHeap.prototypeOf arrayLike) arrayLike (indexKey index)
            else
                JsHeap.getByStringInvokingAccessors arrayLike (indexKey index)

        and hasItem (arrayLike: JsHeap.Value) (index: int64) =
            if isArray arrayLike then
                if JsHeap.arrayHasIndex arrayLike index then true
                else
                    let prototype = JsHeap.prototypeOf arrayLike
                    usable prototype && JsHeap.hasByValue prototype (indexKey index) = JsHeap.bool true
            elif isString arrayLike then
                index >= 0L && index < JsHeap.stringLength arrayLike
            else
                JsHeap.hasByValue arrayLike (indexKey index) = JsHeap.bool true

        // Array mutators perform Set(..., Throw=true) and DeletePropertyOrThrow.
        // A proxy of an array is array-like here: never write its payload as a dense array.
        and setArrayLike (obj: JsHeap.Value) (key: JsHeap.Value) (value: JsHeap.Value) =
            if JsHeap.call3 reflectSet (JsHeap.undefined()) obj key value <> JsHeap.bool true then
                JsHeap.throwValue (typeError (JsHeap.stringLiteral "Array mutation rejected by set trap")) |> ignore

        and setItem (arrayLike: JsHeap.Value) (index: int64) (value: JsHeap.Value) =
            if isArray arrayLike then JsHeap.setByValue arrayLike (JsHeap.int index) value |> ignore
            else setArrayLike arrayLike (indexKey index) value

        and setLength (arrayLike: JsHeap.Value) (length: int64) =
            if isArray arrayLike then JsHeap.set arrayLike (JsHeap.nameLiteral "length") (JsHeap.int length) |> ignore
            else setArrayLike arrayLike (JsHeap.stringLiteral "length") (JsHeap.int length)

        and deleteItem (arrayLike: JsHeap.Value) (index: int64) =
            if isArray arrayLike then JsHeap.arraySetHole arrayLike index |> ignore
            elif JsHeap.call2 reflectDelete (JsHeap.undefined()) arrayLike (indexKey index) <> JsHeap.bool true then
                JsHeap.throwValue (typeError (JsHeap.stringLiteral "Array mutation could not delete element")) |> ignore

        and removeEnd (obj: JsHeap.Value) (front: bool) =
            let len = lengthOf obj
            if len = 0L then
                setLength obj 0L
                JsHeap.undefined()
            else
                let last = len - 1L
                let removed = itemAt obj (if front then 0L else last)
                if front then
                    let mutable i = 0L
                    while i < last do
                        if hasItem obj (i + 1L) then setItem obj i (itemAt obj (i + 1L))
                        else deleteItem obj i
                        i <- i + 1L
                deleteItem obj last
                setLength obj last
                removed

        and arrayPop (obj: JsHeap.Value) =
            if isArray obj then JsHeap.call0 densePop obj else removeEnd obj false

        and arrayShift (obj: JsHeap.Value) =
            if isArray obj then JsHeap.call0 denseShift obj else removeEnd obj true

        and appendHole (array: JsHeap.Value) =
            let len = JsHeap.arrayLength array
            JsHeap.arraySetHole array len |> ignore

        and publishValue (globalObj: JsHeap.Value) (name: JsHeap.Name) (value: JsHeap.Value) =
            JsHeap.defineOwnData globalObj name value |> ignore
            JsHeap.setGlobal name value |> ignore
            value

        and strictEqual (left: JsHeap.Value) (right: JsHeap.Value) =
            truthy (JsHeap.strictEquals left right)

        and sameValueZero (left: JsHeap.Value) (right: JsHeap.Value) =
            if strictEqual left right then
                true
            else
                let leftKind = JsHeap.kind left
                let rightKind = JsHeap.kind right
                if leftKind = JsHeap.ValueKind.number && rightKind = JsHeap.ValueKind.number then
                    let leftBits = JsHeap.float64Bits left
                    let rightBits = JsHeap.float64Bits right
                    let expMask = 9218868437227405312L
                    let mantissaMask = 4503599627370495L
                    let leftNaN = (leftBits &&& expMask) = expMask && (leftBits &&& mantissaMask) <> 0L
                    let rightNaN = (rightBits &&& expMask) = expMask && (rightBits &&& mantissaMask) <> 0L
                    let leftZero = (leftBits &&& 9223372036854775807L) = 0L
                    let rightZero = (rightBits &&& 9223372036854775807L) = 0L
                    (leftNaN && rightNaN) || (leftZero && rightZero)
                else
                    false

        and clampIndex (length: int64) (fallback: int64) (value: JsHeap.Value) =
            let mutable index =
                if value = JsHeap.undefined() then
                    fallback
                else
                    intOrZero value
            if index < 0L then
                index <- length + index
                if index < 0L then
                    index <- 0L
            elif index > length then
                index <- length
            index

        and appendConcatArrayOrValue (result: JsHeap.Value) (value: JsHeap.Value) =
            if isArraySpec value then
                let len = lengthOf value
                let mutable i = 0L
                while i < len do
                    if hasItem value i then
                        JsHeap.arrayPush result (itemAt value i) |> ignore
                    else
                        appendHole result
                    i <- i + 1L
            else
                JsHeap.arrayPush result value |> ignore
            result

        and copyConcatSourceDenseOrSparse (dst: JsHeap.Value) (dstOff: int64) (src: JsHeap.Value) =
            let len = JsHeap.arrayLength src
            let copied = JsHeap.arrayCopyDenseRange dst dstOff src
            if copied < len then
                let mutable j = copied
                while j < len do
                    if hasItem src j then
                        JsHeap.arraySet dst (dstOff + j) (itemAt src j) |> ignore
                    j <- j + 1L

        and appendFlatMappedOrValue (result: JsHeap.Value) (value: JsHeap.Value) =
            if isArraySpec value then
                let len = lengthOf value
                let valIsArr = isArray value
                let mutable i = 0L
                while i < len do
                    if valIsArr && JsHeap.arrayHasIndex value i then
                        JsHeap.arrayPush result (JsHeap.arrayGetIndex value i) |> ignore
                    elif hasItem value i then
                        JsHeap.arrayPush result (itemAt value i) |> ignore
                    i <- i + 1L
            else
                JsHeap.arrayPush result value |> ignore
            result

        and arrayLengthArg (value: JsHeap.Value) =
            let bits = JsHeap.float64Bits value
            let expMask = 9218868437227405312L
            if (bits &&& expMask) = expMask
               || Float.cmp bits (Float.fromInt 0L) < 0L
               || Float.cmp bits (Float.fromInt 4294967295L) > 0L then
                -1L
            else
                let length = Float.toInt bits
                if Float.cmp bits (Float.fromInt length) = 0L then length else -1L

        and newArrayWithLength (length: int64) =
            // arr_alloc accepts a signed 29-bit Smi length. Reject larger lengths
            // before that conversion can wrap; allocation itself checks heap capacity.
            if length < 0L || length > 268435455L then
                let ctor = JsHeap.get (JsHeap.globalThis()) (JsHeap.nameLiteral "RangeError")
                JsHeap.throwValue (JsHeap.call1 ctor (JsHeap.undefined()) (JsHeap.stringLiteral "Invalid array length"))
            else
                JsHeap.newArray length

        and arrayConstructor (_thisArg: JsHeap.Value) (_value: JsHeap.Value) =
            let args = JsArgs.current()
            let argc = JsArgs.count args
            if argc = 1L then
                let first = JsArgs.at args 0L
                if JsHeap.kind first = JsHeap.ValueKind.number then
                    newArrayWithLength (arrayLengthArg first)
                else
                    let result = JsHeap.newArray 0L
                    JsHeap.arrayPush result first |> ignore
                    result
            else
                let result = JsHeap.newArray argc
                let mutable i = 0L
                while i < argc do
                    JsHeap.arraySet result i (JsArgs.at args i) |> ignore
                    i <- i + 1L
                result

        and arrayIsArrayStatic (_thisArg: JsHeap.Value) (value: JsHeap.Value) =
            JsHeap.bool (isArraySpec value)

        and arrayOfStatic (_thisArg: JsHeap.Value) (_value: JsHeap.Value) =
            let args = JsArgs.current()
            let argc = JsArgs.count args
            let result = JsHeap.newArray argc
            let mutable i = 0L
            while i < argc do
                JsHeap.arraySet result i (JsArgs.at args i) |> ignore
                i <- i + 1L
            result

        and arrayFromFastArrayCopy (source: JsHeap.Value) =
            let len = JsHeap.arrayLength source
            let result = JsHeap.newArray len
            let mutable i = 0L
            while i < len do
                JsHeap.arraySet result i (JsHeap.arrayGetIndex source i) |> ignore
                i <- i + 1L
            result

        and arrayFromStatic
            (_thisArg: JsHeap.Value)
            (source: JsHeap.Value)
            (mapper: JsHeap.Value)
            (mapThisArg: JsHeap.Value)
            =
            if mapper <> JsHeap.undefined() then
                requireCallback mapper
            // Copy an array directly only while iterating it is unobservable: both
            // Array.prototype[Symbol.iterator] and %ArrayIteratorPrototype%.next are
            // the engine's own (the fast marker, else the two generic reads).
            if mapper = JsHeap.undefined()
               && (JsHeap.arrayIterationPristineFast source
                   || (isArray source
                       && JsHeap.get source (JsHeap.nameLiteral "@@1")
                            = JsHeap.runtimeContextGet JsHeap.RuntimeContextSlot.arrayIteratorFunction
                       && JsHeap.get
                            (JsHeap.runtimeContextGet JsHeap.RuntimeContextSlot.arrayIteratorPrototype)
                            (JsHeap.nameLiteral "next")
                            = JsHeap.runtimeContextGet JsHeap.RuntimeContextSlot.arrayIteratorNext)) then
                arrayFromFastArrayCopy source
            else
                // Everything else goes through the shared iteration protocol
                // (ForOfRuntime `arrayFrom`).
                JsHeap.call3
                    (JsHeap.runtimeContextGet Js.QuoteLang.CoroutineLayout.ContextSlot.arrayFrom)
                    (JsHeap.undefined())
                    source
                    mapper
                    mapThisArg

        and requireCallback (callback: JsHeap.Value) =
            if not (isFunction callback) then
                JsHeap.throwValue (typeError (JsHeap.stringLiteral "Array callback is not callable")) |> ignore

        and callback3 (callback: JsHeap.Value) (thisArg: JsHeap.Value) (value: JsHeap.Value) (index: int64) (self: JsHeap.Value) =
            JsHeap.call3 callback thisArg value (JsHeap.int index) self

        and callback4
            (callback: JsHeap.Value)
            (thisArg: JsHeap.Value)
            (accumulator: JsHeap.Value)
            (value: JsHeap.Value)
            (index: int64)
            (self: JsHeap.Value)
            =
            JsHeap.call4 callback thisArg accumulator value (indexNumber index) self

        and arrayForEach (thisArg: JsHeap.Value) (callback: JsHeap.Value) (callbackThis: JsHeap.Value) =
            let len = lengthOf thisArg
            requireCallback callback
            let thisIsArr = isArray thisArg
            let mutable i = 0L
            while i < len do
                if thisIsArr && JsHeap.arrayHasIndex thisArg i then
                    callback3 callback callbackThis (JsHeap.arrayGetIndex thisArg i) i thisArg |> ignore
                elif hasItem thisArg i then
                    callback3 callback callbackThis (itemAt thisArg i) i thisArg |> ignore
                i <- i + 1L
            JsHeap.undefined()

        /// ArraySpeciesCreate(original, length) when `original` is an array whose
        /// constructor might not be Array (a subclass instance, a changed prototype or
        /// `constructor`): the array the species constructor made, else undefined (the
        /// caller makes a plain array). A plain array answers after a few loads.
        and speciesTarget (original: JsHeap.Value) (length: int64) =
            if not (isArraySpec original) || JsHeap.arrayConcatPristineFast original then
                JsHeap.undefined()
            else
                let create = intrinsic JsHeap.IteratorIntrinsic.arraySpeciesCreate
                if JsHeap.kind create = JsHeap.ValueKind.function_ then
                    let created = JsHeap.call2 create (JsHeap.undefined()) original (JsHeap.int length)
                    if isArray created then created else JsHeap.undefined()
                else
                    JsHeap.undefined()

        /// The species array with no elements yet, or a new plain one.
        and speciesEmpty (original: JsHeap.Value) =
            let created = speciesTarget original 0L
            if isArray created then created else JsHeap.newArray 0L

        and arrayMap (thisArg: JsHeap.Value) (callback: JsHeap.Value) (callbackThis: JsHeap.Value) =
            let len = lengthOf thisArg
            requireCallback callback
            let created = speciesTarget thisArg len
            let resultIsPlain = not (isArray created)
            let result = if resultIsPlain then newArrayWithLength len else created
            let thisIsArr = isArray thisArg
            let mutable i = 0L
            while i < len do
                if thisIsArr && JsHeap.arrayHasIndex thisArg i then
                    let mapped = callback3 callback callbackThis (JsHeap.arrayGetIndex thisArg i) i thisArg
                    if resultIsPlain then JsHeap.arraySet result i mapped |> ignore
                    else setItem result i mapped
                elif hasItem thisArg i then
                    let mapped = callback3 callback callbackThis (itemAt thisArg i) i thisArg
                    if resultIsPlain then JsHeap.arraySet result i mapped |> ignore
                    else setItem result i mapped
                i <- i + 1L
            result

        and arrayFilter (thisArg: JsHeap.Value) (callback: JsHeap.Value) (callbackThis: JsHeap.Value) =
            let len = lengthOf thisArg
            requireCallback callback
            let result = speciesEmpty thisArg
            let thisIsArr = isArray thisArg
            let mutable i = 0L
            while i < len do
                if thisIsArr && JsHeap.arrayHasIndex thisArg i then
                    let value = JsHeap.arrayGetIndex thisArg i
                    if truthy (callback3 callback callbackThis value i thisArg) then
                        JsHeap.arrayPush result value |> ignore
                elif hasItem thisArg i then
                    let value = itemAt thisArg i
                    if truthy (callback3 callback callbackThis value i thisArg) then
                        JsHeap.arrayPush result value |> ignore
                i <- i + 1L
            result

        and arrayFlatMap (thisArg: JsHeap.Value) (callback: JsHeap.Value) (callbackThis: JsHeap.Value) =
            let len = lengthOf thisArg
            requireCallback callback
            let result = speciesEmpty thisArg
            let thisIsArr = isArray thisArg
            let mutable i = 0L
            while i < len do
                if thisIsArr && JsHeap.arrayHasIndex thisArg i then
                    let mapped = callback3 callback callbackThis (JsHeap.arrayGetIndex thisArg i) i thisArg
                    appendFlatMappedOrValue result mapped |> ignore
                elif hasItem thisArg i then
                    let mapped = callback3 callback callbackThis (itemAt thisArg i) i thisArg
                    appendFlatMappedOrValue result mapped |> ignore
                i <- i + 1L
            result

        and appendFlat (result: JsHeap.Value) (value: JsHeap.Value) (depth: int64) =
            if depth > 0L && isArraySpec value then
                let len = lengthOf value
                let valIsArr = isArray value
                let mutable i = 0L
                while i < len do
                    if valIsArr && JsHeap.arrayHasIndex value i then
                        appendFlat result (JsHeap.arrayGetIndex value i) (depth - 1L) |> ignore
                    elif hasItem value i then
                        appendFlat result (itemAt value i) (depth - 1L) |> ignore
                    i <- i + 1L
            else
                JsHeap.arrayPush result value |> ignore
            result

        and arrayFlat (thisArg: JsHeap.Value) (depthArg: JsHeap.Value) =
            let depth =
                if depthArg = JsHeap.undefined() then
                    1L
                else
                    intOrZero depthArg
            let len = lengthOf thisArg
            let result = speciesEmpty thisArg
            let thisIsArr = isArray thisArg
            let mutable i = 0L
            while i < len do
                if thisIsArr && JsHeap.arrayHasIndex thisArg i then
                    appendFlat result (JsHeap.arrayGetIndex thisArg i) depth |> ignore
                elif hasItem thisArg i then
                    appendFlat result (itemAt thisArg i) depth |> ignore
                i <- i + 1L
            result

        /// The TypeError of a mutation the array's integrity level forbids
        /// (Object.preventExtensions / seal / freeze: JsHeap.obj_integrity_level 1 / 2 / 3).
        /// Its callers test the level themselves: a call of a helper that only throws was
        /// dropped from them.
        and integrityError (level: int64) =
            typeError
                (if level >= 3L then JsHeap.stringLiteral "Cannot assign to read only element of a frozen array"
                 elif level = 2L then JsHeap.stringLiteral "Cannot delete an element of a sealed array"
                 else JsHeap.stringLiteral "Cannot add property, object is not extensible")

        and typeError (message: JsHeap.Value) =
            let error =
                JsHeap.newObjectWithPrototype
                    (JsHeap.runtimeContextGet Js.QuoteLang.CoroutineLayout.ContextSlot.typeErrorPrototype)
            JsHeap.defineOwnData error (JsHeap.nameLiteral "message") message |> ignore
            error

        and iteratorIdentity (thisArg: JsHeap.Value) =
            thisArg

        /// The iteration intrinsics array (JsHeap.IteratorIntrinsic), created with
        /// %IteratorPrototype% by whichever runtime module runs first.
        and iteratorIntrinsics () =
            let existing = JsHeap.runtimeContextGet JsHeap.RuntimeContextSlot.iteratorIntrinsics
            if JsHeap.kind existing = JsHeap.ValueKind.array then
                existing
            else
                let created = JsHeap.newArray JsHeap.IteratorIntrinsic.count
                let mutable i = 0L
                while i < JsHeap.IteratorIntrinsic.count do
                    JsHeap.arraySet created i (JsHeap.undefined()) |> ignore
                    i <- i + 1L
                let prototype = JsHeap.newObject()
                JsHeap.defineOwnData prototype (JsHeap.nameLiteral "@@1")
                    (JsHeap.functionValue iteratorIdentity (JsHeap.nameLiteral "[Symbol.iterator]")) |> ignore
                JsHeap.setOwnPropertyFlagsByValue prototype (JsHeap.stringLiteral "@@1") 5L |> ignore
                JsHeap.arraySet created JsHeap.IteratorIntrinsic.iteratorPrototype prototype |> ignore
                JsHeap.runtimeContextSet JsHeap.RuntimeContextSlot.iteratorIntrinsics created |> ignore
                created

        and intrinsic (index: int64) =
            JsHeap.arrayGetIndex (iteratorIntrinsics ()) index

        and iteratorPrototype () =
            intrinsic JsHeap.IteratorIntrinsic.iteratorPrototype

        and iteratorResult (value: JsHeap.Value) (done_: bool) =
            let result = JsHeap.newObject()
            JsHeap.defineOwnData result (JsHeap.nameLiteral "value") value |> ignore
            JsHeap.defineOwnData result (JsHeap.nameLiteral "done") (JsHeap.bool done_) |> ignore
            result

        /// CreateArrayIterator(ToObject(this), kind): 1 keys, 2 values, 3 entries.
        /// The state is three hidden slots; the iterated object is dropped (slot set
        /// to undefined) once the iterator is exhausted, so it stays exhausted.
        and createArrayIterator (thisArg: JsHeap.Value) (iterationKind: int64) =
            if isUndefinedOrNull thisArg then
                JsHeap.throwValue (typeError (JsHeap.stringLiteral "Cannot convert undefined or null to object"))
            else
                let iterator =
                    JsHeap.newObjectWithPrototype
                        (JsHeap.runtimeContextGet JsHeap.RuntimeContextSlot.arrayIteratorPrototype)
                JsHeap.hiddenSet iterator JsHeap.HiddenSlot.arrayIteratorSource thisArg |> ignore
                JsHeap.hiddenSet iterator JsHeap.HiddenSlot.iteratorIndex (JsHeap.int 0L) |> ignore
                JsHeap.hiddenSet iterator JsHeap.HiddenSlot.iteratorKind (JsHeap.int iterationKind) |> ignore
                iterator

        and arrayKeys (thisArg: JsHeap.Value) =
            createArrayIterator thisArg 1L

        /// Array.prototype.values, which is also Array.prototype[Symbol.iterator].
        and arrayValues (thisArg: JsHeap.Value) =
            createArrayIterator thisArg 2L

        and arrayEntries (thisArg: JsHeap.Value) =
            createArrayIterator thisArg 3L

        /// One step of an array iterator of a known kind: the next value, or the done
        /// sentinel of the iteration protocol. Live: the length is read at every step
        /// and a hole reads through the prototype chain.
        and arrayIteratorAdvance (iterator: JsHeap.Value) (iterationKind: int64) =
            let source = JsHeap.hiddenGet iterator JsHeap.HiddenSlot.arrayIteratorSource
            if isUndefinedOrNull source then
                JsHeap.runtimeContextGet Js.QuoteLang.CoroutineLayout.ContextSlot.forofDone
            else
                let index = JsHeap.intValue (JsHeap.hiddenGet iterator JsHeap.HiddenSlot.iteratorIndex)
                let len = if isArray source then JsHeap.arrayLength source else lengthOf source
                if index < len then
                    JsHeap.hiddenSet iterator JsHeap.HiddenSlot.iteratorIndex (JsHeap.int (index + 1L)) |> ignore
                    if iterationKind = 1L then
                        JsHeap.int index
                    else
                        let value =
                            if isArray source && JsHeap.arrayHasIndex source index then
                                JsHeap.arrayGetIndex source index
                            else
                                itemAt source index
                        if iterationKind = 2L then
                            value
                        else
                            let pair = JsHeap.newArray 2L
                            JsHeap.arraySet pair 0L (JsHeap.int index) |> ignore
                            JsHeap.arraySet pair 1L value |> ignore
                            pair
                else
                    JsHeap.hiddenSet iterator JsHeap.HiddenSlot.arrayIteratorSource (JsHeap.undefined()) |> ignore
                    JsHeap.runtimeContextGet Js.QuoteLang.CoroutineLayout.ContextSlot.forofDone

        and arrayIteratorKindOf (iterator: JsHeap.Value) =
            if JsHeap.kind iterator = JsHeap.ValueKind.object then
                let kindValue = JsHeap.hiddenGet iterator JsHeap.HiddenSlot.iteratorKind
                if JsHeap.kind kindValue = JsHeap.ValueKind.number then JsHeap.intValue kindValue else 0L
            else
                0L

        /// %ArrayIteratorPrototype%.next, shared by the three kinds.
        and arrayIteratorNext (thisArg: JsHeap.Value) =
            let iterationKind = arrayIteratorKindOf thisArg
            if iterationKind < 1L || iterationKind > 3L then
                JsHeap.throwValue (typeError (JsHeap.stringLiteral "next method called on incompatible receiver"))
            else
                let value = arrayIteratorAdvance thisArg iterationKind
                if value = JsHeap.runtimeContextGet Js.QuoteLang.CoroutineLayout.ContextSlot.forofDone then
                    iteratorResult (JsHeap.undefined()) true
                else
                    iteratorResult value false

        /// Internal step for the iteration protocol (IteratorIntrinsic.arrayIteratorStep);
        /// the caller has checked that `this` is an array iterator.
        and arrayIteratorStep (thisArg: JsHeap.Value) =
            arrayIteratorAdvance thisArg (arrayIteratorKindOf thisArg)

        and arrayIndexOf (thisArg: JsHeap.Value) (search: JsHeap.Value) (fromIndex: JsHeap.Value) =
            let len = lengthOf thisArg
            let mutable i = clampIndex len 0L fromIndex
            let thisIsArr = isArray thisArg
            let mutable result = -1L
            while i < len && result < 0L do
                if thisIsArr && JsHeap.arrayHasIndex thisArg i then
                    if strictEqual (JsHeap.arrayGetIndex thisArg i) search then
                        result <- i
                elif hasItem thisArg i && strictEqual (itemAt thisArg i) search then
                    result <- i
                i <- i + 1L
            JsHeap.int result

        and arrayIncludes (thisArg: JsHeap.Value) (search: JsHeap.Value) (fromIndex: JsHeap.Value) =
            let len = lengthOf thisArg
            let mutable i = clampIndex len 0L fromIndex
            let thisIsArr = isArray thisArg
            let mutable found = false
            while i < len && not found do
                let value =
                    if thisIsArr && JsHeap.arrayHasIndex thisArg i then
                        JsHeap.arrayGetIndex thisArg i
                    else
                        itemAt thisArg i
                if sameValueZero value search then
                    found <- true
                i <- i + 1L
            JsHeap.bool found

        /// True when the fast join stringifies the value itself: it is not an object (whose
        /// ToString can run page code) and not a BigInt (the fast join has no BigInt digits).
        and isPrimitiveForJoin (value: JsHeap.Value) =
            let kind = JsHeap.kind value
            kind <> JsHeap.ValueKind.object
            && kind <> JsHeap.ValueKind.array
            && kind <> JsHeap.ValueKind.function_
            && kind <> JsHeap.ValueKind.other
            && kind <> JsHeap.ValueKind.bigint

        and arrayJoin (thisArg: JsHeap.Value) (separator: JsHeap.Value) =
            if JsHeap.kind thisArg = JsHeap.ValueKind.array then
                // The fast join stringifies primitives only. An object element is converted
                // with ToString first (its toString / valueOf run), then the strings are
                // joined the fast way.
                let len = JsHeap.arrayLength thisArg
                let mutable allPrimitive = true
                let mutable scan = 0L
                while scan < len && allPrimitive do
                    if not (isPrimitiveForJoin (JsHeap.arrayGet thisArg scan)) then allPrimitive <- false
                    scan <- scan + 1L
                if allPrimitive then
                    JsHeap.arrayJoinFast thisArg separator
                else
                    let strings = JsHeap.newArray len
                    let mutable i = 0L
                    while i < len do
                        let item = itemAt thisArg i
                        if isUndefinedOrNull item then
                            JsHeap.arraySet strings i (JsHeap.stringLiteral "") |> ignore
                        else
                            JsHeap.arraySet strings i (JsHeap.toString item) |> ignore
                        i <- i + 1L
                    JsHeap.arrayJoinFast strings separator
            else
                let sep =
                    if separator = JsHeap.undefined() then
                        JsHeap.stringLiteral ","
                    else
                        JsHeap.toString separator
                let len = lengthOf thisArg
                let preSized = len >= 0L && len <= 65536L
                let strings = if preSized then JsHeap.newArray len else JsHeap.newArray 0L
                let mutable i = 0L
                while i < len do
                    let item = itemAt thisArg i
                    let s = if isUndefinedOrNull item then JsHeap.stringLiteral "" else JsHeap.toString item
                    if preSized then JsHeap.arraySet strings i s |> ignore
                    else JsHeap.arrayPush strings s |> ignore
                    i <- i + 1L
                JsHeap.arrayJoinFast strings sep

        /// Array.prototype.toString: `this.join()` when `join` is callable, else the
        /// Object.prototype.toString answer.
        and arrayToString (thisArg: JsHeap.Value) =
            let joinFn = JsHeap.getInvokingAccessors thisArg (JsHeap.nameLiteral "join")
            if isFunction joinFn then JsHeap.call0 joinFn thisArg
            else JsHeap.objectToStringTag thisArg

        and arrayFill (thisArg: JsHeap.Value) (value: JsHeap.Value) (startArg: JsHeap.Value) (endArg: JsHeap.Value) =
            let len = lengthOf thisArg
            let startIndex = clampIndex len 0L startArg
            let endIndex = clampIndex len len endArg
            if endIndex > startIndex && JsHeap.obj_integrity_level thisArg >= 3L then
                JsHeap.throwValue (integrityError 3L) |> ignore
            let mutable i = startIndex
            while i < endIndex do
                setItem thisArg i value
                i <- i + 1L
            thisArg

        and arraySlice (thisArg: JsHeap.Value) (startArg: JsHeap.Value) (endArg: JsHeap.Value) =
            let len = lengthOf thisArg
            let startIndex = clampIndex len 0L startArg
            let endIndex = clampIndex len len endArg
            let sliceLen = if endIndex > startIndex then endIndex - startIndex else 0L
            let created = speciesTarget thisArg sliceLen
            let thisIsArr = isArray thisArg
            if isArray created then
                // A species array: elements by index (holes stay absent), then the length.
                let mutable n = 0L
                let mutable i = startIndex
                while i < endIndex do
                    if thisIsArr && JsHeap.arrayHasIndex thisArg i then
                        setItem created n (JsHeap.arrayGetIndex thisArg i)
                    elif hasItem thisArg i then
                        setItem created n (itemAt thisArg i)
                    i <- i + 1L
                    n <- n + 1L
                setLength created n
                created
            elif sliceLen = 0L then
                JsHeap.newArray 0L
            else
                let result = newArrayWithLength sliceLen
                let mutable i = startIndex
                if thisIsArr && startIndex = 0L && endIndex = JsHeap.arrayLength thisArg then
                    i <- JsHeap.arrayCopyDenseRange result 0L thisArg
                while i < endIndex do
                    if thisIsArr && JsHeap.arrayHasIndex thisArg i then
                        JsHeap.arraySet result (i - startIndex) (JsHeap.arrayGetIndex thisArg i) |> ignore
                    elif hasItem thisArg i then
                        JsHeap.arraySet result (i - startIndex) (itemAt thisArg i) |> ignore
                    i <- i + 1L
                result

        and arrayReverse (thisArg: JsHeap.Value) =
            let len = lengthOf thisArg
            if len > 1L && JsHeap.obj_integrity_level thisArg >= 3L then
                JsHeap.throwValue (integrityError 3L) |> ignore
            let mutable leftIndex = 0L
            let mutable rightIndex = len - 1L
            while leftIndex < rightIndex do
                let leftPresent = hasItem thisArg leftIndex
                let rightPresent = hasItem thisArg rightIndex
                let left = itemAt thisArg leftIndex
                let right = itemAt thisArg rightIndex
                if rightPresent then setItem thisArg leftIndex right else deleteItem thisArg leftIndex
                if leftPresent then setItem thisArg rightIndex left else deleteItem thisArg rightIndex
                leftIndex <- leftIndex + 1L
                rightIndex <- rightIndex - 1L
            thisArg

        and arrayUnshift (thisArg: JsHeap.Value) =
            let args = JsArgs.current()
            let count = JsArgs.count args
            let len = lengthOf thisArg
            if count > 0L && JsHeap.obj_integrity_level thisArg >= 1L then
                JsHeap.throwValue (integrityError 1L) |> ignore
            if count > 0L then
                let mutable i = len - 1L
                while i >= 0L do
                    if hasItem thisArg i then
                        setItem thisArg (i + count) (itemAt thisArg i)
                    else
                        deleteItem thisArg (i + count)
                    i <- i - 1L
                let mutable j = 0L
                while j < count do
                    setItem thisArg j (JsArgs.at args j)
                    j <- j + 1L
                setLength thisArg (len + count)
            JsHeap.int (len + count)

        and arraySplice (thisArg: JsHeap.Value) =
            let args = JsArgs.current()
            let argc = JsArgs.count args
            let len = lengthOf thisArg
            let startArg = JsArgs.at args 0L
            let start = clampIndex len 0L startArg
            let requestedDelete =
                if argc = 0L then 0L
                elif argc = 1L then len - start
                else
                    let deleteCountArg = JsArgs.at args 1L
                    intOrZero deleteCountArg
            let mutable deleteCount = requestedDelete
            if deleteCount < 0L then
                deleteCount <- 0L
            if deleteCount > len - start then
                deleteCount <- len - start
            let insertCount =
                if argc > 2L then argc - 2L
                else 0L
            if insertCount > deleteCount && JsHeap.obj_integrity_level thisArg >= 1L then
                JsHeap.throwValue (integrityError 1L) |> ignore
            if deleteCount > insertCount && JsHeap.obj_integrity_level thisArg >= 2L then
                JsHeap.throwValue (integrityError 2L) |> ignore
            if (deleteCount > 0L || insertCount > 0L) && JsHeap.obj_integrity_level thisArg >= 3L then
                JsHeap.throwValue (integrityError 3L) |> ignore
            let created = speciesTarget thisArg deleteCount
            let speciesResult = isArray created
            let removed = if speciesResult then created else JsHeap.newArray 0L
            let mutable ri = 0L
            while ri < deleteCount do
                if hasItem thisArg (start + ri) then
                    if speciesResult then
                        setItem removed ri (itemAt thisArg (start + ri))
                    else
                        JsHeap.arrayPush removed (itemAt thisArg (start + ri)) |> ignore
                elif not speciesResult then
                    appendHole removed
                ri <- ri + 1L
            if speciesResult then
                setLength removed deleteCount
            if insertCount < deleteCount then
                let mutable i = start + deleteCount
                while i < len do
                    if hasItem thisArg i then
                        setItem thisArg (i - deleteCount + insertCount) (itemAt thisArg i)
                    else
                        deleteItem thisArg (i - deleteCount + insertCount)
                    i <- i + 1L
                // Observable arrays only allow deleting their last element.
                let mutable clearIndex = len
                while clearIndex > len - deleteCount + insertCount do
                    clearIndex <- clearIndex - 1L
                    deleteItem thisArg clearIndex
            elif insertCount > deleteCount then
                let mutable i = len - 1L
                while i >= start + deleteCount do
                    if hasItem thisArg i then
                        setItem thisArg (i + insertCount - deleteCount) (itemAt thisArg i)
                    else
                        deleteItem thisArg (i + insertCount - deleteCount)
                    i <- i - 1L
            let mutable ii = 0L
            while ii < insertCount do
                setItem thisArg (start + ii) (JsArgs.at args (ii + 2L))
                ii <- ii + 1L
            setLength thisArg (len - deleteCount + insertCount)
            removed

        /// Array.prototype.concat. The copy below is the whole of it when every operand
        /// is either a primitive or an array that certainly spreads and certainly selects
        /// the Array constructor (`JsHeap.arrayConcatPristineFast`: a few loads, no
        /// lookup). Anything else - an object or function operand, an array with
        /// expando properties, a prototype that mentions @@isConcatSpreadable, a replaced
        /// `Array.prototype.constructor` - goes to the generic algorithm
        /// (IsConcatSpreadable and ArraySpeciesCreate), which another runtime module
        /// registers as IteratorIntrinsic.concatGeneric.
        and arrayConcat (thisArg: JsHeap.Value) =
            let args = JsArgs.current()
            let argc = JsArgs.count args
            let mutable plain = JsHeap.arrayConcatPristineFast thisArg
            let mutable p = 0L
            while plain && p < argc do
                let arg = JsArgs.at args p
                let kind = JsHeap.kind arg
                if kind = JsHeap.ValueKind.array then
                    if not (JsHeap.arrayConcatPristineFast arg) then plain <- false
                elif kind = JsHeap.ValueKind.object || kind = JsHeap.ValueKind.function_ then
                    plain <- false
                p <- p + 1L
            let generic =
                if plain then JsHeap.undefined() else intrinsic JsHeap.IteratorIntrinsic.concatGeneric
            if JsHeap.kind generic = JsHeap.ValueKind.function_ then
                let list = JsHeap.newArray 0L
                let mutable j = 0L
                while j < argc do
                    JsHeap.arrayPush list (JsArgs.at args j) |> ignore
                    j <- j + 1L
                JsHeap.call generic thisArg list
            else
                let mutable totalLen = JsHeap.arrayLength thisArg
                let mutable k = 0L
                while k < argc do
                    let arg = JsArgs.at args k
                    let addLen =
                        if JsHeap.kind arg = JsHeap.ValueKind.array then JsHeap.arrayLength arg else 1L
                    totalLen <- totalLen + addLen
                    k <- k + 1L
                if totalLen > 268435455L then
                    newArrayWithLength totalLen
                else
                    let result = JsHeap.newArray totalLen
                    copyConcatSourceDenseOrSparse result 0L thisArg
                    let mutable pos = JsHeap.arrayLength thisArg
                    let mutable i = 0L
                    while i < argc do
                        let arg = JsArgs.at args i
                        if JsHeap.kind arg = JsHeap.ValueKind.array then
                            copyConcatSourceDenseOrSparse result pos arg
                            pos <- pos + JsHeap.arrayLength arg
                        else
                            JsHeap.arraySet result pos arg |> ignore
                            pos <- pos + 1L
                        i <- i + 1L
                    result

        // Only omission of the second argument requests an implicit accumulator.
        // Holes may become present (or disappear) during the callback, so snapshot
        // the length, not the elements. Both directions visit a present index once.
        and reduceInDirection (receiver: JsHeap.Value) (callback: JsHeap.Value)
                              (initial: JsHeap.Value) (seeded: bool) (step: int64) =
            let kind = JsHeap.kind receiver
            let self =
                if isUndefinedOrNull receiver then
                    JsHeap.throwValue (typeError (JsHeap.stringLiteral "Cannot reduce null or undefined"))
                elif kind = JsHeap.ValueKind.array || kind = JsHeap.ValueKind.object || kind = JsHeap.ValueKind.function_ then
                    receiver
                else
                    JsHeap.call1 (intrinsic JsHeap.IteratorIntrinsic.toObject) (JsHeap.undefined()) receiver
            // Primitive strings have indexed storage; the callback sees their stable wrapper.
            let source = if isString receiver then receiver else self
            let len = lengthOf source
            requireCallback callback
            let sourceIsArr = isArray source
            let mutable i = if step > 0L then 0L else len - 1L
            let stop = if step > 0L then len else -1L
            let mutable accumulator = initial
            if not seeded then
                let mutable foundSeed = false
                while i <> stop && not foundSeed do
                    if sourceIsArr && JsHeap.arrayHasIndex source i then
                        accumulator <- JsHeap.arrayGetIndex source i
                        foundSeed <- true
                    elif hasItem source i then
                        accumulator <- itemAt source i
                        foundSeed <- true
                    else
                        i <- i + step
                if not foundSeed then
                    JsHeap.throwValue (typeError (JsHeap.stringLiteral "Reduce of empty array with no initial value")) |> ignore
                i <- i + step
            while i <> stop do
                if sourceIsArr && JsHeap.arrayHasIndex source i then
                    accumulator <- callback4 callback (JsHeap.undefined()) accumulator (JsHeap.arrayGetIndex source i) i self
                elif hasItem source i then
                    accumulator <- callback4 callback (JsHeap.undefined()) accumulator (itemAt source i) i self
                i <- i + step
            accumulator

        and arrayReduce (thisArg: JsHeap.Value) (callback: JsHeap.Value) (initialValue: JsHeap.Value) =
            reduceInDirection thisArg callback initialValue (JsArgs.count (JsArgs.current()) >= 2L) 1L

        and arrayReduceRight (thisArg: JsHeap.Value) (callback: JsHeap.Value) (initialValue: JsHeap.Value) =
            reduceInDirection thisArg callback initialValue (JsArgs.count (JsArgs.current()) >= 2L) -1L

        and findValue (thisArg: JsHeap.Value) (callback: JsHeap.Value) (callbackThis: JsHeap.Value) (step: int64) =
            let len = lengthOf thisArg
            requireCallback callback
            let thisIsArr = isArray thisArg
            let mutable i = if step > 0L then 0L else len - 1L
            let stop = if step > 0L then len else -1L
            let mutable result = JsHeap.undefined()
            while i <> stop do
                let value =
                    if thisIsArr && JsHeap.arrayHasIndex thisArg i then
                        JsHeap.arrayGetIndex thisArg i
                    else
                        itemAt thisArg i
                if truthy (callback3 callback callbackThis value i thisArg) then
                    // The predicate can mutate or delete the element, or it can be a getter.
                    result <- value
                    i <- stop
                else
                    i <- i + step
            result

        and arrayFind (thisArg: JsHeap.Value) (callback: JsHeap.Value) (callbackThis: JsHeap.Value) =
            findValue thisArg callback callbackThis 1L

        and findIndexInDirection (thisArg: JsHeap.Value) (callback: JsHeap.Value) (callbackThis: JsHeap.Value) (step: int64) =
            let len = lengthOf thisArg
            requireCallback callback
            let thisIsArr = isArray thisArg
            let mutable i = if step > 0L then 0L else len - 1L
            let stop = if step > 0L then len else -1L
            let mutable result = -1L
            while i <> stop do
                let value =
                    if thisIsArr && JsHeap.arrayHasIndex thisArg i then
                        JsHeap.arrayGetIndex thisArg i
                    else
                        itemAt thisArg i
                if truthy (callback3 callback callbackThis value i thisArg) then
                    result <- i
                    i <- stop
                else
                    i <- i + step
            JsHeap.int result

        and arrayFindIndex (thisArg: JsHeap.Value) (callback: JsHeap.Value) (callbackThis: JsHeap.Value) =
            findIndexInDirection thisArg callback callbackThis 1L

        and arrayFindLast (thisArg: JsHeap.Value) (callback: JsHeap.Value) (callbackThis: JsHeap.Value) =
            findValue thisArg callback callbackThis -1L

        and arrayFindLastIndex (thisArg: JsHeap.Value) (callback: JsHeap.Value) (callbackThis: JsHeap.Value) =
            findIndexInDirection thisArg callback callbackThis -1L

        and arrayEvery (thisArg: JsHeap.Value) (callback: JsHeap.Value) (callbackThis: JsHeap.Value) =
            let len = lengthOf thisArg
            requireCallback callback
            let thisIsArr = isArray thisArg
            let mutable result = true
            let mutable i = 0L
            while i < len && result do
                if thisIsArr && JsHeap.arrayHasIndex thisArg i then
                    if not (truthy (callback3 callback callbackThis (JsHeap.arrayGetIndex thisArg i) i thisArg)) then
                        result <- false
                elif hasItem thisArg i && not (truthy (callback3 callback callbackThis (itemAt thisArg i) i thisArg)) then
                    result <- false
                i <- i + 1L
            JsHeap.bool result

        and arraySome (thisArg: JsHeap.Value) (callback: JsHeap.Value) (callbackThis: JsHeap.Value) =
            let len = lengthOf thisArg
            requireCallback callback
            let thisIsArr = isArray thisArg
            let mutable result = false
            let mutable i = 0L
            while i < len && not result do
                if thisIsArr && JsHeap.arrayHasIndex thisArg i then
                    if truthy (callback3 callback callbackThis (JsHeap.arrayGetIndex thisArg i) i thisArg) then
                        result <- true
                elif hasItem thisArg i && truthy (callback3 callback callbackThis (itemAt thisArg i) i thisArg) then
                    result <- true
                i <- i + 1L
            JsHeap.bool result

        and compareResult (value: JsHeap.Value) =
            if JsHeap.isSmi value then
                JsHeap.intValue value
            else
                let bits = JsHeap.float64Bits value
                let expMask = 9218868437227405312L
                let mantissaMask = 4503599627370495L
                if (bits &&& expMask) = expMask && (bits &&& mantissaMask) <> 0L then
                    0L
                else
                    Float.cmp bits (Float.fromInt 0L)

        and stringCompare (left: JsHeap.Value) (right: JsHeap.Value) =
            let a = JsHeap.toString left
            let b = JsHeap.toString right
            let alen = JsHeap.stringLength a
            let blen = JsHeap.stringLength b
            let minLen = if alen < blen then alen else blen
            let mutable i = 0L
            let mutable result = 0L
            while i < minLen && result = 0L do
                let ac = JsHeap.stringCharCodeAt a i
                let bc = JsHeap.stringCharCodeAt b i
                if ac < bc then result <- -1L
                elif ac > bc then result <- 1L
                i <- i + 1L
            if result <> 0L then result
            elif alen < blen then -1L
            elif alen > blen then 1L
            else 0L

        and sortCompare (compareFn: JsHeap.Value) (left: JsHeap.Value) (right: JsHeap.Value) =
            let leftKind = JsHeap.kind left
            let rightKind = JsHeap.kind right
            if leftKind = JsHeap.ValueKind.undefined then
                if rightKind = JsHeap.ValueKind.undefined then 0L else 1L
            elif rightKind = JsHeap.ValueKind.undefined then
                -1L
            elif isFunction compareFn then
                compareResult (JsHeap.call2 compareFn (JsHeap.undefined()) left right)
            else
                stringCompare left right

        and arraySort (thisArg: JsHeap.Value) (compareFn: JsHeap.Value) =
            let len = lengthOf thisArg
            if len > 1L && JsHeap.obj_integrity_level thisArg >= 3L then
                JsHeap.throwValue (integrityError 3L) |> ignore
            let values = JsHeap.newArray 0L
            let thisIsArr = isArray thisArg
            let mutable undefinedCount = 0L
            let mutable scan = 0L
            while scan < len do
                if thisIsArr && JsHeap.arrayHasIndex thisArg scan then
                    let value = JsHeap.arrayGetIndex thisArg scan
                    if value = JsHeap.undefined() then
                        undefinedCount <- undefinedCount + 1L
                    else
                        JsHeap.arrayPush values value |> ignore
                elif hasItem thisArg scan then
                    let value = itemAt thisArg scan
                    if value = JsHeap.undefined() then
                        undefinedCount <- undefinedCount + 1L
                    else
                        JsHeap.arrayPush values value |> ignore
                scan <- scan + 1L

            let sortLen = JsHeap.arrayLength values
            if sortLen > 1L then
                let hasCompare = isFunction compareFn
                let scratch = JsHeap.newArray sortLen
                let mutable source = values
                let mutable dest = scratch
                let mutable width = 1L
                while width < sortLen do
                    let mutable leftStart = 0L
                    while leftStart < sortLen do
                        let mid =
                            if leftStart + width < sortLen then leftStart + width else sortLen
                        let rightEnd =
                            if leftStart + width + width < sortLen then leftStart + width + width else sortLen
                        let mutable left = leftStart
                        let mutable right = mid
                        let mutable out = leftStart
                        while left < mid && right < rightEnd do
                            let leftValue = JsHeap.arrayGetIndex source left
                            let rightValue = JsHeap.arrayGetIndex source right
                            let cmp =
                                if hasCompare then
                                    compareResult (JsHeap.call2 compareFn (JsHeap.undefined()) leftValue rightValue)
                                else
                                    stringCompare leftValue rightValue
                            if cmp <= 0L then
                                JsHeap.arraySet dest out leftValue |> ignore
                                left <- left + 1L
                            else
                                JsHeap.arraySet dest out rightValue |> ignore
                                right <- right + 1L
                            out <- out + 1L
                        while left < mid do
                            JsHeap.arraySet dest out (JsHeap.arrayGetIndex source left) |> ignore
                            left <- left + 1L
                            out <- out + 1L
                        while right < rightEnd do
                            JsHeap.arraySet dest out (JsHeap.arrayGetIndex source right) |> ignore
                            right <- right + 1L
                            out <- out + 1L
                        leftStart <- leftStart + width + width
                    let oldSource = source
                    source <- dest
                    dest <- oldSource
                    width <- width + width

                let fastWrite = thisIsArr && JsHeap.obj_integrity_level thisArg = 0L && JsHeap.arrayLength thisArg >= sortLen
                let mutable write = 0L
                while write < sortLen do
                    let elem = JsHeap.arrayGetIndex source write
                    if fastWrite then JsHeap.arraySet thisArg write elem |> ignore
                    else setItem thisArg write elem
                    write <- write + 1L
                while write < sortLen + undefinedCount do
                    setItem thisArg write (JsHeap.undefined())
                    write <- write + 1L
                while write < len do
                    deleteItem thisArg write
                    write <- write + 1L
            else
                let mutable write = 0L
                while write < sortLen do
                    setItem thisArg write (JsHeap.arrayGetIndex values write)
                    write <- write + 1L
                while write < sortLen + undefinedCount do
                    setItem thisArg write (JsHeap.undefined())
                    write <- write + 1L
                while write < len do
                    deleteItem thisArg write
                    write <- write + 1L
            thisArg

        and arrayToSorted (thisArg: JsHeap.Value) (compareFn: JsHeap.Value) =
            let len = lengthOf thisArg
            if compareFn <> JsHeap.undefined() && not (isFunction compareFn) then
                JsHeap.throwValue (typeError (JsHeap.stringLiteral "The comparison function must be either a function or undefined")) |> ignore
            let copy = JsHeap.newArray len
            let mutable i = 0L
            while i < len do
                JsHeap.arraySet copy i (itemAt thisArg i) |> ignore
                i <- i + 1L
            arraySort copy compareFn

        and arrayToReversed (thisArg: JsHeap.Value) =
            let len = lengthOf thisArg
            let copy = JsHeap.newArray len
            let mutable i = 0L
            while i < len do
                JsHeap.arraySet copy i (itemAt thisArg (len - 1L - i)) |> ignore
                i <- i + 1L
            copy

        let globalObj = JsHeap.globalThis()
        let arrayCtor = JsHeap.functionValue arrayConstructor (JsHeap.nameLiteral "Array")
        let arrayProtoValue = arrayPrototype
        if usable arrayProtoValue then
            JsObjectDef.ofValue<ArrayConstructorBrand> arrayCtor
                |> JsObjectDef.defineProperty
                    (JsHeap.nameLiteral "prototype")
                    arrayProtoValue
                    false
                    false
                    false
                |> JsObjectDef.defineNamedMethod
                    (JsHeap.nameLiteral "isArray")
                    (JsHeap.nameLiteral "Array.isArray")
                    arrayIsArrayStatic
                |> JsObjectDef.defineNamedMethod
                    (JsHeap.nameLiteral "from")
                    (JsHeap.nameLiteral "Array.from")
                    arrayFromStatic
                |> JsObjectDef.defineNamedMethod
                    (JsHeap.nameLiteral "of")
                    (JsHeap.nameLiteral "Array.of")
                    arrayOfStatic
                |> JsObjectDef.value
                |> ignore

            // One function object is both Array.prototype.values and
            // Array.prototype[Symbol.iterator]; the iteration protocol compares
            // against it to know array iteration has not been replaced.
            let arrayIteratorFn = JsHeap.functionValue arrayValues (JsHeap.nameLiteral "values")
            JsHeap.runtimeContextSet JsHeap.RuntimeContextSlot.arrayIteratorFunction arrayIteratorFn |> ignore

            // %ArrayIteratorPrototype%: own `next` and @@toStringTag; @@iterator is
            // inherited from %IteratorPrototype%. `next` must stay an own shape data
            // property: the pristine check (array_iter_pristine) reads its slot.
            let arrayIteratorProto = JsHeap.newObjectWithPrototype (iteratorPrototype ())
            let arrayIteratorNextFn = JsHeap.functionValue arrayIteratorNext (JsHeap.nameLiteral "next")
            JsObjectDef.ofValue<ArrayIteratorPrototypeBrand> arrayIteratorProto
                |> JsObjectDef.defineProperty (JsHeap.nameLiteral "next") arrayIteratorNextFn true false true
                |> JsObjectDef.defineProperty
                    (JsHeap.nameLiteral "@@3")
                    (JsHeap.stringLiteral "Array Iterator")
                    false
                    false
                    true
                |> JsObjectDef.value
                |> ignore
            JsHeap.runtimeContextSet JsHeap.RuntimeContextSlot.arrayIteratorPrototype arrayIteratorProto |> ignore
            JsHeap.runtimeContextSet JsHeap.RuntimeContextSlot.arrayIteratorNext arrayIteratorNextFn |> ignore
            JsHeap.arraySet
                (iteratorIntrinsics ())
                JsHeap.IteratorIntrinsic.arrayIteratorStep
                (JsHeap.functionValue arrayIteratorStep (JsHeap.nameLiteral "arrayIteratorStep"))
            |> ignore

            // ErrorRuntime is installed before ArrayRuntime. Preserve the
            // realm's original prototypes in the traced intrinsics array:
            // declaration/TDZ errors must not consult author-replaced globals.
            let realmIntrinsics = iteratorIntrinsics ()
            let globalObject = JsHeap.globalThis ()
            JsHeap.arraySet realmIntrinsics JsHeap.IteratorIntrinsic.errorReferencePrototype
                (JsHeap.get (JsHeap.get globalObject (JsHeap.nameLiteral "ReferenceError"))
                    (JsHeap.nameLiteral "prototype")) |> ignore
            JsHeap.arraySet realmIntrinsics JsHeap.IteratorIntrinsic.errorTypePrototype
                (JsHeap.get (JsHeap.get globalObject (JsHeap.nameLiteral "TypeError"))
                    (JsHeap.nameLiteral "prototype")) |> ignore
            JsHeap.arraySet realmIntrinsics JsHeap.IteratorIntrinsic.errorSyntaxPrototype
                (JsHeap.get (JsHeap.get globalObject (JsHeap.nameLiteral "SyntaxError"))
                    (JsHeap.nameLiteral "prototype")) |> ignore

            JsObjectDef.ofValue<ArrayPrototypeBrand> arrayProtoValue
                |> JsObjectDef.defineProperty
                    (JsHeap.nameLiteral "constructor")
                    arrayCtor
                    true
                    false
                    true
                |> JsObjectDef.defineNamedMethod
                    (JsHeap.nameLiteral "keys")
                    (JsHeap.nameLiteral "keys")
                    arrayKeys
                |> JsObjectDef.defineProperty
                    (JsHeap.nameLiteral "values")
                    arrayIteratorFn
                    true
                    false
                    true
                |> JsObjectDef.defineNamedMethod
                    (JsHeap.nameLiteral "entries")
                    (JsHeap.nameLiteral "entries")
                    arrayEntries
                |> JsObjectDef.defineProperty
                    (JsHeap.nameLiteral "@@1")
                    arrayIteratorFn
                    true
                    false
                    true
                |> JsObjectDef.defineNamedMethod
                    (JsHeap.nameLiteral "forEach")
                    (JsHeap.nameLiteral "Array.prototype.forEach")
                    arrayForEach
                |> JsObjectDef.defineNamedMethod
                    (JsHeap.nameLiteral "map")
                    (JsHeap.nameLiteral "Array.prototype.map")
                    arrayMap
                |> JsObjectDef.defineNamedMethod
                    (JsHeap.nameLiteral "filter")
                    (JsHeap.nameLiteral "Array.prototype.filter")
                    arrayFilter
                |> JsObjectDef.defineNamedMethod
                    (JsHeap.nameLiteral "flatMap")
                    (JsHeap.nameLiteral "Array.prototype.flatMap")
                    arrayFlatMap
                |> JsObjectDef.defineNamedMethod
                    (JsHeap.nameLiteral "flat")
                    (JsHeap.nameLiteral "Array.prototype.flat")
                    arrayFlat
                |> JsObjectDef.defineNamedMethod
                    (JsHeap.nameLiteral "indexOf")
                    (JsHeap.nameLiteral "Array.prototype.indexOf")
                    arrayIndexOf
                |> JsObjectDef.defineNamedMethod
                    (JsHeap.nameLiteral "includes")
                    (JsHeap.nameLiteral "Array.prototype.includes")
                    arrayIncludes
                |> JsObjectDef.defineNamedMethod
                    (JsHeap.nameLiteral "join")
                    (JsHeap.nameLiteral "Array.prototype.join")
                    arrayJoin
                |> JsObjectDef.defineNamedMethod
                    (JsHeap.nameLiteral "toString")
                    (JsHeap.nameLiteral "Array.prototype.toString")
                    arrayToString
                |> JsObjectDef.defineNamedMethod
                    (JsHeap.nameLiteral "fill")
                    (JsHeap.nameLiteral "Array.prototype.fill")
                    arrayFill
                |> JsObjectDef.defineNamedMethod
                    (JsHeap.nameLiteral "slice")
                    (JsHeap.nameLiteral "Array.prototype.slice")
                    arraySlice
                |> JsObjectDef.defineNamedMethod
                    (JsHeap.nameLiteral "reverse")
                    (JsHeap.nameLiteral "Array.prototype.reverse")
                    arrayReverse
                |> JsObjectDef.defineNamedMethod
                    (JsHeap.nameLiteral "pop")
                    (JsHeap.nameLiteral "Array.prototype.pop")
                    arrayPop
                |> JsObjectDef.defineNamedMethod
                    (JsHeap.nameLiteral "shift")
                    (JsHeap.nameLiteral "Array.prototype.shift")
                    arrayShift
                |> JsObjectDef.defineNamedMethod
                    (JsHeap.nameLiteral "unshift")
                    (JsHeap.nameLiteral "Array.prototype.unshift")
                    arrayUnshift
                |> JsObjectDef.defineNamedMethod
                    (JsHeap.nameLiteral "splice")
                    (JsHeap.nameLiteral "Array.prototype.splice")
                    arraySplice
                |> JsObjectDef.defineNamedMethod
                    (JsHeap.nameLiteral "concat")
                    (JsHeap.nameLiteral "Array.prototype.concat")
                    arrayConcat
                |> JsObjectDef.defineNamedMethod
                    (JsHeap.nameLiteral "reduce")
                    (JsHeap.nameLiteral "Array.prototype.reduce")
                    arrayReduce
                |> JsObjectDef.defineNamedMethod
                    (JsHeap.nameLiteral "reduceRight")
                    (JsHeap.nameLiteral "Array.prototype.reduceRight")
                    arrayReduceRight
                |> JsObjectDef.defineNamedMethod
                    (JsHeap.nameLiteral "find")
                    (JsHeap.nameLiteral "Array.prototype.find")
                    arrayFind
                |> JsObjectDef.defineNamedMethod
                    (JsHeap.nameLiteral "findIndex")
                    (JsHeap.nameLiteral "Array.prototype.findIndex")
                    arrayFindIndex
                |> JsObjectDef.defineNamedMethod
                    (JsHeap.nameLiteral "findLast")
                    (JsHeap.nameLiteral "Array.prototype.findLast")
                    arrayFindLast
                |> JsObjectDef.defineNamedMethod
                    (JsHeap.nameLiteral "findLastIndex")
                    (JsHeap.nameLiteral "Array.prototype.findLastIndex")
                    arrayFindLastIndex
                |> JsObjectDef.defineNamedMethod
                    (JsHeap.nameLiteral "every")
                    (JsHeap.nameLiteral "Array.prototype.every")
                    arrayEvery
                |> JsObjectDef.defineNamedMethod
                    (JsHeap.nameLiteral "some")
                    (JsHeap.nameLiteral "Array.prototype.some")
                    arraySome
                |> JsObjectDef.defineNamedMethod
                    (JsHeap.nameLiteral "sort")
                    (JsHeap.nameLiteral "Array.prototype.sort")
                    arraySort
                |> JsObjectDef.defineNamedMethod
                    (JsHeap.nameLiteral "toSorted")
                    (JsHeap.nameLiteral "Array.prototype.toSorted")
                    arrayToSorted
                |> JsObjectDef.defineNamedMethod
                    (JsHeap.nameLiteral "toReversed")
                    (JsHeap.nameLiteral "Array.prototype.toReversed")
                    arrayToReversed
                |> ignore
            publishValue globalObj (JsHeap.nameLiteral "Array") arrayCtor |> ignore
            arrayProtoValue
        else
            JsHeap.undefined()
    @>
