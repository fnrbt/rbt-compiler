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

let prototypeMethodsQuotation : Expr<JsHeap.Value> =
    <@
        let rec isUndefinedOrNull (value: JsHeap.Value) =
            let kind = JsHeap.kind value
            kind = JsHeap.ValueKind.undefined || kind = JsHeap.ValueKind.null_

        and usable (value: JsHeap.Value) =
            not (isUndefinedOrNull value)

        and isFunction (value: JsHeap.Value) =
            JsHeap.kind value = JsHeap.ValueKind.function_

        and isArray (value: JsHeap.Value) =
            JsHeap.kind value = JsHeap.ValueKind.array

        and isString (value: JsHeap.Value) =
            JsHeap.kind value = JsHeap.ValueKind.string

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

        and intOrZero (value: JsHeap.Value) =
            if JsHeap.kind value = JsHeap.ValueKind.number then
                Float.toInt (JsHeap.float64Bits value)
            else
                0L

        and lengthOf (value: JsHeap.Value) =
            let lengthValue = JsHeap.get value (JsHeap.nameLiteral "length")
            let length = intOrZero lengthValue
            if length > 0L then length else 0L

        and itemAt (arrayLike: JsHeap.Value) (index: int64) =
            JsHeap.getByValue arrayLike (JsHeap.int index)

        and hasItem (arrayLike: JsHeap.Value) (index: int64) =
            if isArray arrayLike then
                JsHeap.arrayHasIndex arrayLike index
            else
                JsHeap.kind (itemAt arrayLike index) <> JsHeap.ValueKind.undefined

        and setItem (arrayLike: JsHeap.Value) (index: int64) (value: JsHeap.Value) =
            JsHeap.setByValue arrayLike (JsHeap.int index) value |> ignore

        and setLength (arrayLike: JsHeap.Value) (length: int64) =
            JsHeap.set arrayLike (JsHeap.nameLiteral "length") (JsHeap.int length) |> ignore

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
            if isArray value then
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

        and appendFlatMappedOrValue (result: JsHeap.Value) (value: JsHeap.Value) =
            if isArray value then
                let len = lengthOf value
                let mutable i = 0L
                while i < len do
                    if hasItem value i then
                        JsHeap.arrayPush result (itemAt value i) |> ignore
                    i <- i + 1L
            else
                JsHeap.arrayPush result value |> ignore
            result

        and arrayLengthArg (value: JsHeap.Value) =
            if JsHeap.kind value = JsHeap.ValueKind.number then
                let bits = JsHeap.float64Bits value
                let length = Float.toInt bits
                if length >= 0L && Float.cmp bits (Float.fromInt length) = 0L then
                    length
                else
                    -1L
            else
                -1L

        and arrayConstructor (_thisArg: JsHeap.Value) (_value: JsHeap.Value) =
            let args = JsArgs.current()
            let argc = JsArgs.count args
            if argc = 1L then
                let first = JsArgs.at args 0L
                let length = arrayLengthArg first
                if length >= 0L then
                    JsHeap.newArray length
                else
                    let result = JsHeap.newArray 0L
                    JsHeap.arrayPush result first |> ignore
                    result
            else
                let result = JsHeap.newArray 0L
                let mutable i = 0L
                while i < argc do
                    JsHeap.arrayPush result (JsArgs.at args i) |> ignore
                    i <- i + 1L
                result

        and arrayIsArrayStatic (_thisArg: JsHeap.Value) (value: JsHeap.Value) =
            JsHeap.bool (isArray value)

        and arrayOfStatic (_thisArg: JsHeap.Value) (_value: JsHeap.Value) =
            let args = JsArgs.current()
            let argc = JsArgs.count args
            let result = JsHeap.newArray 0L
            let mutable i = 0L
            while i < argc do
                JsHeap.arrayPush result (JsArgs.at args i) |> ignore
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
            let iteratorFn = JsHeap.getByValue source (JsHeap.wellKnownSymbol 1L)
            // Copy an array directly only while iterating it is unobservable: both
            // Array.prototype[Symbol.iterator] and %ArrayIteratorPrototype%.next are
            // the engine's own.
            if isArray source
               && not (isFunction mapper)
               && iteratorFn = JsHeap.runtimeContextGet JsHeap.RuntimeContextSlot.arrayIteratorFunction
               && JsHeap.get
                    (JsHeap.runtimeContextGet JsHeap.RuntimeContextSlot.arrayIteratorPrototype)
                    (JsHeap.nameLiteral "next")
                    = JsHeap.runtimeContextGet JsHeap.RuntimeContextSlot.arrayIteratorNext then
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

        and callback3 (callback: JsHeap.Value) (thisArg: JsHeap.Value) (value: JsHeap.Value) (index: int64) (self: JsHeap.Value) =
            if isFunction callback then
                JsHeap.call3 callback thisArg value (JsHeap.int index) self
            else
                JsHeap.undefined()

        and callback4
            (callback: JsHeap.Value)
            (thisArg: JsHeap.Value)
            (accumulator: JsHeap.Value)
            (value: JsHeap.Value)
            (index: int64)
            (self: JsHeap.Value)
            =
            if isFunction callback then
                JsHeap.call4 callback thisArg accumulator value (JsHeap.int index) self
            else
                accumulator

        and arrayForEach (thisArg: JsHeap.Value) (callback: JsHeap.Value) (callbackThis: JsHeap.Value) =
            let len = lengthOf thisArg
            let mutable i = 0L
            while i < len do
                if hasItem thisArg i then
                    callback3 callback callbackThis (itemAt thisArg i) i thisArg |> ignore
                i <- i + 1L
            JsHeap.undefined()

        and arrayMap (thisArg: JsHeap.Value) (callback: JsHeap.Value) (callbackThis: JsHeap.Value) =
            let len = lengthOf thisArg
            let result = JsHeap.newArray len
            let mutable i = 0L
            while i < len do
                if hasItem thisArg i then
                    setItem result i (callback3 callback callbackThis (itemAt thisArg i) i thisArg)
                i <- i + 1L
            result

        and arrayFilter (thisArg: JsHeap.Value) (callback: JsHeap.Value) (callbackThis: JsHeap.Value) =
            let len = lengthOf thisArg
            let result = JsHeap.newArray 0L
            let mutable i = 0L
            while i < len do
                if hasItem thisArg i then
                    let value = itemAt thisArg i
                    if truthy (callback3 callback callbackThis value i thisArg) then
                        JsHeap.arrayPush result value |> ignore
                i <- i + 1L
            result

        and arrayFlatMap (thisArg: JsHeap.Value) (callback: JsHeap.Value) (callbackThis: JsHeap.Value) =
            let len = lengthOf thisArg
            let result = JsHeap.newArray 0L
            let mutable i = 0L
            while i < len do
                if hasItem thisArg i then
                    let mapped = callback3 callback callbackThis (itemAt thisArg i) i thisArg
                    appendFlatMappedOrValue result mapped |> ignore
                i <- i + 1L
            result

        and appendFlat (result: JsHeap.Value) (value: JsHeap.Value) (depth: int64) =
            if depth > 0L && isArray value then
                let len = lengthOf value
                let mutable i = 0L
                while i < len do
                    if hasItem value i then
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
            let result = JsHeap.newArray 0L
            let len = lengthOf thisArg
            let mutable i = 0L
            while i < len do
                if hasItem thisArg i then
                    appendFlat result (itemAt thisArg i) depth |> ignore
                i <- i + 1L
            result

        and arrayKeys (thisArg: JsHeap.Value) =
            let len = lengthOf thisArg
            let result = JsHeap.newArray 0L
            let mutable i = 0L
            while i < len do
                JsHeap.arrayPush result (JsHeap.int i) |> ignore
                i <- i + 1L
            result

        and arrayValues (thisArg: JsHeap.Value) =
            let len = lengthOf thisArg
            let result = JsHeap.newArray 0L
            let mutable i = 0L
            while i < len do
                JsHeap.arrayPush result (itemAt thisArg i) |> ignore
                i <- i + 1L
            result

        and arrayEntries (thisArg: JsHeap.Value) =
            let len = lengthOf thisArg
            let result = JsHeap.newArray 0L
            let mutable i = 0L
            while i < len do
                let pair = JsHeap.newArray 2L
                setItem pair 0L (JsHeap.int i)
                setItem pair 1L (itemAt thisArg i)
                JsHeap.arrayPush result pair |> ignore
                i <- i + 1L
            result

        and iteratorIdentity (thisArg: JsHeap.Value) =
            thisArg

        and iteratorResult (value: JsHeap.Value) (done_: bool) =
            let result = JsHeap.newObject()
            JsHeap.defineOwnData result (JsHeap.nameLiteral "value") value |> ignore
            JsHeap.defineOwnData result (JsHeap.nameLiteral "done") (JsHeap.bool done_) |> ignore
            result

        and iteratorIndexOf (iterator: JsHeap.Value) =
            let indexValue = JsHeap.hiddenGet iterator JsHeap.HiddenSlot.iteratorIndex
            if JsHeap.kind indexValue = JsHeap.ValueKind.number then JsHeap.intValue indexValue else 0L

        and setIteratorIndex (iterator: JsHeap.Value) (index: int64) =
            JsHeap.hiddenSet iterator JsHeap.HiddenSlot.iteratorIndex (JsHeap.int index) |> ignore

        and arrayIteratorNext (thisArg: JsHeap.Value) =
            let source = JsHeap.hiddenGet thisArg JsHeap.HiddenSlot.arrayIteratorSource
            let index = iteratorIndexOf thisArg
            let len = lengthOf source
            if index < len then
                let value = itemAt source index
                setIteratorIndex thisArg (index + 1L)
                iteratorResult value false
            else
                iteratorResult (JsHeap.undefined()) true

        and arrayValueIterator (thisArg: JsHeap.Value) =
            // `next` and @@iterator live on the shared %ArrayIteratorPrototype%, so a
            // page that replaces `next` there is seen by every array iteration (and
            // the iteration protocol can tell that it has not been replaced).
            let iterator =
                JsHeap.newObjectWithPrototype
                    (JsHeap.runtimeContextGet JsHeap.RuntimeContextSlot.arrayIteratorPrototype)
            JsHeap.hiddenSet iterator JsHeap.HiddenSlot.arrayIteratorSource thisArg |> ignore
            JsHeap.hiddenSet iterator JsHeap.HiddenSlot.iteratorIndex (JsHeap.int 0L) |> ignore
            iterator

        and arrayIndexOf (thisArg: JsHeap.Value) (search: JsHeap.Value) (fromIndex: JsHeap.Value) =
            let len = lengthOf thisArg
            let mutable i = clampIndex len 0L fromIndex
            let mutable result = -1L
            while i < len && result < 0L do
                if hasItem thisArg i && strictEqual (itemAt thisArg i) search then
                    result <- i
                i <- i + 1L
            JsHeap.int result

        and arrayIncludes (thisArg: JsHeap.Value) (search: JsHeap.Value) (fromIndex: JsHeap.Value) =
            let len = lengthOf thisArg
            let mutable i = clampIndex len 0L fromIndex
            let mutable found = false
            while i < len && not found do
                if sameValueZero (itemAt thisArg i) search then
                    found <- true
                i <- i + 1L
            JsHeap.bool found

        /// True when ToString of the value cannot run user code (it is not an object).
        and isPrimitiveForJoin (value: JsHeap.Value) =
            let kind = JsHeap.kind value
            kind <> JsHeap.ValueKind.object
            && kind <> JsHeap.ValueKind.array
            && kind <> JsHeap.ValueKind.function_
            && kind <> JsHeap.ValueKind.other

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
                    let strings = JsHeap.newArray 0L
                    let mutable i = 0L
                    while i < len do
                        let item = itemAt thisArg i
                        if isUndefinedOrNull item then
                            JsHeap.arrayPush strings (JsHeap.stringLiteral "") |> ignore
                        else
                            JsHeap.arrayPush strings (JsHeap.toString item) |> ignore
                        i <- i + 1L
                    JsHeap.arrayJoinFast strings separator
            else
                let sep =
                    if separator = JsHeap.undefined() then
                        JsHeap.stringLiteral ","
                    else
                        JsHeap.toString separator
                let len = lengthOf thisArg
                let mutable out = JsHeap.stringLiteral ""
                let mutable i = 0L
                while i < len do
                    if i > 0L then
                        out <- JsHeap.concat out sep
                    let item = itemAt thisArg i
                    if not (isUndefinedOrNull item) then
                        out <- JsHeap.concat out (JsHeap.toString item)
                    i <- i + 1L
                out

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
            let mutable i = startIndex
            while i < endIndex do
                setItem thisArg i value
                i <- i + 1L
            thisArg

        and arraySlice (thisArg: JsHeap.Value) (startArg: JsHeap.Value) (endArg: JsHeap.Value) =
            let len = lengthOf thisArg
            let startIndex = clampIndex len 0L startArg
            let endIndex = clampIndex len len endArg
            let result = JsHeap.newArray 0L
            let mutable i = startIndex
            while i < endIndex do
                if hasItem thisArg i then
                    JsHeap.arrayPush result (itemAt thisArg i) |> ignore
                else
                    appendHole result
                i <- i + 1L
            result

        and arrayReverse (thisArg: JsHeap.Value) =
            let len = lengthOf thisArg
            let mutable leftIndex = 0L
            let mutable rightIndex = len - 1L
            while leftIndex < rightIndex do
                let leftPresent = hasItem thisArg leftIndex
                let rightPresent = hasItem thisArg rightIndex
                let left = itemAt thisArg leftIndex
                let right = itemAt thisArg rightIndex
                if rightPresent then setItem thisArg leftIndex right else JsHeap.arraySetHole thisArg leftIndex |> ignore
                if leftPresent then setItem thisArg rightIndex left else JsHeap.arraySetHole thisArg rightIndex |> ignore
                leftIndex <- leftIndex + 1L
                rightIndex <- rightIndex - 1L
            thisArg

        and arrayUnshift (thisArg: JsHeap.Value) =
            let args = JsArgs.current()
            let count = JsArgs.count args
            let len = lengthOf thisArg
            if count > 0L then
                let mutable i = len - 1L
                while i >= 0L do
                    if hasItem thisArg i then
                        setItem thisArg (i + count) (itemAt thisArg i)
                    else
                        JsHeap.arraySetHole thisArg (i + count) |> ignore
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
                if argc <= 1L then
                    len - start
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
            let removed = JsHeap.newArray 0L
            let mutable ri = 0L
            while ri < deleteCount do
                if hasItem thisArg (start + ri) then
                    JsHeap.arrayPush removed (itemAt thisArg (start + ri)) |> ignore
                else
                    appendHole removed
                ri <- ri + 1L
            if insertCount < deleteCount then
                let mutable i = start + deleteCount
                while i < len do
                    if hasItem thisArg i then
                        setItem thisArg (i - deleteCount + insertCount) (itemAt thisArg i)
                    else
                        JsHeap.arraySetHole thisArg (i - deleteCount + insertCount) |> ignore
                    i <- i + 1L
                let mutable clearIndex = len - deleteCount + insertCount
                while clearIndex < len do
                    JsHeap.arraySetHole thisArg clearIndex |> ignore
                    clearIndex <- clearIndex + 1L
            elif insertCount > deleteCount then
                let mutable i = len - 1L
                while i >= start + deleteCount do
                    if hasItem thisArg i then
                        setItem thisArg (i + insertCount - deleteCount) (itemAt thisArg i)
                    else
                        JsHeap.arraySetHole thisArg (i + insertCount - deleteCount) |> ignore
                    i <- i - 1L
            let mutable ii = 0L
            while ii < insertCount do
                setItem thisArg (start + ii) (JsArgs.at args (ii + 2L))
                ii <- ii + 1L
            setLength thisArg (len - deleteCount + insertCount)
            removed

        and arrayConcat (thisArg: JsHeap.Value) =
            let args = JsArgs.current()
            let argc = JsArgs.count args
            let result = JsHeap.newArray 0L
            appendConcatArrayOrValue result thisArg |> ignore
            let mutable i = 0L
            while i < argc do
                appendConcatArrayOrValue result (JsArgs.at args i) |> ignore
                i <- i + 1L
            result

        and arrayReduce (thisArg: JsHeap.Value) (callback: JsHeap.Value) (initialValue: JsHeap.Value) =
            let len = lengthOf thisArg
            let mutable i = 0L
            let mutable accumulator = initialValue
            if accumulator = JsHeap.undefined() then
                while i < len && not (hasItem thisArg i) do
                    i <- i + 1L
                if i < len then
                    accumulator <- itemAt thisArg i
                    i <- i + 1L
            while i < len do
                if hasItem thisArg i then
                    accumulator <- callback4 callback (JsHeap.undefined()) accumulator (itemAt thisArg i) i thisArg
                i <- i + 1L
            accumulator

        and arrayReduceRight (thisArg: JsHeap.Value) (callback: JsHeap.Value) (initialValue: JsHeap.Value) =
            let len = lengthOf thisArg
            let mutable i = len - 1L
            let mutable accumulator = initialValue
            if accumulator = JsHeap.undefined() then
                while i >= 0L && not (hasItem thisArg i) do
                    i <- i - 1L
                if i >= 0L then
                    accumulator <- itemAt thisArg i
                    i <- i - 1L
                else
                    i <- -1L
            while i >= 0L do
                if hasItem thisArg i then
                    accumulator <- callback4 callback (JsHeap.undefined()) accumulator (itemAt thisArg i) i thisArg
                i <- i - 1L
            accumulator

        and arrayFind (thisArg: JsHeap.Value) (callback: JsHeap.Value) (callbackThis: JsHeap.Value) =
            let len = lengthOf thisArg
            let mutable foundIndex = -1L
            let mutable i = 0L
            while i < len && foundIndex < 0L do
                let value = itemAt thisArg i
                if truthy (callback3 callback callbackThis value i thisArg) then
                    foundIndex <- i
                i <- i + 1L
            if foundIndex >= 0L then itemAt thisArg foundIndex else JsHeap.undefined()

        and arrayFindIndex (thisArg: JsHeap.Value) (callback: JsHeap.Value) (callbackThis: JsHeap.Value) =
            let len = lengthOf thisArg
            let mutable result = -1L
            let mutable found = false
            let mutable i = 0L
            while i < len && not found do
                if truthy (callback3 callback callbackThis (itemAt thisArg i) i thisArg) then
                    result <- i
                    found <- true
                i <- i + 1L
            JsHeap.int result

        and arrayFindLast (thisArg: JsHeap.Value) (callback: JsHeap.Value) (callbackThis: JsHeap.Value) =
            let mutable i = lengthOf thisArg - 1L
            let mutable foundIndex = -1L
            while i >= 0L && foundIndex < 0L do
                let value = itemAt thisArg i
                if truthy (callback3 callback callbackThis value i thisArg) then
                    foundIndex <- i
                i <- i - 1L
            if foundIndex >= 0L then itemAt thisArg foundIndex else JsHeap.undefined()

        and arrayFindLastIndex (thisArg: JsHeap.Value) (callback: JsHeap.Value) (callbackThis: JsHeap.Value) =
            let mutable i = lengthOf thisArg - 1L
            let mutable result = -1L
            let mutable found = false
            while i >= 0L && not found do
                if truthy (callback3 callback callbackThis (itemAt thisArg i) i thisArg) then
                    result <- i
                    found <- true
                i <- i - 1L
            JsHeap.int result

        and arrayEvery (thisArg: JsHeap.Value) (callback: JsHeap.Value) (callbackThis: JsHeap.Value) =
            let len = lengthOf thisArg
            let mutable result = true
            let mutable i = 0L
            while i < len && result do
                if hasItem thisArg i && not (truthy (callback3 callback callbackThis (itemAt thisArg i) i thisArg)) then
                    result <- false
                i <- i + 1L
            JsHeap.bool result

        and arraySome (thisArg: JsHeap.Value) (callback: JsHeap.Value) (callbackThis: JsHeap.Value) =
            let len = lengthOf thisArg
            let mutable result = false
            let mutable i = 0L
            while i < len && not result do
                if hasItem thisArg i && truthy (callback3 callback callbackThis (itemAt thisArg i) i thisArg) then
                    result <- true
                i <- i + 1L
            JsHeap.bool result

        and compareResult (value: JsHeap.Value) =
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
            let values = JsHeap.newArray 0L
            let mutable undefinedCount = 0L
            let mutable scan = 0L
            while scan < len do
                if hasItem thisArg scan then
                    let value = itemAt thisArg scan
                    if JsHeap.kind value = JsHeap.ValueKind.undefined then
                        undefinedCount <- undefinedCount + 1L
                    else
                        JsHeap.arrayPush values value |> ignore
                scan <- scan + 1L

            let sortLen = JsHeap.arrayLength values
            if sortLen > 1L then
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
                            if sortCompare compareFn leftValue rightValue <= 0L then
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

                let mutable write = 0L
                while write < sortLen do
                    setItem thisArg write (JsHeap.arrayGetIndex source write)
                    write <- write + 1L
                while write < sortLen + undefinedCount do
                    setItem thisArg write (JsHeap.undefined())
                    write <- write + 1L
                while write < len do
                    if isArray thisArg then
                        JsHeap.arraySetHole thisArg write |> ignore
                    else
                        setItem thisArg write (JsHeap.undefined())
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
                    if isArray thisArg then
                        JsHeap.arraySetHole thisArg write |> ignore
                    else
                        setItem thisArg write (JsHeap.undefined())
                    write <- write + 1L
            thisArg

        let globalObj = JsHeap.globalThis()
        let arrayCtor = JsHeap.functionValue arrayConstructor (JsHeap.nameLiteral "Array")
        let arrayProtoValue = JsHeap.intrinsicArrayPrototype()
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

            let arrayIteratorFn = JsHeap.functionValue arrayValueIterator (JsHeap.nameLiteral "Array.prototype.@@iterator")
            JsHeap.runtimeContextSet JsHeap.RuntimeContextSlot.arrayIteratorFunction arrayIteratorFn |> ignore

            let arrayIteratorProto = JsHeap.newObject()
            let arrayIteratorNextFn = JsHeap.functionValue arrayIteratorNext (JsHeap.nameLiteral "next")
            JsHeap.set arrayIteratorProto (JsHeap.nameLiteral "next") arrayIteratorNextFn |> ignore
            JsHeap.defineOwnData arrayIteratorProto (JsHeap.nameLiteral "next") arrayIteratorNextFn |> ignore
            // A method: writable and configurable, not enumerable.
            JsHeap.setOwnPropertyFlagsByValue arrayIteratorProto (JsHeap.stringLiteral "next") 5L |> ignore
            let arrayIteratorSelfFn = JsHeap.functionValue iteratorIdentity (JsHeap.nameLiteral "[Symbol.iterator]")
            JsHeap.set arrayIteratorProto (JsHeap.nameLiteral "@@1") arrayIteratorSelfFn |> ignore
            JsHeap.defineOwnData arrayIteratorProto (JsHeap.nameLiteral "@@1") arrayIteratorSelfFn |> ignore
            JsHeap.defineOwnData arrayIteratorProto (JsHeap.nameLiteral "@@3") (JsHeap.stringLiteral "Array Iterator") |> ignore
            JsHeap.runtimeContextSet JsHeap.RuntimeContextSlot.arrayIteratorPrototype arrayIteratorProto |> ignore
            JsHeap.runtimeContextSet JsHeap.RuntimeContextSlot.arrayIteratorNext arrayIteratorNextFn |> ignore

            JsObjectDef.ofValue<ArrayPrototypeBrand> arrayProtoValue
                |> JsObjectDef.defineProperty
                    (JsHeap.nameLiteral "constructor")
                    arrayCtor
                    true
                    false
                    true
                |> JsObjectDef.defineNamedMethod
                    (JsHeap.nameLiteral "keys")
                    (JsHeap.nameLiteral "Array.prototype.keys")
                    arrayKeys
                |> JsObjectDef.defineNamedMethod
                    (JsHeap.nameLiteral "values")
                    (JsHeap.nameLiteral "Array.prototype.values")
                    arrayValues
                |> JsObjectDef.defineNamedMethod
                    (JsHeap.nameLiteral "entries")
                    (JsHeap.nameLiteral "Array.prototype.entries")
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
                |> ignore
            publishValue globalObj (JsHeap.nameLiteral "Array") arrayCtor |> ignore
            arrayProtoValue
        else
            JsHeap.undefined()
    @>
