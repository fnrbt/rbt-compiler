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

        and setItem (arrayLike: JsHeap.Value) (index: int64) (value: JsHeap.Value) =
            JsHeap.setByValue arrayLike (JsHeap.int index) value |> ignore

        and setLength (arrayLike: JsHeap.Value) (length: int64) =
            JsHeap.set arrayLike (JsHeap.nameLiteral "length") (JsHeap.int length) |> ignore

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

        and appendArrayOrValue (result: JsHeap.Value) (value: JsHeap.Value) =
            if isArray value then
                let len = lengthOf value
                let mutable i = 0L
                while i < len do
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

        and arrayFromStatic
            (_thisArg: JsHeap.Value)
            (source: JsHeap.Value)
            (mapper: JsHeap.Value)
            (mapThisArg: JsHeap.Value)
            =
            let len = lengthOf source
            let result = JsHeap.newArray 0L
            let mutable i = 0L
            while i < len do
                let value = itemAt source i
                let mapped =
                    if isFunction mapper then
                        JsHeap.call2 mapper mapThisArg value (JsHeap.int i)
                    else
                        value
                JsHeap.arrayPush result mapped |> ignore
                i <- i + 1L
            result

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
                callback3 callback callbackThis (itemAt thisArg i) i thisArg |> ignore
                i <- i + 1L
            JsHeap.undefined()

        and arrayMap (thisArg: JsHeap.Value) (callback: JsHeap.Value) (callbackThis: JsHeap.Value) =
            let len = lengthOf thisArg
            let result = JsHeap.newArray len
            let mutable i = 0L
            while i < len do
                setItem result i (callback3 callback callbackThis (itemAt thisArg i) i thisArg)
                i <- i + 1L
            result

        and arrayFilter (thisArg: JsHeap.Value) (callback: JsHeap.Value) (callbackThis: JsHeap.Value) =
            let len = lengthOf thisArg
            let result = JsHeap.newArray 0L
            let mutable i = 0L
            while i < len do
                let value = itemAt thisArg i
                if truthy (callback3 callback callbackThis value i thisArg) then
                    JsHeap.arrayPush result (itemAt thisArg i) |> ignore
                i <- i + 1L
            result

        and arrayFlatMap (thisArg: JsHeap.Value) (callback: JsHeap.Value) (callbackThis: JsHeap.Value) =
            let len = lengthOf thisArg
            let result = JsHeap.newArray 0L
            let mutable i = 0L
            while i < len do
                let mapped = callback3 callback callbackThis (itemAt thisArg i) i thisArg
                appendArrayOrValue result mapped |> ignore
                i <- i + 1L
            result

        and appendFlat (result: JsHeap.Value) (value: JsHeap.Value) (depth: int64) =
            if depth > 0L && isArray value then
                let len = lengthOf value
                let mutable i = 0L
                while i < len do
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
            let indexValue = JsHeap.get iterator (JsHeap.nameLiteral "__qlIteratorIndex")
            if JsHeap.kind indexValue = JsHeap.ValueKind.number then JsHeap.intValue indexValue else 0L

        and setIteratorIndex (iterator: JsHeap.Value) (index: int64) =
            JsHeap.set iterator (JsHeap.nameLiteral "__qlIteratorIndex") (JsHeap.int index) |> ignore

        and arrayIteratorNext (thisArg: JsHeap.Value) =
            let source = JsHeap.get thisArg (JsHeap.nameLiteral "__qlArrayIteratorSource")
            let index = iteratorIndexOf thisArg
            let len = lengthOf source
            if index < len then
                let value = itemAt source index
                setIteratorIndex thisArg (index + 1L)
                iteratorResult value false
            else
                iteratorResult (JsHeap.undefined()) true

        and arrayValueIterator (thisArg: JsHeap.Value) =
            let iterator = JsHeap.newObject()
            JsHeap.defineOwnData iterator (JsHeap.nameLiteral "__qlArrayIteratorSource") thisArg |> ignore
            JsHeap.defineOwnData iterator (JsHeap.nameLiteral "__qlIteratorIndex") (JsHeap.int 0L) |> ignore
            JsHeap.defineOwnData
                iterator
                (JsHeap.nameLiteral "next")
                (JsHeap.functionValue arrayIteratorNext (JsHeap.nameLiteral "Array.iterator.next"))
            |> ignore
            JsHeap.defineOwnData
                iterator
                (JsHeap.nameLiteral "@@1")
                (JsHeap.functionValue iteratorIdentity (JsHeap.nameLiteral "iterator.@@1"))
            |> ignore
            iterator

        and arrayIndexOf (thisArg: JsHeap.Value) (search: JsHeap.Value) (fromIndex: JsHeap.Value) =
            let len = lengthOf thisArg
            let mutable i = clampIndex len 0L fromIndex
            let mutable result = -1L
            while i < len && result < 0L do
                if strictEqual (itemAt thisArg i) search then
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

        and arrayJoin (thisArg: JsHeap.Value) (separator: JsHeap.Value) =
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
                JsHeap.arrayPush result (itemAt thisArg i) |> ignore
                i <- i + 1L
            result

        and arrayReverse (thisArg: JsHeap.Value) =
            let len = lengthOf thisArg
            let mutable leftIndex = 0L
            let mutable rightIndex = len - 1L
            while leftIndex < rightIndex do
                let left = itemAt thisArg leftIndex
                let right = itemAt thisArg rightIndex
                setItem thisArg leftIndex right
                setItem thisArg rightIndex left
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
                    setItem thisArg (i + count) (itemAt thisArg i)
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
                JsHeap.arrayPush removed (itemAt thisArg (start + ri)) |> ignore
                ri <- ri + 1L
            if insertCount < deleteCount then
                let mutable i = start + deleteCount
                while i < len do
                    setItem thisArg (i - deleteCount + insertCount) (itemAt thisArg i)
                    i <- i + 1L
                let mutable clearIndex = len - deleteCount + insertCount
                while clearIndex < len do
                    setItem thisArg clearIndex (JsHeap.undefined())
                    clearIndex <- clearIndex + 1L
            elif insertCount > deleteCount then
                let mutable i = len - 1L
                while i >= start + deleteCount do
                    setItem thisArg (i + insertCount - deleteCount) (itemAt thisArg i)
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
            appendArrayOrValue result thisArg |> ignore
            let mutable i = 0L
            while i < argc do
                appendArrayOrValue result (JsArgs.at args i) |> ignore
                i <- i + 1L
            result

        and arrayReduce (thisArg: JsHeap.Value) (callback: JsHeap.Value) (initialValue: JsHeap.Value) =
            let len = lengthOf thisArg
            let mutable i = 0L
            let mutable accumulator = initialValue
            if accumulator = JsHeap.undefined() then
                if len > 0L then
                    accumulator <- itemAt thisArg 0L
                    i <- 1L
            while i < len do
                accumulator <- callback4 callback (JsHeap.undefined()) accumulator (itemAt thisArg i) i thisArg
                i <- i + 1L
            accumulator

        and arrayReduceRight (thisArg: JsHeap.Value) (callback: JsHeap.Value) (initialValue: JsHeap.Value) =
            let len = lengthOf thisArg
            let mutable i = len - 1L
            let mutable accumulator = initialValue
            if accumulator = JsHeap.undefined() then
                if len > 0L then
                    accumulator <- itemAt thisArg i
                    i <- i - 1L
                else
                    i <- -1L
            while i >= 0L do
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
                if not (truthy (callback3 callback callbackThis (itemAt thisArg i) i thisArg)) then
                    result <- false
                i <- i + 1L
            JsHeap.bool result

        and arraySome (thisArg: JsHeap.Value) (callback: JsHeap.Value) (callbackThis: JsHeap.Value) =
            let len = lengthOf thisArg
            let mutable result = false
            let mutable i = 0L
            while i < len && not result do
                if truthy (callback3 callback callbackThis (itemAt thisArg i) i thisArg) then
                    result <- true
                i <- i + 1L
            JsHeap.bool result

        and compareResult (value: JsHeap.Value) =
            if JsHeap.kind value = JsHeap.ValueKind.number then
                Float.cmp (JsHeap.float64Bits value) (Float.fromInt 0L)
            else
                0L

        and arraySort (thisArg: JsHeap.Value) (compareFn: JsHeap.Value) =
            if isFunction compareFn then
                let len = lengthOf thisArg
                let mutable i = 0L
                while i < len do
                    let mutable j = 0L
                    while j + 1L < len - i do
                        let left = itemAt thisArg j
                        let right = itemAt thisArg (j + 1L)
                        if compareResult (JsHeap.call2 compareFn (JsHeap.undefined()) left right) > 0L then
                            let leftNow = itemAt thisArg j
                            let rightNow = itemAt thisArg (j + 1L)
                            setItem thisArg j rightNow
                            setItem thisArg (j + 1L) leftNow
                        j <- j + 1L
                    i <- i + 1L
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
                |> JsObjectDef.defineNamedMethod
                    (JsHeap.nameLiteral "@@1")
                    (JsHeap.nameLiteral "Array.prototype.@@iterator")
                    arrayValueIterator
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
