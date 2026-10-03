/// The iteration protocol (docs/SUSPENSION-DESIGN.md, stage S3).
///
/// Baseline `for...of`, spread, array destructuring and `Array.from` all consume
/// iterables through the functions in this module. They are stored in
/// runtime-context slots (CoroutineLayout.ContextSlot) and reached by slot, never
/// through a page-visible binding:
///
///   forofOpen / forofNext / forofClose   lazy `for...of` with iterator closing
///   spreadAppend                         `[...x]`, `f(...x)`
///   iterTake                             array destructuring patterns
///   arrayFrom                            `Array.from`
///
/// Whether an array may be indexed directly instead of going through its iterator
/// is decided here, at run time: only while `Array.prototype[Symbol.iterator]` and
/// `%ArrayIteratorPrototype%.next` are both the functions the engine installed.
///
/// `forOfIter` (eager, published on the global object) is what the HL/CPS tier's
/// `for...of` lowering still calls; the baseline tier no longer uses it.
module Js.QuoteLang.ForOfRuntime

open Microsoft.FSharp.Quotations
module JsHeap = Js.QuoteLang.JsHeap
module Layout = Js.QuoteLang.CoroutineLayout

let forOfGlobalsQuotation : Expr<JsHeap.Value> =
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
                JsHeap.intValue value
            else
                0L

        and lengthOf (value: JsHeap.Value) =
            let lengthValue = JsHeap.get value (JsHeap.nameLiteral "length")
            let length = intOrZero lengthValue
            if length > 0L then length else 0L

        and itemAt (arrayLike: JsHeap.Value) (index: int64) =
            JsHeap.getByValue arrayLike (JsHeap.int index)

        and stringToArray (value: JsHeap.Value) =
            let result = JsHeap.newArray 0L
            let len = JsHeap.stringLength value
            let mutable i = 0L
            while i < len do
                JsHeap.arrayPush result (JsHeap.stringSlice value i 1L) |> ignore
                i <- i + 1L
            result

        and arrayLikeToArray (value: JsHeap.Value) =
            let result = JsHeap.newArray 0L
            let len = lengthOf value
            let mutable i = 0L
            while i < len do
                JsHeap.arrayPush result (itemAt value i) |> ignore
                i <- i + 1L
            result

        and iteratorToArray (iterable: JsHeap.Value) (iteratorFn: JsHeap.Value) =
            let iterator = JsHeap.call0 iteratorFn iterable
            let nextFn = JsHeap.get iterator (JsHeap.nameLiteral "next")
            let result = JsHeap.newArray 0L
            if isFunction nextFn then
                let mutable doneIter = false
                while not doneIter do
                    let step = JsHeap.call0 nextFn iterator
                    let doneValue = JsHeap.get step (JsHeap.nameLiteral "done")
                    if truthy doneValue then
                        doneIter <- true
                    else
                        JsHeap.arrayPush result (JsHeap.get step (JsHeap.nameLiteral "value")) |> ignore
            result

        and forOfIter (_thisArg: JsHeap.Value) (iterable: JsHeap.Value) =
            if isUndefinedOrNull iterable then
                JsHeap.newArray 0L
            elif isArray iterable then
                iterable
            elif isString iterable then
                stringToArray iterable
            else
                let iteratorFn = JsHeap.get iterable (JsHeap.nameLiteral "@@1")
                if isFunction iteratorFn then
                    iteratorToArray iterable iteratorFn
                else
                    arrayLikeToArray iterable

        and isObjectLike (value: JsHeap.Value) =
            let kind = JsHeap.kind value
            kind = JsHeap.ValueKind.object || kind = JsHeap.ValueKind.function_ || kind = JsHeap.ValueKind.array

        and typeError (message: JsHeap.Value) =
            let error =
                JsHeap.newObjectWithPrototype
                    (JsHeap.runtimeContextGet Layout.ContextSlot.typeErrorPrototype)
            JsHeap.defineOwnData error (JsHeap.nameLiteral "message") message |> ignore
            error

        and throwNotIterable () =
            JsHeap.throwValue (typeError (JsHeap.stringLiteral "object is not iterable"))

        and throwResultNotObject () =
            JsHeap.throwValue (typeError (JsHeap.stringLiteral "Iterator result is not an object"))

        /// GetMethod(value, @@iterator): the method, undefined when there is none,
        /// TypeError when the property holds something that cannot be called.
        and iteratorMethodOf (value: JsHeap.Value) =
            let iteratorFn = JsHeap.getByValue value (JsHeap.wellKnownSymbol 1L)
            if isFunction iteratorFn || isUndefinedOrNull iteratorFn then iteratorFn
            else throwNotIterable ()

        /// The done sentinel. Always read from its context slot at the point of
        /// comparison: a copy held in a local across a call that collects was
        /// observed to go stale (the comparison is by identity).
        and doneSentinel () =
            JsHeap.runtimeContextGet Layout.ContextSlot.forofDone

        /// True while iterating an array through its iterator cannot be told from
        /// indexing it: `value[Symbol.iterator]` is the engine's array iterator
        /// function and `%ArrayIteratorPrototype%.next` is the engine's `next`.
        and arrayIterationIsPristine (value: JsHeap.Value) =
            JsHeap.get value (JsHeap.nameLiteral "@@1")
                = JsHeap.runtimeContextGet JsHeap.RuntimeContextSlot.arrayIteratorFunction
            && JsHeap.get
                (JsHeap.runtimeContextGet JsHeap.RuntimeContextSlot.arrayIteratorPrototype)
                (JsHeap.nameLiteral "next")
                = JsHeap.runtimeContextGet JsHeap.RuntimeContextSlot.arrayIteratorNext

        /// An array element by index, holes read as undefined (what the array
        /// iterator produces for them when nothing on the prototype chain supplies
        /// the index).
        and arrayElement (array: JsHeap.Value) (index: int64) =
            if JsHeap.arrayHasIndex array index then JsHeap.arrayGetIndex array index
            else itemAt array index

        /// GetIterator: the record of an iterable's iterator. `iteratorFn` is the
        /// iterable's @@iterator method, already looked up.
        and openRecord (iterable: JsHeap.Value) (iteratorFn: JsHeap.Value) =
            let iterator = JsHeap.call0 iteratorFn iterable
            if not (isObjectLike iterator) then
                JsHeap.throwValue (typeError (JsHeap.stringLiteral "Result of the Symbol.iterator method is not an object"))
            else
                let record = JsHeap.newObject()
                JsHeap.hiddenSet record Layout.hiddenIterIterator iterator |> ignore
                JsHeap.hiddenSet record Layout.hiddenIterNext (JsHeap.getInvokingAccessors iterator (JsHeap.nameLiteral "next")) |> ignore
                JsHeap.hiddenSet record Layout.hiddenIterDone (JsHeap.bool false) |> ignore
                record

        /// IteratorStep + IteratorValue on a record: the next value, or the done
        /// sentinel. The record counts as done while `next()` runs and until a value
        /// has been read, so an exception from `next`, `done` or `value` leaves a
        /// record that `closeRecord` does not touch (the spec does not close then).
        and stepRecord (record: JsHeap.Value) =
            JsHeap.hiddenSet record Layout.hiddenIterDone (JsHeap.bool true) |> ignore
            let step =
                JsHeap.call0
                    (JsHeap.hiddenGet record Layout.hiddenIterNext)
                    (JsHeap.hiddenGet record Layout.hiddenIterIterator)
            if not (isObjectLike step) then
                throwResultNotObject ()
            elif truthy (JsHeap.getInvokingAccessors step (JsHeap.nameLiteral "done")) then
                doneSentinel ()
            else
                let value = JsHeap.getInvokingAccessors step (JsHeap.nameLiteral "value")
                JsHeap.hiddenSet record Layout.hiddenIterDone (JsHeap.bool false) |> ignore
                value

        /// IteratorClose for a record that is not done. `checkResult` is false for a
        /// throw completion (the caller discards whatever `return` does or throws).
        and closeRecord (record: JsHeap.Value) (checkResult: bool) =
            if JsHeap.hiddenGet record Layout.hiddenIterDone = JsHeap.bool false then
                JsHeap.hiddenSet record Layout.hiddenIterDone (JsHeap.bool true) |> ignore
                let iterator = JsHeap.hiddenGet record Layout.hiddenIterIterator
                let returnFn = JsHeap.getInvokingAccessors iterator (JsHeap.nameLiteral "return")
                if usable returnFn then
                    let result = JsHeap.call0 returnFn iterator
                    if checkResult && not (isObjectLike result) then
                        throwResultNotObject ()
                    else
                        JsHeap.undefined()
                else
                    JsHeap.undefined()
            else
                JsHeap.undefined()

        /// forof_open. Returns either an array for emitted code to index (the
        /// iterable itself when its iteration is unobservable, or a fresh array for
        /// the cases that have no iterator object at all) or an iterator record.
        ///
        /// Kept from the eager helper, and not what the spec says: null/undefined
        /// iterate as empty, and an object with no @@iterator property at all is
        /// iterated as an array-like snapshot (host collections rely on it). Strings
        /// have no String.prototype[@@iterator] in this engine and are snapshotted
        /// per code unit.
        and forofOpen (_thisArg: JsHeap.Value) (iterable: JsHeap.Value) =
            if isArray iterable && arrayIterationIsPristine iterable then
                iterable
            elif isUndefinedOrNull iterable then
                JsHeap.newArray 0L
            elif isString iterable then
                stringToArray iterable
            else
                let iteratorFn = iteratorMethodOf iterable
                if isFunction iteratorFn then
                    openRecord iterable iteratorFn
                elif isObjectLike iterable then
                    arrayLikeToArray iterable
                else
                    throwNotIterable ()

        /// forof_next. Emitted code indexes plain arrays itself and only comes here
        /// for an iterator record, or for an array it could not index inline (one
        /// that was relocated by growing during the loop, or a hole).
        and forofNext (_thisArg: JsHeap.Value) (record: JsHeap.Value) (index: JsHeap.Value) =
            if isArray record then
                let i = JsHeap.intValue index
                if i < JsHeap.arrayLength record then arrayElement record i
                else doneSentinel ()
            else
                stepRecord record

        /// forof_close: the loop is left before the iterator finished.
        and forofClose (_thisArg: JsHeap.Value) (record: JsHeap.Value) (isThrow: JsHeap.Value) =
            if isArray record then JsHeap.undefined()
            else closeRecord record (isThrow <> JsHeap.bool true)

        /// Spread: append every value of `source` to the array `target`.
        and spreadAppend (_thisArg: JsHeap.Value) (target: JsHeap.Value) (source: JsHeap.Value) =
            if isArray source && arrayIterationIsPristine source then
                let len = JsHeap.arrayLength source
                let mutable i = 0L
                while i < len do
                    JsHeap.arrayPush target (arrayElement source i) |> ignore
                    i <- i + 1L
            elif isUndefinedOrNull source then
                ()
            elif isString source then
                let len = JsHeap.stringLength source
                let mutable i = 0L
                while i < len do
                    JsHeap.arrayPush target (JsHeap.stringSlice source i 1L) |> ignore
                    i <- i + 1L
            else
                let iteratorFn = iteratorMethodOf source
                if isFunction iteratorFn then
                    let record = openRecord source iteratorFn
                    let mutable running = true
                    while running do
                        let value = stepRecord record
                        if value = doneSentinel () then running <- false
                        else JsHeap.arrayPush target value |> ignore
                else
                    let len = lengthOf source
                    let mutable i = 0L
                    while i < len do
                        JsHeap.arrayPush target (itemAt source i) |> ignore
                        i <- i + 1L
            target

        /// Array destructuring: something the pattern can index. `count` is the
        /// number of element positions of the pattern, negative when it ends in a
        /// rest element. An array whose iteration is unobservable is returned as it
        /// is. Any other iterable is stepped `count` times (to exhaustion for a rest
        /// element) into a fresh array, and closed when the pattern is exhausted
        /// before the iterator is. Values without an @@iterator method are returned
        /// unchanged, so indexing them behaves as it did before.
        and iterTake (_thisArg: JsHeap.Value) (source: JsHeap.Value) (count: JsHeap.Value) =
            if isArray source && arrayIterationIsPristine source then
                source
            elif isUndefinedOrNull source || isString source then
                source
            else
                let iteratorFn = iteratorMethodOf source
                if isFunction iteratorFn then
                    let limit = JsHeap.intValue count
                    let record = openRecord source iteratorFn
                    let result = JsHeap.newArray 0L
                    let mutable taken = 0L
                    let mutable exhausted = false
                    while not exhausted && (limit < 0L || taken < limit) do
                        let value = stepRecord record
                        if value = doneSentinel () then exhausted <- true
                        else
                            JsHeap.arrayPush result value |> ignore
                            taken <- taken + 1L
                    if not exhausted then closeRecord record true |> ignore
                    result
                else
                    source

        /// Array.from: an iterable is iterated through its iterator; anything
        /// without an @@iterator method is read as an array-like (a string per code
        /// unit). The mapper, when it is a function, sees (value, index).
        and arrayFrom (_thisArg: JsHeap.Value) (source: JsHeap.Value) (mapper: JsHeap.Value) (mapThisArg: JsHeap.Value) =
            let iteratorFn =
                if isUndefinedOrNull source || isString source then JsHeap.undefined()
                else iteratorMethodOf source
            let result = JsHeap.newArray 0L
            let mutable index = 0L
            if isFunction iteratorFn then
                let record = openRecord source iteratorFn
                let mutable running = true
                while running do
                    let value = stepRecord record
                    if value = doneSentinel () then running <- false
                    else
                        let mapped =
                            if isFunction mapper then JsHeap.call2 mapper mapThisArg value (JsHeap.int index)
                            else value
                        JsHeap.arrayPush result mapped |> ignore
                        index <- index + 1L
            elif isString source then
                let len = JsHeap.stringLength source
                while index < len do
                    let value = JsHeap.stringSlice source index 1L
                    let mapped =
                        if isFunction mapper then JsHeap.call2 mapper mapThisArg value (JsHeap.int index)
                        else value
                    JsHeap.arrayPush result mapped |> ignore
                    index <- index + 1L
            elif not (isUndefinedOrNull source) then
                let len = lengthOf source
                while index < len do
                    let value = itemAt source index
                    let mapped =
                        if isFunction mapper then JsHeap.call2 mapper mapThisArg value (JsHeap.int index)
                        else value
                    JsHeap.arrayPush result mapped |> ignore
                    index <- index + 1L
            result

        and define (obj: JsHeap.Value) (name: JsHeap.Name) (value: JsHeap.Value) =
            JsHeap.set obj name value |> ignore
            JsHeap.defineOwnData obj name value |> ignore
            value

        and publish (name: JsHeap.Name) (value: JsHeap.Value) =
            let globalObj = JsHeap.globalThis()
            JsHeap.setGlobal name value |> ignore
            define globalObj name value |> ignore
            value

        JsHeap.runtimeContextSet Layout.ContextSlot.forofDone (JsHeap.newObject()) |> ignore
        JsHeap.runtimeContextSet
            Layout.ContextSlot.forofOpen
            (JsHeap.functionValue forofOpen (JsHeap.nameLiteral "forofOpen")) |> ignore
        JsHeap.runtimeContextSet
            Layout.ContextSlot.forofNext
            (JsHeap.functionValue forofNext (JsHeap.nameLiteral "forofNext")) |> ignore
        JsHeap.runtimeContextSet
            Layout.ContextSlot.forofClose
            (JsHeap.functionValue forofClose (JsHeap.nameLiteral "forofClose")) |> ignore
        JsHeap.runtimeContextSet
            Layout.ContextSlot.spreadAppend
            (JsHeap.functionValue spreadAppend (JsHeap.nameLiteral "spreadAppend")) |> ignore
        JsHeap.runtimeContextSet
            Layout.ContextSlot.iterTake
            (JsHeap.functionValue iterTake (JsHeap.nameLiteral "iterTake")) |> ignore
        JsHeap.runtimeContextSet
            Layout.ContextSlot.arrayFrom
            (JsHeap.functionValue arrayFrom (JsHeap.nameLiteral "arrayFrom")) |> ignore

        publish
            (JsHeap.nameLiteral "forOfIter")
            (JsHeap.functionValue forOfIter (JsHeap.nameLiteral "forOfIter"))
    @>
