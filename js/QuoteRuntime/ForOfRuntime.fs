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
/// `%ArrayIteratorPrototype%.next` are both the functions the engine installed
/// (`JsHeap.arrayIterationPristineFast` answers the common case in a few loads; the
/// generic property reads remain as the slow path). Strings are treated the same way
/// against `String.prototype[Symbol.iterator]` and `%StringIteratorPrototype%.next`,
/// and are iterated by code point either way.
///
/// The Map / Set / WeakMap / WeakSet constructors and `Object.fromEntries` consume
/// their argument through `forofOpen` / `forofNext` / `forofClose`.
module Js.QuoteLang.ForOfRuntime

open Microsoft.FSharp.Quotations
module Float = Js.QuoteLang.Float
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

        and lengthOf (value: JsHeap.Value) =
            let lengthValue = JsHeap.getInvokingAccessors value (JsHeap.nameLiteral "length")
            if JsHeap.kind lengthValue <> JsHeap.ValueKind.number then 0L
            else
                let bits = JsHeap.float64Bits lengthValue
                let exponent = (bits &&& 9218868437227405312L) >>> 52
                if bits < 0L then 0L
                elif exponent = 2047L && (bits &&& 4503599627370495L) <> 0L then 0L
                elif exponent >= 1076L then 9007199254740991L
                else Float.toInt bits

        and itemAt (arrayLike: JsHeap.Value) (index: int64) =
            JsHeap.getByValue arrayLike (JsHeap.int index)

        /// Number of UTF-16 units of the code point that starts at `index`: 2 for a
        /// surrogate pair, 1 otherwise (a lone surrogate is its own element).
        and codePointUnits (value: JsHeap.Value) (index: int64) (len: int64) =
            let first = JsHeap.stringCharCodeAt value index
            if first >= 55296L && first <= 56319L && index + 1L < len then
                let second = JsHeap.stringCharCodeAt value (index + 1L)
                if second >= 56320L && second <= 57343L then 2L else 1L
            else
                1L

        /// Append the code points of a string to `target`, at most `limit` of them
        /// (all when `limit` is negative).
        and appendCodePoints (target: JsHeap.Value) (value: JsHeap.Value) (limit: int64) =
            let len = JsHeap.stringLength value
            let mutable i = 0L
            let mutable taken = 0L
            while i < len && (limit < 0L || taken < limit) do
                let units = codePointUnits value i len
                JsHeap.arrayPush target (JsHeap.stringSlice value i units) |> ignore
                i <- i + units
                taken <- taken + 1L
            target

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

        and throwNullishNotIterable (value: JsHeap.Value) =
            if JsHeap.kind value = JsHeap.ValueKind.null_ then
                JsHeap.throwValue (typeError (JsHeap.stringLiteral "null is not iterable"))
            else
                JsHeap.throwValue (typeError (JsHeap.stringLiteral "undefined is not iterable"))

        and throwResultNotObject () =
            JsHeap.throwValue (typeError (JsHeap.stringLiteral "Iterator result is not an object"))

        /// GetMethod(value, @@iterator): the method, undefined when there is none,
        /// TypeError when the property holds something that cannot be called.
        and iteratorMethodOf (value: JsHeap.Value) =
            let iteratorFn = JsHeap.getInvokingAccessors value (JsHeap.nameLiteral "@@1")
            if isFunction iteratorFn || isUndefinedOrNull iteratorFn then iteratorFn
            else throwNotIterable ()

        /// The done sentinel: an object compared by identity, never dereferenced.
        and doneSentinel () =
            JsHeap.runtimeContextGet Layout.ContextSlot.forofDone

        /// True while iterating an array through its iterator cannot be told from
        /// indexing it: `value[Symbol.iterator]` is the engine's array iterator
        /// function and `%ArrayIteratorPrototype%.next` is the engine's `next`.
        /// The fast marker answers the plain-array case without a property lookup;
        /// when it says "do not know" (an array with expandos, a subclass instance, a
        /// property that left the shape, ...) the two generic reads decide. `get`
        /// answers an accessor property with the accessor marker, so a getter is
        /// never run here and never compares equal.
        and arrayIterationIsPristine (value: JsHeap.Value) =
            if JsHeap.arrayIterationPristineFast value then
                true
            else
                isArray value
                && JsHeap.get value (JsHeap.nameLiteral "@@1")
                    = JsHeap.runtimeContextGet JsHeap.RuntimeContextSlot.arrayIteratorFunction
                && JsHeap.get
                    (JsHeap.runtimeContextGet JsHeap.RuntimeContextSlot.arrayIteratorPrototype)
                    (JsHeap.nameLiteral "next")
                    = JsHeap.runtimeContextGet JsHeap.RuntimeContextSlot.arrayIteratorNext

        /// True while iterating a string primitive through its iterator cannot be
        /// told from walking its code points: `String.prototype[Symbol.iterator]` and
        /// `%StringIteratorPrototype%.next` are the functions the engine installed.
        and stringIterationIsPristine () =
            let intrinsics = JsHeap.runtimeContextGet JsHeap.RuntimeContextSlot.iteratorIntrinsics
            JsHeap.get (JsHeap.intrinsicStringPrototype()) (JsHeap.nameLiteral "@@1")
                = JsHeap.arrayGetIndex intrinsics JsHeap.IteratorIntrinsic.stringIteratorFunction
            && JsHeap.get
                (JsHeap.arrayGetIndex intrinsics JsHeap.IteratorIntrinsic.stringIteratorPrototype)
                (JsHeap.nameLiteral "next")
                = JsHeap.arrayGetIndex intrinsics JsHeap.IteratorIntrinsic.stringIteratorNext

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
                let nextFn = JsHeap.getInvokingAccessors iterator (JsHeap.nameLiteral "next")
                let direct = directStepKind iterator nextFn
                JsHeap.hiddenSet record Layout.hiddenIterIterator iterator |> ignore
                JsHeap.hiddenSet
                    record
                    Layout.hiddenIterNext
                    (if direct = 0L then nextFn else directStepFunction iterator)
                |> ignore
                JsHeap.hiddenSet record Layout.hiddenIterDone (JsHeap.bool false) |> ignore
                JsHeap.hiddenSet record JsHeap.HiddenSlot.iteratorRecordDirect (JsHeap.int direct) |> ignore
                record

        /// The kind tag of a built-in iterator object (JsHeap.HiddenSlot.iteratorKind),
        /// 0 for anything else.
        and builtinIteratorKind (iterator: JsHeap.Value) =
            if JsHeap.kind iterator = JsHeap.ValueKind.object then
                let kindValue = JsHeap.hiddenGet iterator JsHeap.HiddenSlot.iteratorKind
                if JsHeap.kind kindValue = JsHeap.ValueKind.number then JsHeap.intValue kindValue else 0L
            else
                0L

        /// Whether stepping `iterator` may bypass its `next` method: it is one of the
        /// engine's Map / Set / Array iterators and the `next` just read from it is the
        /// function the engine installed, so calling it is unobservable apart from the
        /// result object. 0 no; 1 yes and the step runs no page code; 2 yes but the
        /// step may run page code (an array iterator reads elements).
        and directStepKind (iterator: JsHeap.Value) (nextFn: JsHeap.Value) =
            let iterationKind = builtinIteratorKind iterator
            if iterationKind = 0L then
                0L
            else
                let intrinsics = JsHeap.runtimeContextGet JsHeap.RuntimeContextSlot.iteratorIntrinsics
                if iterationKind >= 11L && iterationKind <= 13L then
                    if nextFn = JsHeap.arrayGetIndex intrinsics JsHeap.IteratorIntrinsic.mapIteratorNext then 1L else 0L
                elif iterationKind >= 22L && iterationKind <= 23L then
                    if nextFn = JsHeap.arrayGetIndex intrinsics JsHeap.IteratorIntrinsic.setIteratorNext then 1L else 0L
                elif iterationKind >= 1L && iterationKind <= 3L then
                    if nextFn = JsHeap.runtimeContextGet JsHeap.RuntimeContextSlot.arrayIteratorNext then 2L else 0L
                else
                    0L

        and directStepFunction (iterator: JsHeap.Value) =
            let iterationKind = builtinIteratorKind iterator
            let intrinsics = JsHeap.runtimeContextGet JsHeap.RuntimeContextSlot.iteratorIntrinsics
            if iterationKind >= 11L && iterationKind <= 13L then
                JsHeap.arrayGetIndex intrinsics JsHeap.IteratorIntrinsic.mapIteratorStep
            elif iterationKind >= 22L && iterationKind <= 23L then
                JsHeap.arrayGetIndex intrinsics JsHeap.IteratorIntrinsic.setIteratorStep
            else
                JsHeap.arrayGetIndex intrinsics JsHeap.IteratorIntrinsic.arrayIteratorStep

        /// IteratorStep + IteratorValue on a record: the next value, or the done
        /// sentinel. The record counts as done while `next()` runs and until a value
        /// has been read, so an exception from `next`, `done` or `value` leaves a
        /// record that `closeRecord` does not touch (the spec does not close then).
        and stepRecord (record: JsHeap.Value) =
            let direct = JsHeap.intValue (JsHeap.hiddenGet record JsHeap.HiddenSlot.iteratorRecordDirect)
            if direct = 1L then
                // An engine step that runs no page code: it cannot throw, so the
                // record only changes state when the iterator is exhausted.
                let value =
                    JsHeap.call0
                        (JsHeap.hiddenGet record Layout.hiddenIterNext)
                        (JsHeap.hiddenGet record Layout.hiddenIterIterator)
                if value = doneSentinel () then
                    JsHeap.hiddenSet record Layout.hiddenIterDone (JsHeap.bool true) |> ignore
                value
            elif direct = 2L then
                JsHeap.hiddenSet record Layout.hiddenIterDone (JsHeap.bool true) |> ignore
                let value =
                    JsHeap.call0
                        (JsHeap.hiddenGet record Layout.hiddenIterNext)
                        (JsHeap.hiddenGet record Layout.hiddenIterIterator)
                if value <> doneSentinel () then
                    JsHeap.hiddenSet record Layout.hiddenIterDone (JsHeap.bool false) |> ignore
                value
            else
                stepRecordThroughNext record

        and stepRecordThroughNext (record: JsHeap.Value) =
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

        /// The body of a quiet IteratorClose, run under a protected call: GetMethod
        /// (iterator, "return") and the call. Whatever it throws is dropped by the
        /// caller.
        and closeQuietly (_thisArg: JsHeap.Value) (iterator: JsHeap.Value) =
            let returnFn = JsHeap.getInvokingAccessors iterator (JsHeap.nameLiteral "return")
            if usable returnFn then
                JsHeap.call0 returnFn iterator |> ignore
            JsHeap.undefined()

        /// IteratorClose for a record that is not done. `checkResult` is false for a
        /// throw completion: the original exception wins, so nothing `return` does -
        /// its result, or an exception it (or reading it) throws - is observed.
        and closeRecord (record: JsHeap.Value) (checkResult: bool) =
            if JsHeap.hiddenGet record Layout.hiddenIterDone = JsHeap.bool false then
                JsHeap.hiddenSet record Layout.hiddenIterDone (JsHeap.bool true) |> ignore
                let iterator = JsHeap.hiddenGet record Layout.hiddenIterIterator
                if checkResult then
                    let returnFn = JsHeap.getInvokingAccessors iterator (JsHeap.nameLiteral "return")
                    if usable returnFn then
                        let result = JsHeap.call0 returnFn iterator
                        if not (isObjectLike result) then
                            throwResultNotObject ()
                        else
                            JsHeap.undefined()
                    else
                        JsHeap.undefined()
                else
                    JsHeap.call1Protected
                        (JsHeap.functionValue closeQuietly (JsHeap.nameLiteral "closeQuietly"))
                        (JsHeap.undefined())
                        iterator
                    |> ignore
                    if JsHeap.hasException() then
                        JsHeap.takeException() |> ignore
                    JsHeap.undefined()
            else
                JsHeap.undefined()

        /// forof_open. Returns either an array for emitted code to index (the
        /// iterable itself when its iteration is unobservable, or a fresh array of
        /// code points for a string whose iteration is unobservable) or an iterator
        /// record. null / undefined and anything without an @@iterator method are a
        /// TypeError.
        and forofOpen (_thisArg: JsHeap.Value) (iterable: JsHeap.Value) =
            if arrayIterationIsPristine iterable then
                iterable
            elif isUndefinedOrNull iterable then
                throwNullishNotIterable iterable
            elif isString iterable && stringIterationIsPristine () then
                appendCodePoints (JsHeap.newArray 0L) iterable (-1L)
            else
                let iteratorFn = iteratorMethodOf iterable
                if isFunction iteratorFn then
                    openRecord iterable iteratorFn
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

        /// Append elements of an indexed array from `startIndex` to `target`,
        /// refreshing length if a hole lookup invokes a getter that mutates `source`.
        and appendArrayTail (target: JsHeap.Value) (source: JsHeap.Value) (startIndex: int64) =
            let mutable len = JsHeap.arrayLength source
            let mutable i = startIndex
            while i < len do
                if JsHeap.arrayHasIndex source i then
                    JsHeap.arrayPush target (JsHeap.arrayGetIndex source i) |> ignore
                else
                    JsHeap.arrayPush target (itemAt source i) |> ignore
                    len <- JsHeap.arrayLength source
                i <- i + 1L

        /// forof_close: the loop is left before the iterator finished.
        /// Arrays (including forwarded arrays) and non-objects have no iterator to close.
        and forofClose (_thisArg: JsHeap.Value) (record: JsHeap.Value) (isThrow: JsHeap.Value) =
            if JsHeap.kind record = JsHeap.ValueKind.object then
                closeRecord record (isThrow <> JsHeap.bool true)
            else
                JsHeap.undefined()

        /// Spread: append every value of `source` to the array `target`.
        and spreadAppend (_thisArg: JsHeap.Value) (target: JsHeap.Value) (source: JsHeap.Value) =
            if arrayIterationIsPristine source then
                appendArrayTail target source 0L
            elif isUndefinedOrNull source then
                throwNullishNotIterable source |> ignore
            elif isString source && stringIterationIsPristine () then
                appendCodePoints target source (-1L) |> ignore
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
                    throwNotIterable () |> ignore
            target

        /// Array destructuring: something the pattern can index. `count` is the
        /// number of element positions of the pattern, negative when it ends in a
        /// rest element. An array whose iteration is unobservable is returned as it
        /// is. Any other iterable is stepped `count` times (to exhaustion for a rest
        /// element) into a fresh array, and closed when the pattern is exhausted
        /// before the iterator is. A value that is not iterable is a TypeError.
        and iterTake (_thisArg: JsHeap.Value) (source: JsHeap.Value) (count: JsHeap.Value) =
            if arrayIterationIsPristine source then
                source
            elif isUndefinedOrNull source then
                throwNullishNotIterable source
            elif isString source && stringIterationIsPristine () then
                appendCodePoints (JsHeap.newArray 0L) source (JsHeap.intValue count)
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
                    throwNotIterable ()

        /// Array destructuring (Ast.Intrinsic.DestructOpen ...): the pattern steps the
        /// iterator once per element position, interleaved with its targets and
        /// defaults. destructOpen is forofOpen: an array whose iteration cannot be
        /// observed comes back as it is (the pattern indexes it), anything else as an
        /// iterator record.
        and destructOpen (_thisArg: JsHeap.Value) (source: JsHeap.Value) =
            forofOpen (JsHeap.undefined()) source

        /// The value at an element position: undefined once the iterator is done, and
        /// `next` is not called again then.
        and destructStep (_thisArg: JsHeap.Value) (opened: JsHeap.Value) (index: JsHeap.Value) =
            if isArray opened then
                let i = JsHeap.intValue index
                if i < JsHeap.arrayLength opened then arrayElement opened i else JsHeap.undefined()
            elif JsHeap.hiddenGet opened Layout.hiddenIterDone = JsHeap.bool true then
                JsHeap.undefined()
            else
                let value = stepRecord opened
                if value = doneSentinel () then JsHeap.undefined() else value

        /// A rest element: the values from `index` on (for a record, the values its
        /// iterator has not produced yet).
        and destructRest (_thisArg: JsHeap.Value) (opened: JsHeap.Value) (index: JsHeap.Value) =
            let result = JsHeap.newArray 0L
            if isArray opened then
                appendArrayTail result opened (JsHeap.intValue index)
            elif JsHeap.hiddenGet opened Layout.hiddenIterDone = JsHeap.bool false then
                let mutable running = true
                while running do
                    let value = stepRecord opened
                    if value = doneSentinel () then running <- false
                    else JsHeap.arrayPush result value |> ignore
            result

        /// IteratorClose when the pattern ends before the iterator (isThrow false), or
        /// on an abrupt completion of the pattern (isThrow true for a throw: quietly).
        /// Nothing for an array, a done record, or a record never opened (undefined).
        and destructClose (_thisArg: JsHeap.Value) (opened: JsHeap.Value) (isThrow: JsHeap.Value) =
            if JsHeap.kind opened = JsHeap.ValueKind.object then closeRecord opened (isThrow <> JsHeap.bool true)
            else JsHeap.undefined()

        /// Array.from: an iterable is iterated through its iterator; anything
        /// without an @@iterator method is read as an array-like. The mapper, when
        /// it is a function, sees (value, index); when it throws, the iterator is
        /// closed and the mapper's exception propagates.
        and arrayFrom (_thisArg: JsHeap.Value) (source: JsHeap.Value) (mapper: JsHeap.Value) (mapThisArg: JsHeap.Value) =
            if isUndefinedOrNull source then
                throwNullishNotIterable source
            else
                let result = JsHeap.newArray 0L
                let mutable index = 0L
                if isString source && stringIterationIsPristine () then
                    let points = appendCodePoints (JsHeap.newArray 0L) source (-1L)
                    let len = JsHeap.arrayLength points
                    while index < len do
                        let value = JsHeap.arrayGetIndex points index
                        let mapped =
                            if isFunction mapper then JsHeap.call2 mapper mapThisArg value (JsHeap.int index)
                            else value
                        JsHeap.arrayPush result mapped |> ignore
                        index <- index + 1L
                else
                    let iteratorFn = iteratorMethodOf source
                    if isFunction iteratorFn then
                        let record = openRecord source iteratorFn
                        let mutable running = true
                        while running do
                            let value = stepRecord record
                            if value = doneSentinel () then running <- false
                            elif isFunction mapper then
                                let mapped = JsHeap.call2Protected mapper mapThisArg value (JsHeap.int index)
                                if JsHeap.hasException() then
                                    let error = JsHeap.takeException()
                                    closeRecord record false |> ignore
                                    JsHeap.throwValue error |> ignore
                                JsHeap.arrayPush result mapped |> ignore
                                index <- index + 1L
                            else
                                JsHeap.arrayPush result value |> ignore
                                index <- index + 1L
                    else
                        let len = lengthOf source
                        if len > 268435455L then
                            let ctor = JsHeap.get (JsHeap.globalThis()) (JsHeap.nameLiteral "RangeError")
                            JsHeap.throwValue (JsHeap.call1 ctor (JsHeap.undefined()) (JsHeap.stringLiteral "Invalid array length")) |> ignore
                        while index < len do
                            let value = itemAt source index
                            let mapped =
                                if isFunction mapper then JsHeap.call2 mapper mapThisArg value (JsHeap.int index)
                                else value
                            JsHeap.arrayPush result mapped |> ignore
                            index <- index + 1L
                result

        /// Object.fromEntries(iterable): every entry must be an object; its "0" and
        /// "1" become a data property of the result. The iterator is closed when an
        /// entry is not an object.
        and objectFromEntries (_thisArg: JsHeap.Value) (iterable: JsHeap.Value) =
            let result = JsHeap.newObject()
            let opened = forofOpen (JsHeap.undefined()) iterable
            let mutable index = 0L
            let mutable running = true
            while running do
                let entry = forofNext (JsHeap.undefined()) opened (JsHeap.int index)
                if entry = doneSentinel () then
                    running <- false
                elif not (isObjectLike entry) then
                    forofClose (JsHeap.undefined()) opened (JsHeap.bool true) |> ignore
                    JsHeap.throwValue (typeError (JsHeap.stringLiteral "Iterator value is not an entry object")) |> ignore
                else
                    let key = itemAt entry 0L
                    let value = itemAt entry 1L
                    JsHeap.setByValue result key value |> ignore
                    index <- index + 1L
            result

        let intrinsics = JsHeap.runtimeContextGet JsHeap.RuntimeContextSlot.iteratorIntrinsics
        JsHeap.arraySet intrinsics JsHeap.IteratorIntrinsic.destructOpen
            (JsHeap.functionValue destructOpen (JsHeap.nameLiteral "destructOpen")) |> ignore
        JsHeap.arraySet intrinsics JsHeap.IteratorIntrinsic.destructStep
            (JsHeap.functionValue destructStep (JsHeap.nameLiteral "destructStep")) |> ignore
        JsHeap.arraySet intrinsics JsHeap.IteratorIntrinsic.destructRest
            (JsHeap.functionValue destructRest (JsHeap.nameLiteral "destructRest")) |> ignore
        JsHeap.arraySet intrinsics JsHeap.IteratorIntrinsic.destructClose
            (JsHeap.functionValue destructClose (JsHeap.nameLiteral "destructClose")) |> ignore
        if JsHeap.kind (JsHeap.runtimeContextGet Layout.ContextSlot.forofDone) <> JsHeap.ValueKind.object then
            JsHeap.runtimeContextSet Layout.ContextSlot.forofDone (JsHeap.newObject()) |> ignore
        let objectCtor = JsHeap.get (JsHeap.globalThis()) (JsHeap.nameLiteral "Object")
        if isFunction objectCtor then
            let fromEntriesFn = JsHeap.functionValue objectFromEntries (JsHeap.nameLiteral "fromEntries")
            JsHeap.defineOwnData objectCtor (JsHeap.nameLiteral "fromEntries") fromEntriesFn |> ignore
            JsHeap.setOwnPropertyFlagsByValue objectCtor (JsHeap.stringLiteral "fromEntries") 5L |> ignore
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
            (JsHeap.functionValue arrayFrom (JsHeap.nameLiteral "arrayFrom"))
    @>
