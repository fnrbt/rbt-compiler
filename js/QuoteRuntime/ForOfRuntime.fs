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
module JsArgs = Js.QuoteLang.JsArgs
module JsHeap = Js.QuoteLang.JsHeap
module JsObjectDef = Js.QuoteLang.JsObjectDef
module Layout = Js.QuoteLang.CoroutineLayout

type IteratorBrand = class end

module private Helper =
    // HiddenSlot.iteratorKind, disjoint from the built-in collection iterators.
    [<Literal>]
    let wrapper = 50L
    [<Literal>]
    let helper = 51L
    [<Literal>]
    let freshHelper = 52L

    [<Literal>]
    let map = 1L
    [<Literal>]
    let filter = 2L
    [<Literal>]
    let flatMap = 3L
    [<Literal>]
    let take = 4L
    [<Literal>]
    let drop = 5L
    [<Literal>]
    let chunks = 6L
    [<Literal>]
    let windows = 7L
    [<Literal>]
    let partialWindows = 8L

    // The traced cells of a suspended helper.
    [<Literal>]
    let outer = 0L
    [<Literal>]
    let argument = 1L
    [<Literal>]
    let counter = 2L
    [<Literal>]
    let inner = 3L
    [<Literal>]
    let operation = 4L

module private Composite =
    [<Literal>]
    let concat = 10L
    [<Literal>]
    let shortest = 11L
    [<Literal>]
    let longest = 12L
    [<Literal>]
    let strict = 13L

let forOfGlobalsQuotation : Expr<JsHeap.Value> =
    <@
        let rec isUndefinedOrNull (value: JsHeap.Value) =
            let kind = JsHeap.kind value
            kind = JsHeap.ValueKind.undefined || kind = JsHeap.ValueKind.null_

        and usable (value: JsHeap.Value) =
            not (isUndefinedOrNull value)

        and isFunction (value: JsHeap.Value) =
            (%JsHeap.isCallableQuotation) value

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
                elif kind = JsHeap.ValueKind.bigint then
                    JsHeap.strictEquals value (JsHeap.bi_from_i64 0L) = JsHeap.bool false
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
            || (kind = JsHeap.ValueKind.other && JsHeap.isRegex value = JsHeap.bool true)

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
            // A proxy's get trap must receive the symbol, not its storage name.
            let iteratorFn = JsHeap.getByStringInvokingAccessors value (JsHeap.wellKnownSymbol 1L)
            if isFunction iteratorFn || isUndefinedOrNull iteratorFn then iteratorFn
            else throwNotIterable ()

        and requireIteratorMethod (value: JsHeap.Value) =
            let method = iteratorMethodOf value
            if usable method then method else throwNotIterable ()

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
                directRecord iterator

        /// GetIteratorDirect snapshots `next` without consulting @@iterator.
        and directRecord (iterator: JsHeap.Value) =
            let nextFn = JsHeap.getInvokingAccessors iterator (JsHeap.nameLiteral "next")
            let direct = directStepKind iterator nextFn
            let record = JsHeap.newObject()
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
                stepRecordThroughNext record true

        and stepRecordThroughNext (record: JsHeap.Value) (readValue: bool) =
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
                let value =
                    if readValue then JsHeap.getInvokingAccessors step (JsHeap.nameLiteral "value")
                    else JsHeap.undefined()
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

        and closeAbruptly (iterator: JsHeap.Value) =
            JsHeap.call1Protected
                (JsHeap.functionValue closeQuietly (JsHeap.nameLiteral "closeQuietly"))
                (JsHeap.undefined())
                iterator
            |> ignore
            if JsHeap.hasException() then
                JsHeap.takeException() |> ignore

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
                    closeAbruptly iterator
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

        // AddEntriesFromIterable reads both fields before ToPropertyKey. Only
        // failures processing the entry close the iterator, never a failed step.
        and addEntry (result: JsHeap.Value) (entry: JsHeap.Value) =
            if not (isObjectLike entry) then
                JsHeap.throwValue (typeError (JsHeap.stringLiteral "Iterator value is not an entry object"))
            else
                let key = JsHeap.getByStringInvokingAccessors entry (JsHeap.stringLiteral "0")
                let value = JsHeap.getByStringInvokingAccessors entry (JsHeap.stringLiteral "1")
                let primitive = JsHeap.coerce_toPrimitive key 2L
                let name =
                    if JsHeap.kind primitive = JsHeap.ValueKind.other then JsHeap.symbolKey primitive
                    else JsHeap.toString primitive
                JsHeap.defineOwnDataByValue result name value

        and objectFromEntries (_thisArg: JsHeap.Value) (iterable: JsHeap.Value) =
            if isUndefinedOrNull iterable then throwNullishNotIterable iterable
            else
                // Even a built-in array iterator may acquire a `return` during a getter.
                let opened = openRecord iterable (requireIteratorMethod iterable)
                let result = JsHeap.newObject()
                let adder = JsHeap.functionValue addEntry (JsHeap.nameLiteral "addEntry")
                let mutable running = true
                while running do
                    let entry = stepRecord opened
                    if entry = doneSentinel () then running <- false
                    else
                        JsHeap.call1Protected adder result entry |> ignore
                        if JsHeap.hasException() then
                            let error = JsHeap.takeException()
                            closeRecord opened false |> ignore
                            JsHeap.throwValue error |> ignore
                result

        // Iterator.from, flatMap and zip accept an iterator without @@iterator. Only
        // Iterator.from also accepts a string primitive.
        and flattenable (value: JsHeap.Value) (allowStrings: bool) =
            if not (isObjectLike value || (allowStrings && isString value)) then
                throwNotIterable ()
            else
                let iteratorFn = iteratorMethodOf value
                let iterator = if usable iteratorFn then JsHeap.call0 iteratorFn value else value
                if isObjectLike iterator then iterator else throwNotIterable ()

        and iteratorResult (value: JsHeap.Value) =
            let done_ = value = doneSentinel ()
            let result = JsHeap.newObject()
            JsHeap.defineOwnData result (JsHeap.nameLiteral "value") (if done_ then JsHeap.undefined() else value) |> ignore
            JsHeap.defineOwnData result (JsHeap.nameLiteral "done") (JsHeap.bool done_) |> ignore
            result

        and incompatibleReceiver () =
            JsHeap.throwValue (typeError (JsHeap.stringLiteral "Incompatible iterator receiver"))

        and requireIterator (iterator: JsHeap.Value) =
            if not (isObjectLike iterator) then incompatibleReceiver () |> ignore

        // Callback and limit validation precede even the lookup of `next`.
        and requireCallback (iterator: JsHeap.Value) (callback: JsHeap.Value) =
            requireIterator iterator
            if not (isFunction callback) then
                closeAbruptly iterator
                JsHeap.throwValue (typeError (JsHeap.stringLiteral "Iterator callback is not callable")) |> ignore

        and indexValue (index: int64) =
            if index <= 268435455L then JsHeap.int index
            else JsHeap.numberFromFloat64Bits (Float.fromInt index)

        and indexOf (number: JsHeap.Value) =
            if JsHeap.isSmi number then JsHeap.intValue number
            else Float.toInt (JsHeap.float64Bits number)

        // Drop uses IteratorStep, not IteratorStepValue: a skipped result's
        // `value` getter must never run. Engine steps already omit the result.
        and skipOne (record: JsHeap.Value) =
            if JsHeap.hiddenGet record JsHeap.HiddenSlot.iteratorRecordDirect = JsHeap.int 0L then
                stepRecordThroughNext record false
            else stepRecord record

        // The argument starts as the size. After the first full window it is
        // a private ring of the overlapping elements; counter indexes its head.
        // Never retain a yielded array: the caller is free to mutate it.
        and groupStep (state: JsHeap.Value) (op: int64) (outer: JsHeap.Value) (argument: JsHeap.Value) =
            // A partial group already observed exhaustion on the previous call.
            let first =
                if JsHeap.hiddenGet outer Layout.hiddenIterDone = JsHeap.bool true then doneSentinel ()
                else stepRecord outer
            if first = doneSentinel () then doneSentinel ()
            elif isArray argument then
                let len = JsHeap.arrayLength argument
                let head = JsHeap.intValue (JsHeap.arrayGetIndex state Helper.counter)
                let result = JsHeap.newArray (len + 1L)
                let mutable i = 0L
                while i < len do
                    let pos = head + i
                    let index = if pos < len then pos else pos - len
                    JsHeap.arraySet result i (JsHeap.arrayGetIndex argument index) |> ignore
                    i <- i + 1L
                JsHeap.arraySet result len first |> ignore
                JsHeap.arraySet argument head first |> ignore
                JsHeap.arraySet state Helper.counter (JsHeap.int (if head + 1L = len then 0L else head + 1L)) |> ignore
                result
            else
                // A valid size can be 2^32-1 even for a very short source.
                let size = indexOf argument
                let result = JsHeap.newArray 1L
                JsHeap.arraySet result 0L first |> ignore
                let mutable count = 1L
                let mutable exhausted = false
                while count < size && not exhausted do
                    let value = stepRecord outer
                    if value = doneSentinel () then exhausted <- true
                    else
                        JsHeap.arrayPush result value |> ignore
                        count <- count + 1L
                if exhausted && op = Helper.windows then doneSentinel ()
                else
                    if not exhausted && op <> Helper.chunks && size > 1L then
                        let ring = JsHeap.newArray (size - 1L)
                        let mutable i = 1L
                        while i < size do
                            JsHeap.arraySet ring (i - 1L) (JsHeap.arrayGetIndex result i) |> ignore
                            i <- i + 1L
                        JsHeap.arraySet state Helper.argument ring |> ignore
                    result

        // Concat caches every @@iterator method at construction, but opens
        // only one iterator at a time. Discard each pair as it is consumed.
        and concatStep (state: JsHeap.Value) (active: JsHeap.Value) (pairs: JsHeap.Value) =
            let mutable value = if usable active then stepRecord active else doneSentinel ()
            if value = doneSentinel () then
                let mutable i = JsHeap.intValue (JsHeap.arrayGetIndex state Helper.counter)
                let count = JsHeap.arrayLength pairs
                while value = doneSentinel () && i < count do
                    let record = openRecord (JsHeap.arrayGetIndex pairs i) (JsHeap.arrayGetIndex pairs (i + 1L))
                    JsHeap.arraySet pairs i (JsHeap.undefined()) |> ignore
                    JsHeap.arraySet pairs (i + 1L) (JsHeap.undefined()) |> ignore
                    i <- i + 2L
                    value <- stepRecord record
                    if value <> doneSentinel () then
                        JsHeap.arraySet state Helper.outer record |> ignore
                        JsHeap.arraySet state Helper.counter (JsHeap.int i) |> ignore
            value

        and isZip (op: int64) =
            op >= Composite.shortest && op <= Composite.strict

        // IteratorCloseAll in reverse order. If a normal close throws, the
        // protected resume closes the remaining records with that exception
        // pending. closeRecord marks a record done before invoking `return`.
        and closeZip (records: JsHeap.Value) (normal: bool) =
            let mutable i = JsHeap.arrayLength records
            while i > 0L do
                i <- i - 1L
                let record = JsHeap.arrayGetIndex records i
                if usable record then closeRecord record normal |> ignore

        // During setup `counter` holds the input record (zip) or the source
        // object (zipKeyed). `argument` is the private snapshot of own keys
        // for zipKeyed, compacted in place; undefined selects array results.
        and prepareZip (state: JsHeap.Value) =
            let source = JsHeap.arrayGetIndex state Helper.counter
            let records = JsHeap.arrayGetIndex state Helper.outer
            let keys = JsHeap.arrayGetIndex state Helper.argument
            let padding = JsHeap.arrayGetIndex state Helper.inner
            if usable keys then
                let length = JsHeap.arrayLength keys
                let mutable i = 0L
                let mutable kept = 0L
                while i < length do
                    let key = JsHeap.arrayGetIndex keys i
                    let desc = JsHeap.getOwnPropertyDescriptor source key
                    if usable desc && JsHeap.get desc (JsHeap.nameLiteral "enumerable") = JsHeap.bool true then
                        let value = JsHeap.getByStringInvokingAccessors source key
                        if value <> JsHeap.undefined() then
                            JsHeap.arrayPush records (directRecord (flattenable value false)) |> ignore
                            if kept <> i then JsHeap.arraySet keys kept key |> ignore
                            kept <- kept + 1L
                    if kept <= i then JsHeap.arraySet keys i (JsHeap.undefined()) |> ignore
                    i <- i + 1L
            else
                let mutable value = stepRecord source
                while value <> doneSentinel () do
                    JsHeap.arrayPush records (directRecord (flattenable value false)) |> ignore
                    value <- stepRecord source
            JsHeap.arraySet state Helper.counter (JsHeap.undefined()) |> ignore

            // Padding is read eagerly, but only after all inputs are open.
            // Even zero inputs require opening and closing an iterable pad.
            let count = JsHeap.arrayLength records
            let pads = if usable padding then JsHeap.newArray count else JsHeap.undefined()
            if usable keys then
                let mutable i = 0L
                while i < count do
                    let key = JsHeap.arrayGetIndex keys i
                    if usable padding then
                        JsHeap.arraySet pads i (JsHeap.getByStringInvokingAccessors padding key) |> ignore
                    // Only the result object's data-property stores use the
                    // internal string key. All observable Gets use the symbol.
                    if not (isString key) then JsHeap.arraySet keys i (JsHeap.symbolKey key) |> ignore
                    i <- i + 1L
            elif usable padding then
                let iter = openRecord padding (requireIteratorMethod padding)
                let mutable i = 0L
                let mutable more = true
                while i < count do
                    let value = if more then stepRecord iter else doneSentinel ()
                    if value = doneSentinel () then more <- false
                    JsHeap.arraySet pads i (if more then value else JsHeap.undefined()) |> ignore
                    i <- i + 1L
                if more then closeRecord iter true |> ignore
            JsHeap.arraySet state Helper.inner pads |> ignore
            JsHeap.undefined()

        and putZipValue (row: JsHeap.Value) (keys: JsHeap.Value) (pads: JsHeap.Value) (i: int64) (value: JsHeap.Value) =
            let item =
                if value <> doneSentinel () then value
                elif usable pads then JsHeap.arrayGetIndex pads i
                else JsHeap.undefined()
            if usable keys then JsHeap.defineOwnDataByValue row (JsHeap.arrayGetIndex keys i) item |> ignore
            else JsHeap.arraySet row i item |> ignore

        and zipStep (state: JsHeap.Value) (op: int64) (records: JsHeap.Value) (keys: JsHeap.Value) =
            let count = JsHeap.arrayLength records
            let pads = JsHeap.arrayGetIndex state Helper.inner
            let mutable row = doneSentinel ()
            let mutable i = 0L
            while i < count do
                let record = JsHeap.arrayGetIndex records i
                let value = if usable record then stepRecord record else doneSentinel ()
                if value = doneSentinel () && op <> Composite.longest then
                    if op = Composite.shortest then closeZip records true
                    else
                        // Strict: if the first input ended, check only `done`
                        // on each remaining result, stopping at the first mismatch.
                        let mutable mismatch = i <> 0L
                        let mutable k = 1L
                        while not mismatch && k < count do
                            mismatch <- skipOne (JsHeap.arrayGetIndex records k) <> doneSentinel ()
                            k <- k + 1L
                        if mismatch then
                            JsHeap.throwValue (typeError (JsHeap.stringLiteral "Iterator lengths differ")) |> ignore
                    row <- doneSentinel ()
                    i <- count
                else
                    if value = doneSentinel () then
                        if usable record then JsHeap.arraySet records i (JsHeap.undefined()) |> ignore
                    elif row = doneSentinel () then
                        // No row for an empty zip or an all-padding round.
                        row <- if usable keys then JsHeap.newObjectWithPrototype (JsHeap.null_()) else JsHeap.newArray count
                        let mutable j = 0L
                        while j < i do
                            putZipValue row keys pads j (doneSentinel ())
                            j <- j + 1L
                    if row <> doneSentinel () then putZipValue row keys pads i value
                    i <- i + 1L
            row

        and closeHelperState (state: JsHeap.Value) (normal: bool) =
            let op = JsHeap.intValue (JsHeap.arrayGetIndex state Helper.operation)
            let outer = JsHeap.arrayGetIndex state Helper.outer
            if isZip op then closeZip outer normal
            else
                if op = Helper.flatMap then
                    let inner = JsHeap.arrayGetIndex state Helper.inner
                    if usable inner then closeRecord inner normal |> ignore
                if usable outer then closeRecord outer normal |> ignore

        and helperClose (state: JsHeap.Value) =
            closeHelperState state true
            doneSentinel ()

        and helperStep (state: JsHeap.Value) =
            let op = JsHeap.intValue (JsHeap.arrayGetIndex state Helper.operation)
            let outer = JsHeap.arrayGetIndex state Helper.outer
            let argument = JsHeap.arrayGetIndex state Helper.argument
            if op = Helper.chunks || op = Helper.windows || op = Helper.partialWindows then
                groupStep state op outer argument
            elif op = Helper.take then
                let remaining = indexOf argument
                if remaining = 0L then
                    closeRecord outer true |> ignore
                    doneSentinel ()
                else
                    if remaining > 0L then
                        JsHeap.arraySet state Helper.argument (indexValue (remaining - 1L)) |> ignore
                    stepRecord outer
            elif op = Composite.concat then concatStep state outer argument
            elif isZip op then zipStep state op outer argument
            elif op = Helper.drop then
                let mutable remaining = indexOf argument
                let mutable exhausted = false
                while remaining <> 0L && not exhausted do
                    exhausted <- skipOne outer = doneSentinel ()
                    if remaining > 0L then remaining <- remaining - 1L
                if exhausted then doneSentinel ()
                else
                    if argument <> JsHeap.int 0L then JsHeap.arraySet state Helper.argument (JsHeap.int 0L) |> ignore
                    stepRecord outer
            else
                let mutable running = true
                let mutable result = doneSentinel ()
                let mutable inner = JsHeap.arrayGetIndex state Helper.inner
                let mutable counter = indexOf (JsHeap.arrayGetIndex state Helper.counter)
                while running do
                    if usable inner then
                        result <- stepRecord inner
                        if result = doneSentinel () then
                            inner <- JsHeap.undefined()
                            JsHeap.arraySet state Helper.inner inner |> ignore
                        else running <- false
                    else
                        let value = stepRecord outer
                        if value = doneSentinel () then
                            running <- false
                        else
                            let mapped = JsHeap.call2 argument (JsHeap.undefined()) value (indexValue counter)
                            if counter < 9007199254740992L then counter <- counter + 1L
                            if op = Helper.flatMap then
                                inner <- directRecord (flattenable mapped false)
                                JsHeap.arraySet state Helper.inner inner |> ignore
                            elif op = Helper.map then
                                result <- mapped
                                running <- false
                            elif truthy mapped then
                                result <- value
                                running <- false
                if result <> doneSentinel () then
                    JsHeap.arraySet state Helper.counter (indexValue counter) |> ignore
                result

        and iteratorToArray (thisArg: JsHeap.Value) =
            requireIterator thisArg
            let record = directRecord thisArg
            let result = JsHeap.newArray 0L
            let mutable value = stepRecord record
            while value <> doneSentinel () do
                JsHeap.arrayPush result value |> ignore
                value <- stepRecord record
            result

        and checkCallbackResult (record: JsHeap.Value) =
            if JsHeap.hasException() then
                let error = JsHeap.takeException()
                closeRecord record false |> ignore
                JsHeap.throwValue error |> ignore

        and iteratorReduce (thisArg: JsHeap.Value) (callback: JsHeap.Value) (initial: JsHeap.Value) =
            let hasInitial = JsArgs.count (JsArgs.current()) >= 2L
            requireCallback thisArg callback
            let record = directRecord thisArg
            let mutable acc = if hasInitial then initial else stepRecord record
            let mutable index = if hasInitial then 0L else 1L
            if acc = doneSentinel () then
                JsHeap.throwValue (typeError (JsHeap.stringLiteral "Reduce of empty iterator with no initial value"))
            else
                let mutable value = stepRecord record
                while value <> doneSentinel () do
                    acc <- JsHeap.call3Protected callback (JsHeap.undefined()) acc value (indexValue index)
                    checkCallbackResult record
                    if index < 9007199254740992L then index <- index + 1L
                    value <- stepRecord record
                acc

        // The terminal visitors differ only in when they short-circuit and
        // which value they return. Early success/failure is a normal close.
        and visit (iterator: JsHeap.Value) (callback: JsHeap.Value) (stopOn: JsHeap.Value) (find: bool) =
            requireCallback iterator callback
            let record = directRecord iterator
            let mutable index = 0L
            let mutable result =
                if find || isUndefinedOrNull stopOn then JsHeap.undefined()
                else JsHeap.bool (stopOn = JsHeap.bool false)
            let mutable running = true
            while running do
                let value = stepRecord record
                if value = doneSentinel () then running <- false
                else
                    let selected = JsHeap.call2Protected callback (JsHeap.undefined()) value (indexValue index)
                    checkCallbackResult record
                    if usable stopOn && JsHeap.bool (truthy selected) = stopOn then
                        closeRecord record true |> ignore
                        result <- if find then value else stopOn
                        running <- false
                    if index < 9007199254740992L then index <- index + 1L
            result

        and iteratorForEach (thisArg: JsHeap.Value) (callback: JsHeap.Value) =
            visit thisArg callback (JsHeap.undefined()) false

        and iteratorSome (thisArg: JsHeap.Value) (callback: JsHeap.Value) =
            visit thisArg callback (JsHeap.bool true) false

        and iteratorEvery (thisArg: JsHeap.Value) (callback: JsHeap.Value) =
            visit thisArg callback (JsHeap.bool false) false

        and iteratorFind (thisArg: JsHeap.Value) (callback: JsHeap.Value) =
            visit thisArg callback (JsHeap.bool true) true

        and iteratorConstructor (_thisArg: JsHeap.Value) =
            JsHeap.throwValue (typeError (JsHeap.stringLiteral "Iterator is an abstract class"))

        let intrinsics = JsHeap.runtimeContextGet JsHeap.RuntimeContextSlot.iteratorIntrinsics
        let iteratorPrototype = JsHeap.arrayGetIndex intrinsics JsHeap.IteratorIntrinsic.iteratorPrototype
        let helperPrototype = JsHeap.newObjectWithPrototype iteratorPrototype
        let wrapperPrototype = JsHeap.newObjectWithPrototype iteratorPrototype
        let iteratorCtor = JsHeap.constructorValue iteratorConstructor (JsHeap.nameLiteral "Iterator")
        let rangeErrorCtor = JsHeap.get (JsHeap.globalThis()) (JsHeap.nameLiteral "RangeError")
        let resumeFn = JsHeap.functionValue helperStep (JsHeap.nameLiteral "iteratorHelperStep")
        let closeFn = JsHeap.functionValue helperClose (JsHeap.nameLiteral "iteratorHelperClose")
        let prepareZipFn = JsHeap.functionValue prepareZip (JsHeap.nameLiteral "iteratorPrepareZip")
        let ownKeysFn = JsHeap.get (JsHeap.get (JsHeap.globalThis()) (JsHeap.nameLiteral "Reflect")) (JsHeap.nameLiteral "ownKeys")

        let mapCtor = JsHeap.get (JsHeap.globalThis()) (JsHeap.nameLiteral "Map")
        let mapProto = JsHeap.get mapCtor (JsHeap.nameLiteral "prototype")
        let mapGet = JsHeap.get mapProto (JsHeap.nameLiteral "get")
        let mapSet = JsHeap.get mapProto (JsHeap.nameLiteral "set")
        let construct = JsHeap.get (JsHeap.get (JsHeap.globalThis()) (JsHeap.nameLiteral "Reflect")) (JsHeap.nameLiteral "construct")

        // Both the callback and ToPropertyKey can throw. Keep them inside the
        // close boundary, but let next/done/value failures escape directly.
        let rec addGrouped (result: JsHeap.Value) (callback: JsHeap.Value) (value: JsHeap.Value)
                           (index: JsHeap.Value) (asMap: JsHeap.Value) =
            let raw = JsHeap.call2 callback (JsHeap.undefined()) value index
            let key =
                if asMap = JsHeap.bool true then raw
                else
                    let primitive = JsHeap.coerce_toPrimitive raw 2L
                    if JsHeap.kind primitive = JsHeap.ValueKind.other then JsHeap.symbolKey primitive
                    else JsHeap.toString primitive
            let existing =
                if asMap = JsHeap.bool true then JsHeap.call1 mapGet result key
                else JsHeap.getByValue result key
            if isArray existing then JsHeap.arrayPush existing value |> ignore
            else
                let group = JsHeap.newArray 0L
                JsHeap.arrayPush group value |> ignore
                if asMap = JsHeap.bool true then JsHeap.call2 mapSet result key group |> ignore
                else JsHeap.defineOwnDataByValue result key group |> ignore
            JsHeap.undefined()

        let groupAdder = JsHeap.functionValue addGrouped (JsHeap.nameLiteral "addGrouped")
        let rec groupBy (items: JsHeap.Value) (callback: JsHeap.Value) (asMap: bool) =
            if isUndefinedOrNull items then throwNullishNotIterable items
            elif not (isFunction callback) then
                JsHeap.throwValue (typeError (JsHeap.stringLiteral "groupBy callback is not callable"))
            else
                let record = openRecord items (requireIteratorMethod items)
                let result =
                    if asMap then JsHeap.call2 construct (JsHeap.undefined()) mapCtor (JsHeap.newArray 0L)
                    else JsHeap.newObjectWithPrototype (JsHeap.null_())
                let mutable index = 0L
                let mutable running = true
                while running do
                    if index >= 9007199254740991L then
                        closeRecord record false |> ignore
                        JsHeap.throwValue (typeError (JsHeap.stringLiteral "Too many items to group")) |> ignore
                    let value = stepRecord record
                    if value = doneSentinel () then running <- false
                    else
                        JsHeap.call4Protected groupAdder result callback value (indexValue index) (JsHeap.bool asMap) |> ignore
                        if JsHeap.hasException() then
                            let error = JsHeap.takeException()
                            closeRecord record false |> ignore
                            JsHeap.throwValue error |> ignore
                        index <- index + 1L
                result

        and objectGroupBy (_receiver: JsHeap.Value) (items: JsHeap.Value) (callback: JsHeap.Value) =
            groupBy items callback false

        and mapGroupBy (_receiver: JsHeap.Value) (items: JsHeap.Value) (callback: JsHeap.Value) =
            groupBy items callback true

        let rec constructIterator (thisArg: JsHeap.Value) =
            if JsHeap.hiddenGet thisArg JsHeap.HiddenSlot.constructNewTarget = iteratorCtor then
                iteratorConstructor thisArg
            else thisArg

        and iteratorConstructorGetter (_thisArg: JsHeap.Value) = iteratorCtor
        and iteratorTagGetter (_thisArg: JsHeap.Value) = JsHeap.stringLiteral "Iterator"

        and setInherited (receiver: JsHeap.Value) (key: JsHeap.Value) (value: JsHeap.Value) =
            if receiver = iteratorPrototype || not (isObjectLike receiver) then incompatibleReceiver ()
            else
                if usable (JsHeap.getOwnPropertyDescriptor receiver key) then
                    JsHeap.setByValue receiver key value |> ignore
                elif JsHeap.obj_integrity_level receiver <> 0L then
                    JsHeap.throwValue (typeError (JsHeap.stringLiteral "Iterator is not extensible")) |> ignore
                else
                    JsHeap.defineOwnDataByValue receiver key value |> ignore
                JsHeap.undefined()

        and iteratorConstructorSetter (receiver: JsHeap.Value) (value: JsHeap.Value) =
            setInherited receiver (JsHeap.stringLiteral "constructor") value

        and iteratorTagSetter (receiver: JsHeap.Value) (value: JsHeap.Value) =
            setInherited receiver (JsHeap.stringLiteral "@@3") value

        and iteratorFrom (_thisArg: JsHeap.Value) (value: JsHeap.Value) =
            let iterator = flattenable value true
            let next = JsHeap.getInvokingAccessors iterator (JsHeap.nameLiteral "next")
            let mutable proto = JsHeap.prototypeOf iterator
            while isObjectLike proto && proto <> iteratorPrototype do
                proto <- JsHeap.prototypeOf proto
            if proto = iteratorPrototype then iterator
            else
                let wrapper = JsHeap.newObjectWithPrototype wrapperPrototype
                JsHeap.hiddenSet wrapper JsHeap.HiddenSlot.iteratorKind (JsHeap.int Helper.wrapper) |> ignore
                JsHeap.hiddenSet wrapper Layout.hiddenIterIterator iterator |> ignore
                JsHeap.hiddenSet wrapper Layout.hiddenIterNext next |> ignore
                wrapper

        and wrapperNext (thisArg: JsHeap.Value) =
            if builtinIteratorKind thisArg <> Helper.wrapper then incompatibleReceiver ()
            else
                JsHeap.call0
                    (JsHeap.hiddenGet thisArg Layout.hiddenIterNext)
                    (JsHeap.hiddenGet thisArg Layout.hiddenIterIterator)

        and wrapperReturn (thisArg: JsHeap.Value) =
            if builtinIteratorKind thisArg <> Helper.wrapper then incompatibleReceiver ()
            else
                let iterator = JsHeap.hiddenGet thisArg Layout.hiddenIterIterator
                let fn = JsHeap.getInvokingAccessors iterator (JsHeap.nameLiteral "return")
                if usable fn then JsHeap.call0 fn iterator
                else iteratorResult (doneSentinel ())

        // `iteratorSource` is the suspended state, true while executing, and
        // undefined forever after completion. No page value can forge the brand.
        and resumeHelper (helper: JsHeap.Value) (returning: bool) =
            let kind = builtinIteratorKind helper
            if kind <> Helper.helper && kind <> Helper.freshHelper then incompatibleReceiver ()
            else
                let state = JsHeap.hiddenGet helper JsHeap.HiddenSlot.iteratorSource
                if state = JsHeap.bool true then
                    JsHeap.throwValue (typeError (JsHeap.stringLiteral "Iterator helper is already running"))
                elif isUndefinedOrNull state then iteratorResult (doneSentinel ())
                else
                    // A return before the first yield completes the helper
                    // *before* closing. At a yield, close runs while executing.
                    let closingStart = returning && kind = Helper.freshHelper
                    JsHeap.hiddenSet helper JsHeap.HiddenSlot.iteratorSource
                        (if closingStart then JsHeap.undefined() else JsHeap.bool true) |> ignore
                    // The state is the receiver. No arguments array per step.
                    let fn = if returning then closeFn else resumeFn
                    let result = JsHeap.callProtected fn state (JsHeap.undefined())
                    if JsHeap.hasException() then
                        let error = JsHeap.takeException()
                        closeHelperState state false
                        JsHeap.hiddenSet helper JsHeap.HiddenSlot.iteratorSource (JsHeap.undefined()) |> ignore
                        JsHeap.throwValue error
                    else
                        let saved = if result = doneSentinel () then JsHeap.undefined() else state
                        if kind = Helper.freshHelper && result <> doneSentinel () then
                            JsHeap.hiddenSet helper JsHeap.HiddenSlot.iteratorKind (JsHeap.int Helper.helper) |> ignore
                        JsHeap.hiddenSet helper JsHeap.HiddenSlot.iteratorSource saved |> ignore
                        iteratorResult result

        and helperNext (thisArg: JsHeap.Value) = resumeHelper thisArg false
        and helperReturn (thisArg: JsHeap.Value) = resumeHelper thisArg true

        and helperState (op: int64) (outer: JsHeap.Value) (argument: JsHeap.Value) (counter: JsHeap.Value) (inner: JsHeap.Value) =
            let state = JsHeap.newArray 5L
            JsHeap.arraySet state Helper.operation (JsHeap.int op) |> ignore
            JsHeap.arraySet state Helper.outer outer |> ignore
            JsHeap.arraySet state Helper.argument argument |> ignore
            JsHeap.arraySet state Helper.counter counter |> ignore
            JsHeap.arraySet state Helper.inner inner |> ignore
            state

        and suspendHelper (state: JsHeap.Value) =
            let helper = JsHeap.newObjectWithPrototype helperPrototype
            JsHeap.hiddenSet helper JsHeap.HiddenSlot.iteratorKind (JsHeap.int Helper.freshHelper) |> ignore
            JsHeap.hiddenSet helper JsHeap.HiddenSlot.iteratorSource state |> ignore
            helper

        and newHelper (iterator: JsHeap.Value) (op: int64) (argument: JsHeap.Value) =
            suspendHelper (helperState op (directRecord iterator) argument (JsHeap.int 0L) (JsHeap.undefined()))

        and iteratorConcat (_thisArg: JsHeap.Value) =
            let args = JsArgs.current()
            let count = JsArgs.count args
            let pairs = JsHeap.newArray (count * 2L)
            let mutable i = 0L
            while i < count do
                let item = JsArgs.at args i
                if not (isObjectLike item) then throwNotIterable () |> ignore
                let method = requireIteratorMethod item
                JsHeap.arraySet pairs (i * 2L) item |> ignore
                JsHeap.arraySet pairs (i * 2L + 1L) method |> ignore
                i <- i + 1L
            suspendHelper (helperState Composite.concat (JsHeap.undefined()) pairs (JsHeap.int 0L) (JsHeap.undefined()))

        and zipHelper (iterables: JsHeap.Value) (options: JsHeap.Value) (keyed: bool) =
            if not (isObjectLike iterables) then throwNotIterable () |> ignore
            if options <> JsHeap.undefined() && not (isObjectLike options) then
                JsHeap.throwValue (typeError (JsHeap.stringLiteral "Iterator options must be an object")) |> ignore
            let mode =
                if options = JsHeap.undefined() then JsHeap.undefined()
                else JsHeap.getInvokingAccessors options (JsHeap.nameLiteral "mode")
            let op =
                if mode = JsHeap.undefined() || JsHeap.strictEquals mode (JsHeap.stringLiteral "shortest") = JsHeap.bool true then Composite.shortest
                elif JsHeap.strictEquals mode (JsHeap.stringLiteral "longest") = JsHeap.bool true then Composite.longest
                elif JsHeap.strictEquals mode (JsHeap.stringLiteral "strict") = JsHeap.bool true then Composite.strict
                else
                    JsHeap.throwValue (typeError (JsHeap.stringLiteral "Invalid zip mode")) |> ignore
                    0L
            let padding =
                if op = Composite.longest then JsHeap.getInvokingAccessors options (JsHeap.nameLiteral "padding")
                else JsHeap.undefined()
            if padding <> JsHeap.undefined() && not (isObjectLike padding) then
                JsHeap.throwValue (typeError (JsHeap.stringLiteral "Iterator padding must be an object")) |> ignore

            let keys = if keyed then JsHeap.call1 ownKeysFn (JsHeap.undefined()) iterables else JsHeap.undefined()
            let source = if keyed then iterables else openRecord iterables (requireIteratorMethod iterables)
            let records = JsHeap.newArray 0L
            let state = helperState op records keys source padding
            JsHeap.callProtected prepareZipFn state (JsHeap.undefined()) |> ignore
            if JsHeap.hasException() then
                let error = JsHeap.takeException()
                closeZip records false
                // A failed input step already marked its record done; a
                // failing GetIteratorFlattenable leaves the input open.
                if not keyed then closeRecord source false |> ignore
                JsHeap.throwValue error
            else suspendHelper state

        and iteratorZip (_thisArg: JsHeap.Value) (iterables: JsHeap.Value) (options: JsHeap.Value) =
            zipHelper iterables options false

        and iteratorZipKeyed (_thisArg: JsHeap.Value) (iterables: JsHeap.Value) (options: JsHeap.Value) =
            zipHelper iterables options true

        and iteratorMap (thisArg: JsHeap.Value) (callback: JsHeap.Value) =
            requireCallback thisArg callback
            newHelper thisArg Helper.map callback

        and iteratorFilter (thisArg: JsHeap.Value) (callback: JsHeap.Value) =
            requireCallback thisArg callback
            newHelper thisArg Helper.filter callback

        and iteratorFlatMap (thisArg: JsHeap.Value) (callback: JsHeap.Value) =
            requireCallback thisArg callback
            newHelper thisArg Helper.flatMap callback

        and rejectGroupArgument (iterator: JsHeap.Value) (error: JsHeap.Value) =
            closeAbruptly iterator
            JsHeap.throwValue error

        // No coercion. Even out of range, a fractional Number is a TypeError,
        // whereas every finite Number of magnitude >= 2^52 is integral.
        and requireGroupSize (iterator: JsHeap.Value) (size: JsHeap.Value) =
            requireIterator iterator
            if not (JsHeap.isSmi size && JsHeap.intValue size > 0L) then
                let numeric = JsHeap.kind size = JsHeap.ValueKind.number
                let bits = if numeric then JsHeap.float64Bits size else 0L
                let magnitude = bits &&& 9223372036854775807L
                if not numeric || magnitude >= 9218868437227405312L
                   || ((magnitude >>> 52) < 1075L && Float.fromInt (Float.toInt magnitude) <> magnitude) then
                    rejectGroupArgument iterator (typeError (JsHeap.stringLiteral "Expected integral group size")) |> ignore
                elif bits <= 0L || bits > Float.fromInt 4294967295L then
                    rejectGroupArgument iterator
                        (JsHeap.call1 rangeErrorCtor (JsHeap.undefined()) (JsHeap.stringLiteral "Invalid group size")) |> ignore

        and iteratorChunks (thisArg: JsHeap.Value) (size: JsHeap.Value) =
            requireGroupSize thisArg size
            newHelper thisArg Helper.chunks size

        and iteratorWindows (thisArg: JsHeap.Value) (size: JsHeap.Value) (undersized: JsHeap.Value) =
            requireGroupSize thisArg size
            if undersized = JsHeap.undefined() || JsHeap.strictEquals undersized (JsHeap.stringLiteral "only-full") = JsHeap.bool true then
                newHelper thisArg Helper.windows size
            elif JsHeap.strictEquals undersized (JsHeap.stringLiteral "allow-partial") = JsHeap.bool true then
                newHelper thisArg Helper.partialWindows size
            else
                rejectGroupArgument thisArg (typeError (JsHeap.stringLiteral "Invalid undersized window option"))

        // ToNumber after ToPrimitive(number), then truncate toward zero. A
        // negative Smi is the internal sentinel for an unbounded limit.
        and convertLimit (_thisArg: JsHeap.Value) (value: JsHeap.Value) =
            let primitive = JsHeap.coerce_toPrimitive value 1L
            let kind = JsHeap.kind primitive
            if kind = JsHeap.ValueKind.bigint || kind = JsHeap.ValueKind.other then
                JsHeap.throwValue (typeError (JsHeap.stringLiteral "Cannot convert iterator limit to number"))
            else
                let bits = JsHeap.float64Bits primitive
                let exponent = (bits &&& 9218868437227405312L) >>> 52
                if bits = 9218868437227405312L then JsHeap.int (-1L)
                elif exponent >= 1076L || (bits < 0L && exponent >= 1023L) then
                    JsHeap.throwValue (JsHeap.call1 rangeErrorCtor (JsHeap.undefined()) (JsHeap.stringLiteral "Invalid iterator limit"))
                else indexValue (Float.toInt bits)

        and stringify (_thisArg: JsHeap.Value) (value: JsHeap.Value) =
            JsHeap.toString value

        let stringifyFn = JsHeap.functionValue stringify (JsHeap.nameLiteral "iteratorStringify")
        let convertLimitFn = JsHeap.functionValue convertLimit (JsHeap.nameLiteral "iteratorLimit")

        // Conversion errors close the iterator; failures retrieving or invoking
        // next do not. Convert each element before requesting the next one.
        let rec joinString (iterator: JsHeap.Value) (value: JsHeap.Value) =
            if isString value then value
            else
                let text = JsHeap.call1Protected stringifyFn (JsHeap.undefined()) value
                if JsHeap.hasException() then
                    let error = JsHeap.takeException()
                    closeAbruptly iterator
                    JsHeap.throwValue error
                else text

        and iteratorJoin (iterator: JsHeap.Value) (separator: JsHeap.Value) =
            requireIterator iterator
            let sep = if separator = JsHeap.undefined() then JsHeap.stringLiteral "," else joinString iterator separator
            let record = directRecord iterator
            let parts = JsHeap.newArray 0L
            let mutable value = stepRecord record
            while value <> doneSentinel () do
                let text = if usable value then joinString iterator value else JsHeap.stringLiteral ""
                JsHeap.arrayPush parts text |> ignore
                value <- stepRecord record
            JsHeap.arrayJoinFast parts sep

        // Unlike drop, includes accepts only an integral Number or +Infinity,
        // never coerces skippedElements, and validates it before looking up next.
        and skipCount (iterator: JsHeap.Value) (skip: JsHeap.Value) =
            if skip = JsHeap.undefined() then 0L
            elif JsHeap.isSmi skip && JsHeap.intValue skip >= 0L then JsHeap.intValue skip
            else
                let numeric = JsHeap.kind skip = JsHeap.ValueKind.number
                let bits = if numeric then JsHeap.float64Bits skip else 0L
                let magnitude = bits &&& 9223372036854775807L
                let infinity = 9218868437227405312L
                let large = (magnitude >>> 52) >= 1076L
                if not numeric || magnitude > infinity
                   || (not large && Float.fromInt (Float.toInt magnitude) <> magnitude) then
                    closeAbruptly iterator
                    JsHeap.throwValue (typeError (JsHeap.stringLiteral "Expected integral skip count")) |> ignore
                    0L
                elif bits = infinity then -1L
                elif large || (bits < 0L && magnitude <> 0L) then
                    closeAbruptly iterator
                    JsHeap.throwValue (JsHeap.call1 rangeErrorCtor (JsHeap.undefined()) (JsHeap.stringLiteral "Invalid skip count")) |> ignore
                    0L
                else Float.toInt magnitude

        and iteratorIncludes (iterator: JsHeap.Value) (search: JsHeap.Value) (skip: JsHeap.Value) =
            requireIterator iterator
            let mutable remaining = skipCount iterator skip
            let record = directRecord iterator
            let mutable found = false
            let mutable running = true
            while running do
                let value = stepRecord record
                if value = doneSentinel () then running <- false
                elif remaining > 0L then remaining <- remaining - 1L
                elif remaining = 0L && (JsHeap.strictEquals value search = JsHeap.bool true
                                      || JsHeap.sameValue value search = JsHeap.bool true) then
                    closeRecord record true |> ignore
                    found <- true
                    running <- false
            JsHeap.bool found

        let rec limitHelper (iterator: JsHeap.Value) (op: int64) (limit: JsHeap.Value) =
            requireIterator iterator
            let count =
                if JsHeap.isSmi limit && JsHeap.intValue limit >= 0L then limit
                else
                    let converted = JsHeap.call1Protected convertLimitFn (JsHeap.undefined()) limit
                    if JsHeap.hasException() then
                        let error = JsHeap.takeException()
                        closeAbruptly iterator
                        JsHeap.throwValue error
                    else converted
            newHelper iterator op count

        and iteratorTake (thisArg: JsHeap.Value) (limit: JsHeap.Value) =
            limitHelper thisArg Helper.take limit

        and iteratorDrop (thisArg: JsHeap.Value) (limit: JsHeap.Value) =
            limitHelper thisArg Helper.drop limit

        JsObjectDef.ofValue<IteratorBrand> wrapperPrototype
        |> JsObjectDef.defineMethod (JsHeap.nameLiteral "next") wrapperNext
        |> JsObjectDef.defineMethod (JsHeap.nameLiteral "return") wrapperReturn
        |> ignore
        JsObjectDef.ofValue<IteratorBrand> helperPrototype
        |> JsObjectDef.defineMethod (JsHeap.nameLiteral "next") helperNext
        |> JsObjectDef.defineMethod (JsHeap.nameLiteral "return") helperReturn
        |> JsObjectDef.defineProperty (JsHeap.nameLiteral "@@3") (JsHeap.stringLiteral "Iterator Helper") false false true
        |> ignore
        JsObjectDef.ofValue<IteratorBrand> iteratorPrototype
        |> JsObjectDef.defineAccessor (JsHeap.nameLiteral "constructor")
            (JsHeap.functionValue iteratorConstructorGetter (JsHeap.nameLiteral "get constructor"))
            (JsHeap.functionValue iteratorConstructorSetter (JsHeap.nameLiteral "set constructor")) false true
        |> JsObjectDef.defineAccessor (JsHeap.nameLiteral "@@3")
            (JsHeap.functionValue iteratorTagGetter (JsHeap.nameLiteral "get [Symbol.toStringTag]"))
            (JsHeap.functionValue iteratorTagSetter (JsHeap.nameLiteral "set [Symbol.toStringTag]")) false true
        |> JsObjectDef.defineMethod (JsHeap.nameLiteral "chunks") iteratorChunks
        |> JsObjectDef.defineMethod (JsHeap.nameLiteral "drop") iteratorDrop
        |> JsObjectDef.defineMethod (JsHeap.nameLiteral "every") iteratorEvery
        |> JsObjectDef.defineMethod (JsHeap.nameLiteral "filter") iteratorFilter
        |> JsObjectDef.defineMethod (JsHeap.nameLiteral "find") iteratorFind
        |> JsObjectDef.defineMethod (JsHeap.nameLiteral "flatMap") iteratorFlatMap
        |> JsObjectDef.defineMethod (JsHeap.nameLiteral "forEach") iteratorForEach
        |> JsObjectDef.defineMethod (JsHeap.nameLiteral "includes") iteratorIncludes
        |> JsObjectDef.defineMethod (JsHeap.nameLiteral "join") iteratorJoin
        |> JsObjectDef.defineMethod (JsHeap.nameLiteral "map") iteratorMap
        |> JsObjectDef.defineMethod (JsHeap.nameLiteral "reduce") iteratorReduce
        |> JsObjectDef.defineMethod (JsHeap.nameLiteral "some") iteratorSome
        |> JsObjectDef.defineMethod (JsHeap.nameLiteral "take") iteratorTake
        |> JsObjectDef.defineMethod (JsHeap.nameLiteral "toArray") iteratorToArray
        |> JsObjectDef.defineMethod (JsHeap.nameLiteral "windows") iteratorWindows
        |> ignore
        JsHeap.hiddenSet iteratorCtor JsHeap.HiddenSlot.constructImplementation
            (JsHeap.functionValue constructIterator (JsHeap.nameLiteral "Iterator")) |> ignore
        JsObjectDef.ofValue<IteratorBrand> iteratorCtor
        |> JsObjectDef.defineFrozen (JsHeap.nameLiteral "prototype") iteratorPrototype
        |> JsObjectDef.defineMethod (JsHeap.nameLiteral "concat") iteratorConcat
        |> JsObjectDef.defineMethod (JsHeap.nameLiteral "from") iteratorFrom
        |> JsObjectDef.defineMethod (JsHeap.nameLiteral "zip") iteratorZip
        |> JsObjectDef.defineMethod (JsHeap.nameLiteral "zipKeyed") iteratorZipKeyed
        |> ignore
        JsHeap.defineOwnDataWithFlags (JsHeap.globalThis()) (JsHeap.stringLiteral "Iterator") iteratorCtor 5L |> ignore
        JsHeap.setGlobal (JsHeap.nameLiteral "Iterator") iteratorCtor |> ignore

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
        JsHeap.defineOwnDataWithFlags objectCtor (JsHeap.stringLiteral "groupBy")
            (JsHeap.functionValue objectGroupBy (JsHeap.nameLiteral "Object.groupBy")) 5L |> ignore
        JsHeap.defineOwnDataWithFlags mapCtor (JsHeap.stringLiteral "groupBy")
            (JsHeap.functionValue mapGroupBy (JsHeap.nameLiteral "Map.groupBy")) 5L |> ignore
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
