/// GC-mode QuoteLang helper for lowered `for...of`.
///
/// The parser currently lowers `for...of` into a helper call that materializes
/// the iterable as an array-like value. This module keeps that helper on the
/// JIT side: iterator lookup, `next()` calls, and result materialization all use
/// opaque JsHeap operations.
module Js.QuoteLang.ForOfRuntime

open Microsoft.FSharp.Quotations
module JsHeap = Js.QuoteLang.JsHeap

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

        and define (obj: JsHeap.Value) (name: JsHeap.Name) (value: JsHeap.Value) =
            JsHeap.set obj name value |> ignore
            JsHeap.defineOwnData obj name value |> ignore
            value

        and publish (name: JsHeap.Name) (value: JsHeap.Value) =
            let globalObj = JsHeap.globalThis()
            JsHeap.setGlobal name value |> ignore
            define globalObj name value |> ignore
            value

        publish
            (JsHeap.nameLiteral "forOfIter")
            (JsHeap.functionValue forOfIter (JsHeap.nameLiteral "forOfIter"))
    @>
