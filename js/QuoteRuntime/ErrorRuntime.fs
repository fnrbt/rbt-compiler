/// GC-mode QuoteLang Error constructors.
///
/// Error objects are ordinary heap objects built on the JIT side. Managed code
/// does not allocate the object, set JS-visible properties, or interpret the
/// thrown value representation.
module Js.QuoteLang.ErrorRuntime

open Microsoft.FSharp.Quotations
module JsClass = Js.QuoteLang.JsClass
module JsHeap = Js.QuoteLang.JsHeap
module Layout = Js.QuoteLang.CoroutineLayout

type ErrorBrand = ErrorBrand
type TypeErrorBrand = TypeErrorBrand
type RangeErrorBrand = RangeErrorBrand
type SyntaxErrorBrand = SyntaxErrorBrand
type ReferenceErrorBrand = ReferenceErrorBrand
type URIErrorBrand = URIErrorBrand
type EvalErrorBrand = EvalErrorBrand

/// The constructor and engine-created errors share [[ErrorData]] and the
/// same non-enumerable properties. Coercing the message can invoke page code;
/// use its result for the stack too, without a second conversion.
let internal initErrorQuotation = <@ fun (target: JsHeap.Value) (name: JsHeap.Value) (message: JsHeap.Value) ->
    JsHeap.hiddenSet target JsHeap.HiddenSlot.errorData (JsHeap.int 1L) |> ignore
    let text = if message = JsHeap.undefined() then JsHeap.stringLiteral "" else JsHeap.toString message
    if message <> JsHeap.undefined() then
        JsHeap.defineOwnDataWithFlags target (JsHeap.stringLiteral "message") text 5L |> ignore
    let heading =
        if JsHeap.stringLength name = 0L then text
        elif JsHeap.stringLength text = 0L then name
        else JsHeap.concat (JsHeap.concat name (JsHeap.stringLiteral ": ")) text
    let stack = JsHeap.concat heading (JsHeap.captureStackFrames())
    JsHeap.defineOwnDataWithFlags target (JsHeap.stringLiteral "stack") stack 5L |> ignore
    target @>

let errorGlobalsQuotation : Expr<JsHeap.Value> =
    <@
        let rec usable (value: JsHeap.Value) =
            not (isUndefinedOrNull value)

        and isUndefinedOrNull (value: JsHeap.Value) =
            let kind = JsHeap.kind value
            kind = JsHeap.ValueKind.undefined || kind = JsHeap.ValueKind.null_

        and isObjectLike (value: JsHeap.Value) =
            let kind = JsHeap.kind value
            kind = JsHeap.ValueKind.object || kind = JsHeap.ValueKind.array || kind = JsHeap.ValueKind.function_
            || (kind = JsHeap.ValueKind.other && JsHeap.isRegex value = JsHeap.bool true)

        and define (obj: JsHeap.Value) (name: JsHeap.Name) (value: JsHeap.Value) =
            JsHeap.set obj name value |> ignore
            JsHeap.defineOwnData obj name value |> ignore
            value

        and publish (name: JsHeap.Name) (value: JsHeap.Value) =
            let globalObj = JsHeap.globalThis()
            JsHeap.setGlobal name value |> ignore
            define globalObj name value |> ignore
            value

        and objectPrototype () =
            let objectCtor = JsHeap.get (JsHeap.globalThis()) (JsHeap.nameLiteral "Object")
            let proto = JsHeap.get objectCtor (JsHeap.nameLiteral "prototype")
            if usable proto then proto else JsHeap.null_()

        and prototypeFor (ctorName: JsHeap.Name) (fallback: JsHeap.Value) =
            let ctor = JsHeap.get (JsHeap.globalThis()) ctorName
            let proto = JsHeap.get ctor (JsHeap.nameLiteral "prototype")
            if usable proto then proto else fallback

        and initError (target: JsHeap.Value) (nameText: JsHeap.Value) (message: JsHeap.Value) =
            (%initErrorQuotation) target nameText message

        // The prebuilt ReferenceError the baseline tier throws for a missing global: it stores
        // the name in missingGlobalName before each throw, and message / stack read it, so the
        // error says which binding ("x is not defined") instead of "Unresolved binding".
        and referenceErrorMessage (thisArg: JsHeap.Value) =
            let missing = JsHeap.get thisArg (JsHeap.nameLiteral "missingGlobalName")
            if usable missing then JsHeap.concat (JsHeap.toString missing) (JsHeap.stringLiteral " is not defined")
            else JsHeap.stringLiteral "Unresolved binding"

        and referenceErrorStack (thisArg: JsHeap.Value) =
            JsHeap.concat
                (JsHeap.concat (JsHeap.stringLiteral "ReferenceError: ") (referenceErrorMessage thisArg))
                (JsHeap.engineErrorFrames())

        // Note: pre-built TypeErrorUndefinedValue / TypeErrorNullValue objects are cloned per throw by
        // initTypeErrorThrow with a materialized `stack` data property (no shared getter/singleton).

        // Every error prototype has its own `name` and `message` ("") (the spec's
        // %Error.prototype%.name and %NativeError.prototype%.name), so an error the engine
        // builds from a prototype alone (LangIntrinsicsRuntime.errorWithPrototype) has a
        // name. Writable and configurable, not enumerable (flags 5).
        and nameThePrototype (proto: JsHeap.Value) (name: JsHeap.Value) =
            JsHeap.defineOwnData proto (JsHeap.nameLiteral "name") name |> ignore
            JsHeap.setOwnPropertyFlagsByValue proto (JsHeap.stringLiteral "name") 5L |> ignore
            JsHeap.defineOwnData proto (JsHeap.nameLiteral "message") (JsHeap.stringLiteral "") |> ignore
            JsHeap.setOwnPropertyFlagsByValue proto (JsHeap.stringLiteral "message") 5L |> ignore
            proto

        and constructError (thisArg: JsHeap.Value) (ctorName: JsHeap.Name) (nameText: JsHeap.Value) (fallbackProto: JsHeap.Value) (message: JsHeap.Value) =
            let target =
                if isObjectLike thisArg then
                    thisArg
                else
                    JsHeap.newObjectWithPrototype (prototypeFor ctorName fallbackProto)
            initError target nameText message

        and errorToString (thisArg: JsHeap.Value) =
            // Get, not a raw slot read: name / message may be accessors (the prebuilt ReferenceError).
            let rawName = JsHeap.getInvokingAccessors thisArg (JsHeap.nameLiteral "name")
            let rawMessage = JsHeap.getInvokingAccessors thisArg (JsHeap.nameLiteral "message")
            let nameText =
                if rawName = JsHeap.undefined() then
                    JsHeap.stringLiteral "Error"
                else
                    JsHeap.toString rawName
            let message =
                if rawMessage = JsHeap.undefined() then
                    JsHeap.stringLiteral ""
                else
                    JsHeap.toString rawMessage
            if JsHeap.stringLength nameText = 0L then
                message
            elif JsHeap.stringLength message = 0L then
                nameText
            else
                JsHeap.concat (JsHeap.concat nameText (JsHeap.stringLiteral ": ")) message

        and isError (_this: JsHeap.Value) (value: JsHeap.Value) =
            // The brand is neither inherited nor forwarded by a proxy.
            JsHeap.bool (JsHeap.hiddenGet value JsHeap.HiddenSlot.errorData = JsHeap.int 1L)

        and errorConstructor (thisArg: JsHeap.Value) (message: JsHeap.Value) =
            constructError thisArg (JsHeap.nameLiteral "Error") (JsHeap.stringLiteral "Error") (objectPrototype()) message

        and typeErrorConstructor (thisArg: JsHeap.Value) (message: JsHeap.Value) =
            let baseProto = prototypeFor (JsHeap.nameLiteral "Error") (objectPrototype())
            constructError thisArg (JsHeap.nameLiteral "TypeError") (JsHeap.stringLiteral "TypeError") baseProto message

        and rangeErrorConstructor (thisArg: JsHeap.Value) (message: JsHeap.Value) =
            let baseProto = prototypeFor (JsHeap.nameLiteral "Error") (objectPrototype())
            constructError thisArg (JsHeap.nameLiteral "RangeError") (JsHeap.stringLiteral "RangeError") baseProto message

        and syntaxErrorConstructor (thisArg: JsHeap.Value) (message: JsHeap.Value) =
            let baseProto = prototypeFor (JsHeap.nameLiteral "Error") (objectPrototype())
            constructError thisArg (JsHeap.nameLiteral "SyntaxError") (JsHeap.stringLiteral "SyntaxError") baseProto message

        and referenceErrorConstructor (thisArg: JsHeap.Value) (message: JsHeap.Value) =
            let baseProto = prototypeFor (JsHeap.nameLiteral "Error") (objectPrototype())
            constructError thisArg (JsHeap.nameLiteral "ReferenceError") (JsHeap.stringLiteral "ReferenceError") baseProto message

        and uriErrorConstructor (thisArg: JsHeap.Value) (message: JsHeap.Value) =
            let baseProto = prototypeFor (JsHeap.nameLiteral "Error") (objectPrototype())
            constructError thisArg (JsHeap.nameLiteral "URIError") (JsHeap.stringLiteral "URIError") baseProto message

        and evalErrorConstructor (thisArg: JsHeap.Value) (message: JsHeap.Value) =
            let baseProto = prototypeFor (JsHeap.nameLiteral "Error") (objectPrototype())
            constructError thisArg (JsHeap.nameLiteral "EvalError") (JsHeap.stringLiteral "EvalError") baseProto message

        let errorClass =
            JsClass.defineNamedClass<ErrorBrand, _>
                (JsHeap.nameLiteral "Error")
                (JsHeap.nameLiteral "Error")
                errorConstructor
                (objectPrototype())
            |> JsClass.defineNamedStaticMethod
                (JsHeap.nameLiteral "isError")
                (JsHeap.nameLiteral "Error.isError")
                isError

        let errorPrototype =
            errorClass
            |> JsClass.classPrototype
            |> JsClass.defineNamedMethod
                (JsHeap.nameLiteral "toString")
                (JsHeap.nameLiteral "Error.prototype.toString")
                errorToString
            |> JsClass.prototypeValue

        let errorCtor = JsClass.classConstructor errorClass
        publish (JsHeap.nameLiteral "Error") errorCtor |> ignore

        let aggregatePrototype = JsHeap.newObjectWithPrototype errorPrototype
        let initAggregate (target: JsHeap.Value) (errors: JsHeap.Value) (message: JsHeap.Value) (options: JsHeap.Value) =
            initError target (JsHeap.stringLiteral "AggregateError") message |> ignore
            if isObjectLike options && JsHeap.hasByValue options (JsHeap.stringLiteral "cause") = JsHeap.bool true then
                let cause = JsHeap.getInvokingAccessors options (JsHeap.nameLiteral "cause")
                JsHeap.defineOwnDataWithFlags target (JsHeap.stringLiteral "cause") cause 5L |> ignore
            // IterableToList, not Array.from: no array-like fallback. Read the
            // intrinsic at call time since the iteration runtime installs later.
            let append = JsHeap.runtimeContextGet Layout.ContextSlot.spreadAppend
            let values = JsHeap.call2 append (JsHeap.undefined()) (JsHeap.newArray 0L) errors
            JsHeap.defineOwnDataWithFlags target (JsHeap.stringLiteral "errors") values 5L |> ignore
            target
        let aggregateCall (_this: JsHeap.Value) (errors: JsHeap.Value) (message: JsHeap.Value) (options: JsHeap.Value) =
            initAggregate (JsHeap.newObjectWithPrototype aggregatePrototype) errors message options
        let aggregateConstruct (target: JsHeap.Value) (errors: JsHeap.Value) (message: JsHeap.Value) (options: JsHeap.Value) =
            initAggregate target errors message options
        let aggregate = JsHeap.constructorValue aggregateCall (JsHeap.nameLiteral "AggregateError")
        JsHeap.hiddenSet aggregate JsHeap.HiddenSlot.constructImplementation
            (JsHeap.functionValue aggregateConstruct (JsHeap.nameLiteral "AggregateError")) |> ignore
        JsHeap.hiddenSet aggregate JsHeap.HiddenSlot.constructDefaultPrototype aggregatePrototype |> ignore
        JsHeap.setPrototype aggregate errorCtor |> ignore
        JsHeap.defineOwnDataWithFlags aggregate (JsHeap.stringLiteral "prototype") aggregatePrototype 0L |> ignore
        JsHeap.defineOwnDataWithFlags aggregatePrototype (JsHeap.stringLiteral "constructor") aggregate 5L |> ignore
        nameThePrototype aggregatePrototype (JsHeap.stringLiteral "AggregateError") |> ignore
        JsHeap.defineOwnDataWithFlags (JsHeap.globalThis()) (JsHeap.stringLiteral "AggregateError") aggregate 5L |> ignore
        JsHeap.setGlobal (JsHeap.nameLiteral "AggregateError") aggregate |> ignore

        // ES §20.5.6.2: The [[Prototype]] internal slot of each NativeError
        // constructor is %Error% (and NativeError.prototype.[[Prototype]] is
        // %Error.prototype%, set via defineNamedClass's basePrototype argument).
        let typeErrorClass =
            JsClass.defineNamedClass<TypeErrorBrand, _>
                (JsHeap.nameLiteral "TypeError")
                (JsHeap.nameLiteral "TypeError")
                typeErrorConstructor
                errorPrototype
        JsHeap.setPrototype (JsClass.classConstructor typeErrorClass) errorCtor |> ignore
        publish (JsHeap.nameLiteral "TypeError") (JsClass.classConstructor typeErrorClass) |> ignore

        let rangeErrorClass =
            JsClass.defineNamedClass<RangeErrorBrand, _>
                (JsHeap.nameLiteral "RangeError")
                (JsHeap.nameLiteral "RangeError")
                rangeErrorConstructor
                errorPrototype
        JsHeap.setPrototype (JsClass.classConstructor rangeErrorClass) errorCtor |> ignore
        publish (JsHeap.nameLiteral "RangeError") (JsClass.classConstructor rangeErrorClass) |> ignore

        let syntaxErrorClass =
            JsClass.defineNamedClass<SyntaxErrorBrand, _>
                (JsHeap.nameLiteral "SyntaxError")
                (JsHeap.nameLiteral "SyntaxError")
                syntaxErrorConstructor
                errorPrototype
        JsHeap.setPrototype (JsClass.classConstructor syntaxErrorClass) errorCtor |> ignore
        publish (JsHeap.nameLiteral "SyntaxError") (JsClass.classConstructor syntaxErrorClass) |> ignore

        let referenceErrorClass =
            JsClass.defineNamedClass<ReferenceErrorBrand, _>
                (JsHeap.nameLiteral "ReferenceError")
                (JsHeap.nameLiteral "ReferenceError")
                referenceErrorConstructor
                errorPrototype
        JsHeap.setPrototype (JsClass.classConstructor referenceErrorClass) errorCtor |> ignore
        publish (JsHeap.nameLiteral "ReferenceError") (JsClass.classConstructor referenceErrorClass) |> ignore

        let uriErrorClass =
            JsClass.defineNamedClass<URIErrorBrand, _>
                (JsHeap.nameLiteral "URIError")
                (JsHeap.nameLiteral "URIError")
                uriErrorConstructor
                errorPrototype
        JsHeap.setPrototype (JsClass.classConstructor uriErrorClass) errorCtor |> ignore
        publish (JsHeap.nameLiteral "URIError") (JsClass.classConstructor uriErrorClass) |> ignore

        let evalErrorClass =
            JsClass.defineNamedClass<EvalErrorBrand, _>
                (JsHeap.nameLiteral "EvalError")
                (JsHeap.nameLiteral "EvalError")
                evalErrorConstructor
                errorPrototype
        JsHeap.setPrototype (JsClass.classConstructor evalErrorClass) errorCtor |> ignore
        publish (JsHeap.nameLiteral "EvalError") (JsClass.classConstructor evalErrorClass) |> ignore

        // Every error prototype has its own `name` and `message` ("") (the spec's
        // %Error.prototype%.name and %NativeError.prototype%.name), so an error the engine
        // builds from a prototype alone (LangIntrinsicsRuntime.errorWithPrototype) has a
        // name. Writable and configurable, not enumerable (flags 5).
        nameThePrototype (errorClass |> JsClass.classPrototype |> JsClass.prototypeValue) (JsHeap.stringLiteral "Error") |> ignore
        nameThePrototype (typeErrorClass |> JsClass.classPrototype |> JsClass.prototypeValue) (JsHeap.stringLiteral "TypeError") |> ignore
        nameThePrototype (rangeErrorClass |> JsClass.classPrototype |> JsClass.prototypeValue) (JsHeap.stringLiteral "RangeError") |> ignore
        nameThePrototype (syntaxErrorClass |> JsClass.classPrototype |> JsClass.prototypeValue) (JsHeap.stringLiteral "SyntaxError") |> ignore
        nameThePrototype (referenceErrorClass |> JsClass.classPrototype |> JsClass.prototypeValue) (JsHeap.stringLiteral "ReferenceError") |> ignore
        nameThePrototype (uriErrorClass |> JsClass.classPrototype |> JsClass.prototypeValue) (JsHeap.stringLiteral "URIError") |> ignore
        nameThePrototype (evalErrorClass |> JsClass.classPrototype |> JsClass.prototypeValue) (JsHeap.stringLiteral "EvalError") |> ignore

        let typeErrorPrototype =
            typeErrorClass
            |> JsClass.classPrototype
            |> JsClass.prototypeValue
        let referenceErrorPrototype =
            referenceErrorClass
            |> JsClass.classPrototype
            |> JsClass.prototypeValue
        let rangeErrorPrototype =
            rangeErrorClass
            |> JsClass.classPrototype
            |> JsClass.prototypeValue

        let typeErrorNullObj =
            JsHeap.newObjectWithPrototype typeErrorPrototype
            |> fun obj ->
                initError
                    obj
                    (JsHeap.stringLiteral "TypeError")
                    (JsHeap.stringLiteral "Cannot read properties of null")
        let typeErrorUndefinedObj =
            JsHeap.newObjectWithPrototype typeErrorPrototype
            |> fun obj ->
                initError
                    obj
                    (JsHeap.stringLiteral "TypeError")
                    (JsHeap.stringLiteral "Cannot read properties of undefined")
        let referenceErrorObj =
            JsHeap.newObjectWithPrototype referenceErrorPrototype
            |> fun obj ->
                initError
                    obj
                    (JsHeap.stringLiteral "ReferenceError")
                    (JsHeap.stringLiteral "Unresolved binding")
                |> fun obj ->
                    JsHeap.deleteOwn obj (JsHeap.nameLiteral "message") |> ignore
                    JsHeap.deleteOwn obj (JsHeap.nameLiteral "stack") |> ignore
                    JsObjectDef.ofValue<ErrorBrand> obj
                    |> JsObjectDef.defineGetter (JsHeap.nameLiteral "message")
                        (JsHeap.functionValue referenceErrorMessage (JsHeap.nameLiteral "ReferenceError.message.get")) false true
                    |> JsObjectDef.defineGetter (JsHeap.nameLiteral "stack")
                        (JsHeap.functionValue referenceErrorStack (JsHeap.nameLiteral "ReferenceError.stack.get")) false true
                    |> JsObjectDef.value
        // The pre-built RangeErrors of the no-argument throwers, in the order of
        // TypedPtr.PrebuiltRangeError (InvalidArrayLength, DataViewBounds,
        // InvalidStringLength, OutOfMemory, StackOverflow). The four added ones carry `name` (one shared
        // string) and `message`, no `stack`: the runtime initialization runs in a
        // no-collection scope that a 4 MB heap's nursery (tools/gc-small-heap-gate.sh)
        // only just holds.
        let rangeErrorName = JsHeap.stringLiteral "RangeError"
        let rangeErrorObj =
            JsHeap.newObjectWithPrototype rangeErrorPrototype
            |> fun obj -> initError obj rangeErrorName (JsHeap.stringLiteral "Invalid array length")
        let rangeErrorDataView = JsHeap.newObjectWithPrototype rangeErrorPrototype
        JsHeap.defineOwnData rangeErrorDataView (JsHeap.nameLiteral "name") rangeErrorName |> ignore
        JsHeap.defineOwnData rangeErrorDataView (JsHeap.nameLiteral "message")
            (JsHeap.stringLiteral "Offset is outside the bounds of the DataView") |> ignore
        let rangeErrorStringLength = JsHeap.newObjectWithPrototype rangeErrorPrototype
        JsHeap.defineOwnData rangeErrorStringLength (JsHeap.nameLiteral "name") rangeErrorName |> ignore
        JsHeap.defineOwnData rangeErrorStringLength (JsHeap.nameLiteral "message")
            (JsHeap.stringLiteral "Invalid string length") |> ignore
        let rangeErrorOutOfMemory = JsHeap.newObjectWithPrototype rangeErrorPrototype
        JsHeap.defineOwnData rangeErrorOutOfMemory (JsHeap.nameLiteral "name") rangeErrorName |> ignore
        JsHeap.defineOwnData rangeErrorOutOfMemory (JsHeap.nameLiteral "message")
            (JsHeap.stringLiteral "Out of memory") |> ignore
        let rangeErrorStackOverflow = JsHeap.newObjectWithPrototype rangeErrorPrototype
        JsHeap.defineOwnData rangeErrorStackOverflow (JsHeap.nameLiteral "name") rangeErrorName |> ignore
        JsHeap.defineOwnData rangeErrorStackOverflow (JsHeap.nameLiteral "message")
            (JsHeap.stringLiteral "Maximum call stack size exceeded") |> ignore
        let rangeErrors = JsHeap.newArray 5L
        JsHeap.arraySet rangeErrors 0L rangeErrorObj |> ignore
        JsHeap.arraySet rangeErrors 1L rangeErrorDataView |> ignore
        JsHeap.arraySet rangeErrors 2L rangeErrorStringLength |> ignore
        JsHeap.arraySet rangeErrors 3L rangeErrorOutOfMemory |> ignore
        JsHeap.arraySet rangeErrors 4L rangeErrorStackOverflow |> ignore

        publish (JsHeap.nameLiteral "typeErrorNullObj") typeErrorNullObj |> ignore
        publish (JsHeap.nameLiteral "typeErrorUndefinedObj") typeErrorUndefinedObj |> ignore
        publish (JsHeap.nameLiteral "referenceErrorObj") referenceErrorObj |> ignore
        publish (JsHeap.nameLiteral "rangeErrorObj") rangeErrorObj |> ignore
        JsHeap.publishErrorContext typeErrorNullObj typeErrorUndefinedObj rangeErrors
    @>
