/// GC-mode QuoteLang replacements for small core prototype methods that used
/// to be installed from source snippets or managed callbacks.
module Js.QuoteLang.CorePrototypeRuntime

open Microsoft.FSharp.Quotations
module JsHeap = Js.QuoteLang.JsHeap
module JsObjectDef = Js.QuoteLang.JsObjectDef

type CorePrototypeBrand = class end

let corePrototypeMethodsQuotation : Expr<JsHeap.Value> =
    <@
        let rec isUndefinedOrNull (value: JsHeap.Value) =
            let kind = JsHeap.kind value
            kind = JsHeap.ValueKind.undefined || kind = JsHeap.ValueKind.null_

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

        /// Object.prototype.toString: an object whose @@toStringTag (own or
        /// inherited) is a string reports that; everything else its built-in tag.
        and objectToString (thisArg: JsHeap.Value) =
            // (ValueKind.other: a symbol, whose tag comes from Symbol.prototype.)
            // An Arguments object (an array marked by makeArguments) reports "Arguments".
            let isArguments =
                JsHeap.kind thisArg = JsHeap.ValueKind.array
                && JsHeap.hiddenGet thisArg JsHeap.HiddenSlot.argumentsObject = JsHeap.int 1L
            if isArguments then
                let tag = JsHeap.getInvokingAccessors thisArg (JsHeap.nameLiteral "@@3")
                if JsHeap.kind tag = JsHeap.ValueKind.string then
                    JsHeap.concat (JsHeap.concat (JsHeap.stringLiteral "[object ") tag) (JsHeap.stringLiteral "]")
                else JsHeap.stringLiteral "[object Arguments]"
            elif JsHeap.kind thisArg = JsHeap.ValueKind.object || JsHeap.kind thisArg = JsHeap.ValueKind.other then
                let tag = JsHeap.getInvokingAccessors thisArg (JsHeap.nameLiteral "@@3")
                if JsHeap.kind tag = JsHeap.ValueKind.string then
                    JsHeap.concat
                        (JsHeap.concat (JsHeap.stringLiteral "[object ") tag)
                        (JsHeap.stringLiteral "]")
                elif not (isUndefinedOrNull (JsHeap.proxyTarget thisArg)) then
                    let mutable target = thisArg
                    let mutable next = JsHeap.proxyTarget target
                    let mutable steps = 0L
                    while not (isUndefinedOrNull next) && steps < 1024L do
                        target <- next
                        next <- JsHeap.proxyTarget target
                        steps <- steps + 1L
                    if JsHeap.kind target = JsHeap.ValueKind.array
                       && JsHeap.hiddenGet target JsHeap.HiddenSlot.argumentsObject <> JsHeap.int 1L then
                        JsHeap.stringLiteral "[object Array]"
                    elif JsHeap.kind target = JsHeap.ValueKind.function_ then
                        JsHeap.stringLiteral "[object Function]"
                    else
                        JsHeap.objectToStringTag thisArg
                else
                    JsHeap.objectToStringTag thisArg
            else
                JsHeap.objectToStringTag thisArg

        /// Object.prototype.propertyIsEnumerable: an own property whose descriptor says so.
        and objectPropertyIsEnumerable (thisArg: JsHeap.Value) (key: JsHeap.Value) =
            if isUndefinedOrNull thisArg then
                JsHeap.bool false
            else
                let descriptor = JsHeap.getOwnPropertyDescriptor thisArg key
                if isUndefinedOrNull descriptor then
                    JsHeap.bool false
                else
                    JsHeap.bool (truthy (JsHeap.get descriptor (JsHeap.nameLiteral "enumerable")))

        /// Object.prototype.isPrototypeOf: `this` is on the prototype chain of `value`.
        and objectIsPrototypeOf (thisArg: JsHeap.Value) (value: JsHeap.Value) =
            let kind = JsHeap.kind value
            if kind = JsHeap.ValueKind.undefined || kind = JsHeap.ValueKind.null_
               || kind = JsHeap.ValueKind.false_ || kind = JsHeap.ValueKind.true_
               || kind = JsHeap.ValueKind.number || kind = JsHeap.ValueKind.string then
                JsHeap.bool false
            else
                let mutable proto = JsHeap.prototypeOf value
                let mutable found = false
                let mutable steps = 0L
                while not found && not (isUndefinedOrNull proto) && steps < 100000L do
                    if JsHeap.strictEquals proto thisArg = JsHeap.bool true then
                        found <- true
                    else
                        proto <- JsHeap.prototypeOf proto
                        steps <- steps + 1L
                JsHeap.bool found

        /// Object.prototype.valueOf: ToObject(this).
        and objectValueOf (thisArg: JsHeap.Value) =
            let globalObj = JsHeap.globalThis()
            let args = JsHeap.newArray 0L
            if isUndefinedOrNull thisArg then
                JsHeap.arrayPush args (JsHeap.stringLiteral "Object.prototype.valueOf called on null or undefined") |> ignore
                let typeError = JsHeap.get globalObj (JsHeap.nameLiteral "TypeError")
                JsHeap.throwValue (JsHeap.call typeError (JsHeap.undefined()) args)
            else
                let kind = JsHeap.kind thisArg
                if kind = JsHeap.ValueKind.object || kind = JsHeap.ValueKind.array
                   || kind = JsHeap.ValueKind.function_ then
                    thisArg
                else
                    JsHeap.arrayPush args thisArg |> ignore
                    JsHeap.call (JsHeap.get globalObj (JsHeap.nameLiteral "Object")) (JsHeap.undefined()) args

        /// Object.prototype.toLocaleString: this.toString().
        and objectToLocaleString (thisArg: JsHeap.Value) =
            let toStringFn = JsHeap.getInvokingAccessors thisArg (JsHeap.nameLiteral "toString")
            JsHeap.call toStringFn thisArg (JsHeap.newArray 0L)

        /// thisBooleanValue: a boolean, or a Boolean wrapper's [[BooleanData]].
        and thisBoolean (thisArg: JsHeap.Value) =
            let kind = JsHeap.kind thisArg
            if kind = JsHeap.ValueKind.true_ || kind = JsHeap.ValueKind.false_ then thisArg
            else
                let stored =
                    if kind = JsHeap.ValueKind.object then JsHeap.hiddenGet thisArg JsHeap.HiddenSlot.primitiveValue
                    else JsHeap.undefined()
                let storedKind = JsHeap.kind stored
                if storedKind = JsHeap.ValueKind.true_ || storedKind = JsHeap.ValueKind.false_ then stored
                else
                    let typeError = JsHeap.get (JsHeap.globalThis()) (JsHeap.nameLiteral "TypeError")
                    JsHeap.throwValue
                        (JsHeap.call1 typeError (JsHeap.undefined())
                            (JsHeap.stringLiteral "Boolean.prototype method requires that 'this' be a Boolean"))

        and booleanToString (thisArg: JsHeap.Value) =
            if thisBoolean thisArg = JsHeap.bool true then
                JsHeap.stringLiteral "true"
            else
                JsHeap.stringLiteral "false"

        and booleanValueOf (thisArg: JsHeap.Value) =
            thisBoolean thisArg

        /// Boolean(x) is ToBoolean(x); `new Boolean(x)` makes the receiver `new` created with
        /// Boolean.prototype a wrapper holding it.
        and booleanConstructor (thisArg: JsHeap.Value) (value: JsHeap.Value) =
            let result =
                if JsHeap.kind value = JsHeap.ValueKind.bigint then JsHeap.bool (JsHeap.bi_float_bits value <> 0L)
                else JsHeap.bool (truthy value)
            if JsHeap.kind thisArg = JsHeap.ValueKind.object
               && JsHeap.prototypeOf thisArg = JsHeap.get (JsHeap.get (JsHeap.globalThis()) (JsHeap.nameLiteral "Boolean")) (JsHeap.nameLiteral "prototype")
               && JsHeap.kind (JsHeap.hiddenGet thisArg JsHeap.HiddenSlot.primitiveValue) = JsHeap.ValueKind.undefined then
                JsHeap.hiddenSet thisArg JsHeap.HiddenSlot.primitiveValue result |> ignore
                thisArg
            else result

        // EnumerableOwnProperties: snapshot the string names, not their attributes.
        // A trap or getter may remove, hide or expose a later property.
        and enumerableProperties (obj: JsHeap.Value) (keysOnly: bool) (pairs: bool) =
            let proxy = not (isUndefinedOrNull (JsHeap.proxyTarget obj))
            if isUndefinedOrNull obj then
                let error = JsHeap.newObjectWithPrototype (JsHeap.runtimeContextGet Js.QuoteLang.CoroutineLayout.ContextSlot.typeErrorPrototype)
                JsHeap.defineOwnData error (JsHeap.nameLiteral "message") (JsHeap.stringLiteral "Cannot convert undefined or null to object") |> ignore
                JsHeap.throwValue error
            elif keysOnly && not proxy then
                JsHeap.ownEnumerableStringKeys obj
            else
                let plain = JsHeap.kind obj = JsHeap.ValueKind.string || JsHeap.objectAssignSourcePlainFast obj
                let keys = if plain then JsHeap.ownEnumerableStringKeys obj else JsHeap.ownStringKeys obj
                // Integer-indexed views expose their elements before the ordinary keys.
                let indexed =
                    if not plain && not proxy && JsHeap.kind obj = JsHeap.ValueKind.object
                       && JsHeap.kind (JsHeap.hiddenGet obj JsHeap.HiddenSlot.typedArrayBuffer) = JsHeap.ValueKind.object then
                        JsHeap.intValue (JsHeap.js_typed_array_length obj)
                    else 0L
                let len = indexed + JsHeap.arrayLength keys
                let result = if plain then keys else JsHeap.newArray 0L
                let mutable i = 0L
                while i < len do
                    let key =
                        if i < indexed then JsHeap.toString (JsHeap.int i)
                        else JsHeap.arrayGetIndex keys (i - indexed)
                    let enumerable =
                        if plain || i < indexed then true
                        elif proxy then objectPropertyIsEnumerable obj key = JsHeap.bool true
                        else
                            let flags = JsHeap.intValue (JsHeap.obj_get_prop_flags obj key)
                            flags >= 0L && (flags &&& 2L) <> 0L
                    if enumerable then
                        let item =
                            if keysOnly then key
                            else
                                let value = JsHeap.getByStringInvokingAccessors obj key
                                if pairs then
                                    let pair = JsHeap.newArray 2L
                                    JsHeap.arraySet pair 0L key |> ignore
                                    JsHeap.arraySet pair 1L value |> ignore
                                    pair
                                else value
                        if plain then JsHeap.arraySet result i item |> ignore
                        else JsHeap.arrayPush result item |> ignore
                    i <- i + 1L
                result

        and objectKeys (_thisArg: JsHeap.Value) (obj: JsHeap.Value) =
            enumerableProperties obj true false

        and objectValues (_thisArg: JsHeap.Value) (obj: JsHeap.Value) =
            enumerableProperties obj false false

        and objectEntries (_thisArg: JsHeap.Value) (obj: JsHeap.Value) =
            enumerableProperties obj false true

        let globalObj = JsHeap.globalThis()
        let objectCtor = JsHeap.get globalObj (JsHeap.nameLiteral "Object")
        if not (isUndefinedOrNull objectCtor) then
            JsObjectDef.ofValue<CorePrototypeBrand> objectCtor
            |> JsObjectDef.defineNamedMethod
                (JsHeap.nameLiteral "keys")
                (JsHeap.nameLiteral "Object.keys")
                objectKeys
            |> JsObjectDef.defineNamedMethod
                (JsHeap.nameLiteral "values")
                (JsHeap.nameLiteral "Object.values")
                objectValues
            |> JsObjectDef.defineNamedMethod
                (JsHeap.nameLiteral "entries")
                (JsHeap.nameLiteral "Object.entries")
                objectEntries
            |> JsObjectDef.value
            |> ignore

        let objectProto = JsHeap.get objectCtor (JsHeap.nameLiteral "prototype")
        if not (isUndefinedOrNull objectProto) then
            JsObjectDef.ofValue<CorePrototypeBrand> objectProto
            |> JsObjectDef.defineNamedMethod
                (JsHeap.nameLiteral "toString")
                (JsHeap.nameLiteral "Object.prototype.toString")
                objectToString
            |> JsObjectDef.defineNamedMethod
                (JsHeap.nameLiteral "propertyIsEnumerable")
                (JsHeap.nameLiteral "Object.prototype.propertyIsEnumerable")
                objectPropertyIsEnumerable
            |> JsObjectDef.defineNamedMethod
                (JsHeap.nameLiteral "isPrototypeOf")
                (JsHeap.nameLiteral "Object.prototype.isPrototypeOf")
                objectIsPrototypeOf
            |> JsObjectDef.defineNamedMethod
                (JsHeap.nameLiteral "valueOf")
                (JsHeap.nameLiteral "Object.prototype.valueOf")
                objectValueOf
            |> JsObjectDef.defineNamedMethod
                (JsHeap.nameLiteral "toLocaleString")
                (JsHeap.nameLiteral "Object.prototype.toLocaleString")
                objectToLocaleString
            |> JsObjectDef.value
            |> ignore

        let nativeBooleanCtor = JsHeap.get globalObj (JsHeap.nameLiteral "Boolean")
        let booleanProto = JsHeap.get nativeBooleanCtor (JsHeap.nameLiteral "prototype")
        if not (isUndefinedOrNull booleanProto) then
            let booleanCtor = JsHeap.constructorValue booleanConstructor (JsHeap.nameLiteral "Boolean")
            JsObjectDef.ofValue<CorePrototypeBrand> booleanCtor
            |> JsObjectDef.defineProperty (JsHeap.nameLiteral "prototype") booleanProto false false false
            |> JsObjectDef.value
            |> ignore
            JsHeap.defineOwnData globalObj (JsHeap.nameLiteral "Boolean") booleanCtor |> ignore
            JsHeap.setGlobal (JsHeap.nameLiteral "Boolean") booleanCtor |> ignore
            JsObjectDef.ofValue<CorePrototypeBrand> booleanProto
            |> JsObjectDef.defineProperty (JsHeap.nameLiteral "constructor") booleanCtor true false true
            |> JsObjectDef.defineNamedMethod
                (JsHeap.nameLiteral "toString")
                (JsHeap.nameLiteral "Boolean.prototype.toString")
                booleanToString
            |> JsObjectDef.defineNamedMethod
                (JsHeap.nameLiteral "valueOf")
                (JsHeap.nameLiteral "Boolean.prototype.valueOf")
                booleanValueOf
            |> JsObjectDef.value
            |> ignore

        JsHeap.undefined()
    @>
