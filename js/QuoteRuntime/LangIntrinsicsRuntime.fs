/// Intrinsics behind language constructs.
///
/// The front end (js/Lang/Parser.fs, js/Compile/JsAstToJsIR.fs) implements classes,
/// spread, rest, object-literal accessors and tagged templates by calling the
/// functions in this module. They are stored in runtime-context slots (`Slot`) and
/// reached by slot, never through a page-visible binding: a page that shadows
/// `Object`, patches `Object.defineProperty` or replaces `Function.prototype.call`
/// cannot observe or break a class definition.
///
/// Nothing here re-implements a public builtin. Property definition goes through
/// `JsHeap.defineProperty`, the entry `Object.defineProperty` itself uses;
/// prototype links through `JsHeap.setPrototype` (`Object.setPrototypeOf`).
///
/// GC: this is GC-mode QuoteLang, every local of type `JsHeap.Value` is a root.
module Js.QuoteLang.LangIntrinsicsRuntime

open Microsoft.FSharp.Quotations
module JsHeap = Js.QuoteLang.JsHeap
module Float = Js.QuoteLang.Float
module Layout = Js.QuoteLang.CoroutineLayout

/// Runtime-context heap slots (JsHeap.RuntimeContextSlot numbering; 0..45 are taken,
/// see JsHeap.RuntimeContextSlot and CoroutineLayout.ContextSlot). Roots of the
/// collector, not reachable from page code. All are functions taking `this` = undefined.
module Slot =
    /// classInherit(ctor, parent) -> undefined; `class C extends parent`
    let classInherit = 46L
    /// classDefineMembers(ctor, members) -> undefined; `members` is a flat array of
    /// (kind, key, a, b) groups, see `MemberKind`.
    let classDefineMembers = 47L
    /// defineAccessor(obj, key, getter, setter) -> obj; object-literal `get` / `set`
    let defineAccessor = 48L
    /// defineData(obj, key, value) -> obj; a computed object-literal member that
    /// follows a spread or an accessor
    let defineData = 49L
    /// templateObject(cooked, raw, site) -> the site's frozen template object
    let templateObject = 50L
    /// arrayRest(source, start) -> a new array of source[start..]
    let arrayRest = 51L
    /// arrayAppend(target, items) -> target; `items` is an array the compiler built,
    /// copied by index (no iterator is consulted)
    let arrayAppend = 52L
    /// The [[Call]] entry of a class constructor always throws a TypeError.
    let classCallError = 53L
    /// derivedConstructorCheck(superCalled, secondCall) -> undefined; ReferenceError when a
    /// derived constructor finishes without having called `super(...)`
    let derivedConstructorCheck = 54L
    /// %ReferenceError.prototype%
    let referenceErrorPrototype = 55L

/// Hidden-slot ids of private members (`#x`): base + the parser's private-name id.
/// Disjoint from the fixed JsHeap.HiddenSlot ids and from the accessor-setter ids
/// (0x1000000000000 | 48-bit name hash, ObjectDef / Builtins).
module PrivateSlot =
    let value = 0x2000000000000L
    let accessor = 0x3000000000000L
    /// true when the member at `value + id` is a private method (not writable).
    let methodMark = 0x4000000000000L

/// `kind` of a class member group: bit 0 = static, bit 1 = accessor.
/// A method group is (kind, key, function, undefined); an accessor group is
/// (kind, key, getter or undefined, setter or undefined).
module MemberKind =
    let method_ = 0
    let staticMethod = 1
    let accessor = 2
    let staticAccessor = 3
    /// (4, "name", the class's name, constructor body): the constructor's own
    /// `name` and the private [[Construct]] implementation.
    let classDefinition = 4
    /// Bit 3, with a method kind: a computed key; the method's `name` is the key
    /// (SetFunctionName: a symbol gives "[description]"). With an accessor kind: the
    /// getter's is "get " + the key, the setter's "set " + the key.
    let nameFromKey = 8
    let groupSize = 4

let langIntrinsicsQuotation : Expr<JsHeap.Value> =
    <@
        let rec isUndefinedOrNull (value: JsHeap.Value) =
            let kind = JsHeap.kind value
            kind = JsHeap.ValueKind.undefined || kind = JsHeap.ValueKind.null_

        and isUndefined (value: JsHeap.Value) =
            JsHeap.kind value = JsHeap.ValueKind.undefined

        and isPrimitive (value: JsHeap.Value) =
            let kind = JsHeap.kind value
            kind = JsHeap.ValueKind.undefined
            || kind = JsHeap.ValueKind.null_
            || kind = JsHeap.ValueKind.false_
            || kind = JsHeap.ValueKind.true_
            || kind = JsHeap.ValueKind.number
            || kind = JsHeap.ValueKind.string

        /// An error the engine throws: `message` and `stack` of its own (as the Error
        /// constructors make them), `name` from the prototype (ErrorRuntime.nameThePrototype).
        and errorWithPrototype (prototype: JsHeap.Value) (message: JsHeap.Value) =
            let error = JsHeap.newObjectWithPrototype prototype
            JsHeap.defineOwnData error (JsHeap.nameLiteral "message") message |> ignore
            JsHeap.setOwnPropertyFlagsByValue error (JsHeap.stringLiteral "message") 5L |> ignore
            let name = JsHeap.get prototype (JsHeap.nameLiteral "name")
            let stack =
                if JsHeap.kind name = JsHeap.ValueKind.string then
                    JsHeap.concat (JsHeap.concat name (JsHeap.stringLiteral ": ")) message
                else message
            let stack = JsHeap.concat stack (JsHeap.captureStackFrames())
            JsHeap.defineOwnData error (JsHeap.nameLiteral "stack") stack |> ignore
            JsHeap.setOwnPropertyFlagsByValue error (JsHeap.stringLiteral "stack") 5L |> ignore
            error

        and typeError (message: JsHeap.Value) =
            errorWithPrototype (JsHeap.runtimeContextGet Layout.ContextSlot.typeErrorPrototype) message

        and intOrZero (value: JsHeap.Value) =
            if JsHeap.kind value = JsHeap.ValueKind.number then JsHeap.intValue value else 0L

        and lengthOf (value: JsHeap.Value) =
            let length = intOrZero (JsHeap.get value (JsHeap.nameLiteral "length"))
            if length > 0L then length else 0L

        and arrayElement (array: JsHeap.Value) (index: int64) =
            if JsHeap.arrayHasIndex array index then JsHeap.arrayGetIndex array index
            else JsHeap.getByValue array (JsHeap.int index)

        /// The descriptor objects built here have no prototype, so nothing a page
        /// puts on Object.prototype (`get`, `value`, `writable`...) can leak into one.
        and newDescriptor () =
            JsHeap.newObjectWithPrototype (JsHeap.null_())

        /// The descriptor of a method: writable, configurable, not enumerable. One
        /// object serves a whole class body; only its `value` changes per member.
        and newMethodDescriptor () =
            let descriptor = newDescriptor ()
            JsHeap.defineOwnData descriptor (JsHeap.nameLiteral "value") (JsHeap.undefined()) |> ignore
            JsHeap.defineOwnData descriptor (JsHeap.nameLiteral "writable") (JsHeap.bool true) |> ignore
            JsHeap.defineOwnData descriptor (JsHeap.nameLiteral "enumerable") (JsHeap.bool false) |> ignore
            JsHeap.defineOwnData descriptor (JsHeap.nameLiteral "configurable") (JsHeap.bool true) |> ignore
            descriptor

        /// An accessor: configurable; whichever of getter / setter is given. The
        /// other half of an accessor already on the target is kept (that is what
        /// defineProperty does with a descriptor that names only one of them).
        and defineAccessorOn (target: JsHeap.Value) (key: JsHeap.Value) (getter: JsHeap.Value) (setter: JsHeap.Value) (enumerable: bool) =
            let descriptor = newDescriptor ()
            if not (isUndefined getter) then
                JsHeap.defineOwnData descriptor (JsHeap.nameLiteral "get") getter |> ignore
            if not (isUndefined setter) then
                JsHeap.defineOwnData descriptor (JsHeap.nameLiteral "set") setter |> ignore
            JsHeap.defineOwnData descriptor (JsHeap.nameLiteral "enumerable") (JsHeap.bool enumerable) |> ignore
            JsHeap.defineOwnData descriptor (JsHeap.nameLiteral "configurable") (JsHeap.bool true) |> ignore
            JsHeap.defineProperty target key descriptor

        /// ClassDefinitionEvaluation, the heritage part: `parent` is null (the
        /// prototype object gets a null [[Prototype]]) or a constructor (its
        /// `prototype` becomes the [[Prototype]] of the class's prototype object and
        /// the constructor itself the [[Prototype]] of the class).
        and classInherit (_thisArg: JsHeap.Value) (ctor: JsHeap.Value) (parent: JsHeap.Value) =
            let prototype = JsHeap.getInvokingAccessors ctor (JsHeap.nameLiteral "prototype")
            if JsHeap.kind parent = JsHeap.ValueKind.null_ then
                JsHeap.setPrototype prototype (JsHeap.null_()) |> ignore
                JsHeap.undefined()
            elif not (JsHeap.isConstructor parent) then
                JsHeap.throwValue (typeError (JsHeap.stringLiteral "Class extends value is not a constructor or null"))
            else
                let parentPrototype = JsHeap.getInvokingAccessors parent (JsHeap.nameLiteral "prototype")
                if isPrimitive parentPrototype && JsHeap.kind parentPrototype <> JsHeap.ValueKind.null_ then
                    JsHeap.throwValue (typeError (JsHeap.stringLiteral "Class extends value does not have valid prototype property"))
                else
                    JsHeap.setPrototype prototype parentPrototype |> ignore
                    JsHeap.setPrototype ctor parent |> ignore
                    JsHeap.undefined()

        /// ToPropertyKey, once per definition (SetFunctionName and the definition share
        /// it): ToPrimitive with hint string, then a string or a symbol as it is, anything
        /// else through ToString.
        and propertyKey (key: JsHeap.Value) =
            let kind = JsHeap.kind key
            if kind = JsHeap.ValueKind.string || kind = JsHeap.ValueKind.other then key
            else
                let primitive = JsHeap.coerce_toPrimitive key 2L
                let primitiveKind = JsHeap.kind primitive
                if primitiveKind = JsHeap.ValueKind.string || primitiveKind = JsHeap.ValueKind.other then primitive
                else JsHeap.toString primitive

        /// Every method and accessor of a class body, in one call.
        /// SetFunctionName(fn, key): the `name` of an anonymous function defined under a
        /// computed key is the key, a symbol's as "[description]" ("" without one).
        and nameFunctionFromKey (fn: JsHeap.Value) (key: JsHeap.Value) =
            nameFunctionFromKeyWithPrefix fn key (JsHeap.undefined())

        /// The same with a prefix (`"get "` / `"set "`) before the name, or undefined for none.
        and nameFunctionFromKeyWithPrefix (fn: JsHeap.Value) (key: JsHeap.Value) (prefix: JsHeap.Value) =
            let keyKind = JsHeap.kind key
            if JsHeap.kind fn = JsHeap.ValueKind.function_ then
                let name =
                    if keyKind = JsHeap.ValueKind.other then
                        let description =
                            if key = JsHeap.wellKnownSymbol 1L then JsHeap.stringLiteral "Symbol.iterator"
                            elif key = JsHeap.wellKnownSymbol 2L then JsHeap.stringLiteral "Symbol.toPrimitive"
                            elif key = JsHeap.wellKnownSymbol 3L then JsHeap.stringLiteral "Symbol.toStringTag"
                            elif key = JsHeap.wellKnownSymbol 4L then JsHeap.stringLiteral "Symbol.hasInstance"
                            elif key = JsHeap.wellKnownSymbol 0L then JsHeap.stringLiteral "Symbol.matchAll"
                            else
                                // A heap symbol holds its description as an own data property.
                                let own = JsHeap.getOwnPropertyDescriptor key (JsHeap.stringLiteral "description")
                                if isUndefined own then JsHeap.undefined()
                                else JsHeap.get own (JsHeap.nameLiteral "value")
                        if isUndefined description then JsHeap.stringLiteral ""
                        else JsHeap.concat (JsHeap.concat (JsHeap.stringLiteral "[") (JsHeap.toString description)) (JsHeap.stringLiteral "]")
                    else JsHeap.toString key
                let name = if isUndefined prefix then name else JsHeap.concat prefix name
                let descriptor = newDescriptor ()
                JsHeap.defineOwnData descriptor (JsHeap.nameLiteral "value") name |> ignore
                JsHeap.defineOwnData descriptor (JsHeap.nameLiteral "writable") (JsHeap.bool false) |> ignore
                JsHeap.defineOwnData descriptor (JsHeap.nameLiteral "enumerable") (JsHeap.bool false) |> ignore
                JsHeap.defineOwnData descriptor (JsHeap.nameLiteral "configurable") (JsHeap.bool true) |> ignore
                JsHeap.defineProperty fn (JsHeap.stringLiteral "name") descriptor |> ignore
            fn

        and classDefineMembers (_thisArg: JsHeap.Value) (ctor: JsHeap.Value) (members: JsHeap.Value) =
            let prototype = JsHeap.getInvokingAccessors ctor (JsHeap.nameLiteral "prototype")
            // A class's `prototype` is not writable either (nor enumerable, nor configurable).
            JsHeap.setOwnPropertyFlagsByValue ctor (JsHeap.stringLiteral "prototype") 0L |> ignore
            let count = JsHeap.arrayLength members
            let methodDescriptor = newMethodDescriptor ()
            let mutable i = 0L
            while i < count do
                let rawKind = JsHeap.intValue (JsHeap.arrayGetIndex members i)
                let kind = rawKind &&& 7L
                let key = propertyKey (JsHeap.arrayGetIndex members (i + 1L))
                let first = JsHeap.arrayGetIndex members (i + 2L)
                let second = JsHeap.arrayGetIndex members (i + 3L)
                let target = if (kind &&& 1L) <> 0L then ctor else prototype
                if kind = 4L then
                    JsHeap.hiddenSet ctor JsHeap.HiddenSlot.constructImplementation second |> ignore
                    let descriptor = newDescriptor ()
                    JsHeap.defineOwnData descriptor (JsHeap.nameLiteral "value") first |> ignore
                    JsHeap.defineOwnData descriptor (JsHeap.nameLiteral "writable") (JsHeap.bool false) |> ignore
                    JsHeap.defineOwnData descriptor (JsHeap.nameLiteral "enumerable") (JsHeap.bool false) |> ignore
                    JsHeap.defineOwnData descriptor (JsHeap.nameLiteral "configurable") (JsHeap.bool true) |> ignore
                    JsHeap.defineProperty ctor key descriptor |> ignore
                elif (kind &&& 2L) <> 0L then
                    if (rawKind &&& 8L) <> 0L then
                        nameFunctionFromKeyWithPrefix first key (JsHeap.stringLiteral "get ") |> ignore
                        nameFunctionFromKeyWithPrefix second key (JsHeap.stringLiteral "set ") |> ignore
                    defineAccessorOn target key first second false |> ignore
                else
                    let method = if (rawKind &&& 8L) <> 0L then nameFunctionFromKey first key else first
                    JsHeap.defineOwnData methodDescriptor (JsHeap.nameLiteral "value") method |> ignore
                    JsHeap.defineProperty target key methodDescriptor |> ignore
                i <- i + 4L
            JsHeap.undefined()

        /// `nameFromKey` true (a computed key, `get [k]() {}`): the getter is named
        /// "get " + the key, the setter "set " + the key (SetFunctionName with a prefix).
        and defineAccessor (_thisArg: JsHeap.Value) (target: JsHeap.Value) (rawKey: JsHeap.Value) (getter: JsHeap.Value) (setter: JsHeap.Value) (nameFromKey: JsHeap.Value) =
            let key = propertyKey rawKey
            if nameFromKey = JsHeap.bool true then
                nameFunctionFromKeyWithPrefix getter key (JsHeap.stringLiteral "get ") |> ignore
                nameFunctionFromKeyWithPrefix setter key (JsHeap.stringLiteral "set ") |> ignore
            defineAccessorOn target key getter setter true |> ignore
            target

        /// `nameFromKey` true: `value` is an anonymous function definition and takes its
        /// name from the key (an object-literal member under a computed key).
        and defineData (_thisArg: JsHeap.Value) (target: JsHeap.Value) (rawKey: JsHeap.Value) (value: JsHeap.Value) (nameFromKey: JsHeap.Value) =
            let key = propertyKey rawKey
            let descriptor = newDescriptor ()
            let value = if nameFromKey = JsHeap.bool true then nameFunctionFromKey value key else value
            JsHeap.defineOwnData descriptor (JsHeap.nameLiteral "value") value |> ignore
            JsHeap.defineOwnData descriptor (JsHeap.nameLiteral "writable") (JsHeap.bool true) |> ignore
            JsHeap.defineOwnData descriptor (JsHeap.nameLiteral "enumerable") (JsHeap.bool true) |> ignore
            JsHeap.defineOwnData descriptor (JsHeap.nameLiteral "configurable") (JsHeap.bool true) |> ignore
            JsHeap.defineProperty target key descriptor |> ignore
            target

        /// GetTemplateObject: one frozen template object per site (the parser's `site`
        /// key: source id and offset), with a frozen `raw` that is not enumerable.
        and templateObject (_thisArg: JsHeap.Value) (cooked: JsHeap.Value) (raw: JsHeap.Value) (site: JsHeap.Value) =
            let intrinsics = realm()
            let mutable registry = JsHeap.arrayGet intrinsics JsHeap.IteratorIntrinsic.templateRegistry
            if isUndefined registry then
                registry <- JsHeap.newObjectWithPrototype (JsHeap.null_())
                JsHeap.arraySet intrinsics JsHeap.IteratorIntrinsic.templateRegistry registry |> ignore
            let cached = JsHeap.getByValue registry site
            if not (isUndefined cached) then cached
            else
                let freeze = JsHeap.arrayGet intrinsics JsHeap.IteratorIntrinsic.objectFreeze
                let canFreeze = JsHeap.kind freeze = JsHeap.ValueKind.function_
                if canFreeze then JsHeap.call1 freeze (JsHeap.undefined()) raw |> ignore
                let descriptor = newDescriptor ()
                JsHeap.defineOwnData descriptor (JsHeap.nameLiteral "value") raw |> ignore
                JsHeap.defineOwnData descriptor (JsHeap.nameLiteral "writable") (JsHeap.bool false) |> ignore
                JsHeap.defineOwnData descriptor (JsHeap.nameLiteral "enumerable") (JsHeap.bool false) |> ignore
                JsHeap.defineOwnData descriptor (JsHeap.nameLiteral "configurable") (JsHeap.bool false) |> ignore
                JsHeap.defineProperty cooked (JsHeap.stringLiteral "raw") descriptor |> ignore
                if canFreeze then JsHeap.call1 freeze (JsHeap.undefined()) cooked |> ignore
                JsHeap.setByValue registry site cooked |> ignore
                cooked

        /// The rest element of an array pattern. `source` is what `iter_take` handed
        /// the pattern: an array, or a value it left alone (a string, an array-like).
        and arrayRest (_thisArg: JsHeap.Value) (source: JsHeap.Value) (start: JsHeap.Value) =
            let result = JsHeap.newArray 0L
            let mutable i = intOrZero start
            let kind = JsHeap.kind source
            if kind = JsHeap.ValueKind.array then
                let len = JsHeap.arrayLength source
                while i < len do
                    JsHeap.arrayPush result (arrayElement source i) |> ignore
                    i <- i + 1L
            elif kind = JsHeap.ValueKind.string then
                let len = JsHeap.stringLength source
                while i < len do
                    JsHeap.arrayPush result (JsHeap.stringSlice source i 1L) |> ignore
                    i <- i + 1L
            elif not (isUndefinedOrNull source) then
                let len = lengthOf source
                while i < len do
                    JsHeap.arrayPush result (JsHeap.getByValue source (JsHeap.int i)) |> ignore
                    i <- i + 1L
            result

        /// CopyDataProperties for an object rest element (Ast.Intrinsic.CopyDataExcluding):
        /// the source's own enumerable properties, string keys in key order and then
        /// symbol keys in creation order (as Object.assign and spread), except the keys the
        /// pattern named before the rest, each property read once. A getter may delete or
        /// hide a later property: unless the source has no accessor, each key after the
        /// first is checked to still be an own enumerable property when its turn comes.
        /// The source must not be null or undefined (RequireObjectCoercible, also for an
        /// empty pattern: an undefined target only checks).
        and copyDataExcluding (_thisArg: JsHeap.Value) (target: JsHeap.Value) (source: JsHeap.Value) (excluded: JsHeap.Value) =
            if isUndefinedOrNull source then
                JsHeap.throwValue (typeError (JsHeap.stringLiteral "Cannot destructure 'undefined' or 'null'"))
            elif isUndefined target then
                target
            else
                let count = JsHeap.arrayLength excluded
                let keys = JsHeap.newArray 0L
                let mutable i = 0L
                while i < count do
                    let key = JsHeap.arrayGetIndex excluded i
                    let kind = JsHeap.kind key
                    let propertyKey =
                        if kind = JsHeap.ValueKind.string then key
                        elif kind = JsHeap.ValueKind.other then JsHeap.symbolKey key
                        else JsHeap.toString key
                    JsHeap.arrayPush keys propertyKey |> ignore
                    i <- i + 1L
                let sourceKind = JsHeap.kind source
                let isObject =
                    sourceKind = JsHeap.ValueKind.object || sourceKind = JsHeap.ValueKind.function_ || sourceKind = JsHeap.ValueKind.array
                // A primitive (a string's indices) runs no page code while it is read.
                let plain = not isObject || JsHeap.objectAssignSourcePlainFast source
                let copied = copyKeysExcluding target source keys (JsHeap.ownEnumerableStringKeys source) false plain 0L
                if isObject then
                    // Every own symbol key: enumerability is read from its descriptor.
                    copyKeysExcluding target source keys (JsHeap.ownSymbolKeyStrings source) true plain copied |> ignore
                target

        /// copyDataExcluding's copy of the properties `names` of `source` that are not in
        /// `keys` (property key strings). `copied` counts the properties copied before.
        and copyKeysExcluding (target: JsHeap.Value) (source: JsHeap.Value) (keys: JsHeap.Value) (names: JsHeap.Value) (alwaysCheck: bool) (plain: bool) (copiedBefore: int64) =
            let count = JsHeap.arrayLength keys
            let n = JsHeap.arrayLength names
            let mutable copied = copiedBefore
            let mutable j = 0L
            while j < n do
                let name = JsHeap.arrayGetIndex names j
                let mutable skip = false
                let mutable e = 0L
                while not skip && e < count do
                    if JsHeap.strictEquals (JsHeap.arrayGetIndex keys e) name = JsHeap.bool true then skip <- true
                    e <- e + 1L
                if not skip && (alwaysCheck || (not plain && copied > 0L)) then
                    let descriptor = JsHeap.getOwnPropertyDescriptor source name
                    if isUndefined descriptor then skip <- true
                    elif JsHeap.getByValue descriptor (JsHeap.stringLiteral "enumerable") <> JsHeap.bool true then skip <- true
                if not skip then
                    JsHeap.defineOwnDataByValue target name (JsHeap.getByStringInvokingAccessors source name) |> ignore
                    copied <- copied + 1L
                j <- j + 1L
            copied

        and arrayAppend (_thisArg: JsHeap.Value) (target: JsHeap.Value) (items: JsHeap.Value) =
            let len = JsHeap.arrayLength items
            let mutable i = 0L
            while i < len do
                JsHeap.arrayPush target (JsHeap.arrayGetIndex items i) |> ignore
                i <- i + 1L
            target

        and classCallError (_thisArg: JsHeap.Value) =
            JsHeap.throwValue (typeError (JsHeap.stringLiteral "Class constructor cannot be invoked without 'new'"))

        and superConstructor (_thisArg: JsHeap.Value) (parent: JsHeap.Value) =
            if not (JsHeap.isConstructor parent) then
                JsHeap.throwValue (typeError (JsHeap.stringLiteral "Super constructor is not a constructor")) |> ignore
            // As in js_construct_apply, construction passes through a transparent
            // proxy to the target, never through the proxy's ordinary call path.
            let mutable target = parent
            let mutable next = JsHeap.proxyTarget target
            while not (isUndefined next) do
                target <- next
                next <- JsHeap.proxyTarget target
            (%JsHeap.constructTargetQuotation) target

        and getNewTarget (_thisArg: JsHeap.Value) (receiver: JsHeap.Value) =
            if isPrimitive receiver then JsHeap.undefined()
            else JsHeap.hiddenGet receiver JsHeap.HiddenSlot.constructNewTarget

        /// `secondCall` true: the check of a `super(...)` call (`superCalled` is then
        /// "super(...) had not run before"), which fails with its own message.
        and derivedConstructorCheck (_thisArg: JsHeap.Value) (superCalled: JsHeap.Value) (secondCall: JsHeap.Value) =
            if superCalled = JsHeap.bool true then
                JsHeap.undefined()
            elif secondCall = JsHeap.bool true then
                JsHeap.throwValue
                    (errorWithPrototype
                        (JsHeap.runtimeContextGet Slot.referenceErrorPrototype)
                        (JsHeap.stringLiteral "Super constructor may only be called once"))
            else
                JsHeap.throwValue
                    (errorWithPrototype
                        (JsHeap.runtimeContextGet Slot.referenceErrorPrototype)
                        (JsHeap.stringLiteral "Must call super constructor in derived class before accessing 'this' or returning from derived constructor"))

        /// A read or write of a `let` / `const` binding before its declaration ran
        /// (Ast.Intrinsic.TdzError): the ReferenceError of its temporal dead zone.
        and tdzError (_thisArg: JsHeap.Value) (name: JsHeap.Value) : JsHeap.Value =
            JsHeap.throwValue
                (errorWithPrototype
                    (JsHeap.runtimeContextGet Slot.referenceErrorPrototype)
                    (JsHeap.concat
                        (JsHeap.concat (JsHeap.stringLiteral "Cannot access '") name)
                        (JsHeap.stringLiteral "' before initialization")))

        /// `return value` in a derived constructor, for a value that is not an object
        /// (the caller returns an object itself): undefined returns `this` (a
        /// ReferenceError unless super(...) ran), anything else is a TypeError.
        and derivedConstructorReturn (_thisArg: JsHeap.Value) (value: JsHeap.Value) (thisValue: JsHeap.Value) (superCalled: JsHeap.Value) =
            if isUndefined value then
                derivedConstructorCheck (JsHeap.undefined()) superCalled (JsHeap.bool false) |> ignore
                thisValue
            else
                JsHeap.throwValue (typeError (JsHeap.stringLiteral "Derived constructors may only return object or undefined"))

        and realm () = JsHeap.runtimeContextGet JsHeap.RuntimeContextSlot.iteratorIntrinsics

        // Private names (`#x`, Intrinsic.PrivateGet ...). A private member of an object is
        // in its hidden storage, never among its properties: a field or method at slot
        // `PrivateSlot.value + id`, an accessor (a [getter, setter] array) at
        // `PrivateSlot.accessor + id`. No property key reaches a hidden slot, and nothing
        // that enumerates or reflects (keys, for-in, JSON, spread, getOwnPropertyNames,
        // Reflect.ownKeys, Proxy traps) looks at hidden storage. An empty slot reads as
        // undefined and means "absent", so a member holding undefined stores the realm's
        // `privateUndefined` marker instead. `id` comes from privateNameAlloc: one per
        // private name per evaluation of a class body.
        and privateValueSlot (id: JsHeap.Value) = PrivateSlot.value + JsHeap.intValue id

        and privateAccessorSlot (id: JsHeap.Value) = PrivateSlot.accessor + JsHeap.intValue id

        and privateUndefinedMarker () = JsHeap.arrayGet (realm()) JsHeap.IteratorIntrinsic.privateUndefined

        and privateHasMember (obj: JsHeap.Value) (id: JsHeap.Value) =
            not (isUndefined (JsHeap.hiddenGet obj (privateValueSlot id)))
            || not (isUndefined (JsHeap.hiddenGet obj (privateAccessorSlot id)))

        and privateGet (_thisArg: JsHeap.Value) (obj: JsHeap.Value) (id: JsHeap.Value) =
            let stored = JsHeap.hiddenGet obj (privateValueSlot id)
            if not (isUndefined stored) then
                if stored = privateUndefinedMarker () then JsHeap.undefined() else stored
            else
                let accessor = JsHeap.hiddenGet obj (privateAccessorSlot id)
                if isUndefined accessor then
                    JsHeap.throwValue (typeError (JsHeap.stringLiteral "Cannot read private member from an object whose class did not declare it"))
                else
                    let getter = JsHeap.arrayGet accessor 0L
                    if isUndefined getter then
                        JsHeap.throwValue (typeError (JsHeap.stringLiteral "Private accessor was defined without a getter"))
                    else
                        JsHeap.call0 getter obj

        and privateSet (_thisArg: JsHeap.Value) (obj: JsHeap.Value) (id: JsHeap.Value) (value: JsHeap.Value) =
            let stored = JsHeap.hiddenGet obj (privateValueSlot id)
            if not (isUndefined stored) then
                if JsHeap.hiddenGet obj (PrivateSlot.methodMark + JsHeap.intValue id) = JsHeap.bool true then
                    JsHeap.throwValue (typeError (JsHeap.stringLiteral "Private method is not writable"))
                else
                    JsHeap.hiddenSet obj (privateValueSlot id)
                        (if isUndefined value then privateUndefinedMarker () else value) |> ignore
                    value
            else
                let accessor = JsHeap.hiddenGet obj (privateAccessorSlot id)
                if isUndefined accessor then
                    JsHeap.throwValue (typeError (JsHeap.stringLiteral "Cannot write private member to an object whose class did not declare it"))
                else
                    let setter = JsHeap.arrayGet accessor 1L
                    if isUndefined setter then
                        JsHeap.throwValue (typeError (JsHeap.stringLiteral "Private accessor was defined without a setter"))
                    else
                        JsHeap.call1 setter obj value |> ignore
                        value

        /// The member could not be stored: `obj` is a primitive, or an object without
        /// hidden storage (only ordinary objects and functions have one).
        and privateCheckStored (obj: JsHeap.Value) (id: JsHeap.Value) =
            if privateHasMember obj id then JsHeap.undefined()
            else JsHeap.throwValue (typeError (JsHeap.stringLiteral "Cannot define a private member on this object"))

        /// `isMethod` true: a private method, which `obj.#m = v` may not replace.
        and privateDefine (_thisArg: JsHeap.Value) (obj: JsHeap.Value) (id: JsHeap.Value) (value: JsHeap.Value) (isMethod: JsHeap.Value) =
            if privateHasMember obj id then
                JsHeap.throwValue (typeError (JsHeap.stringLiteral "Cannot initialize private member twice on the same object"))
            else
                JsHeap.hiddenSet obj (privateValueSlot id)
                    (if isUndefined value then privateUndefinedMarker () else value) |> ignore
                if isMethod = JsHeap.bool true then
                    JsHeap.hiddenSet obj (PrivateSlot.methodMark + JsHeap.intValue id) (JsHeap.bool true) |> ignore
                privateCheckStored obj id

        and privateDefineAccessor (_thisArg: JsHeap.Value) (obj: JsHeap.Value) (id: JsHeap.Value) (getter: JsHeap.Value) (setter: JsHeap.Value) =
            if privateHasMember obj id then
                JsHeap.throwValue (typeError (JsHeap.stringLiteral "Cannot initialize private member twice on the same object"))
            else
                let pair = JsHeap.newArray 2L
                JsHeap.arraySet pair 0L getter |> ignore
                JsHeap.arraySet pair 1L setter |> ignore
                JsHeap.hiddenSet obj (privateAccessorSlot id) pair |> ignore
                privateCheckStored obj id

        and privateNameAlloc (_thisArg: JsHeap.Value) =
            let intrinsics = realm()
            let previous = JsHeap.arrayGet intrinsics JsHeap.IteratorIntrinsic.privateNameCounter
            let next = if JsHeap.kind previous = JsHeap.ValueKind.number then JsHeap.intValue previous + 1L else 1L
            JsHeap.arraySet intrinsics JsHeap.IteratorIntrinsic.privateNameCounter (JsHeap.int next) |> ignore
            JsHeap.int next

        and privateHas (_thisArg: JsHeap.Value) (obj: JsHeap.Value) (id: JsHeap.Value) =
            if isPrimitive obj then
                JsHeap.throwValue (typeError (JsHeap.stringLiteral "Cannot use 'in' operator to search for a private member in a non-object"))
            else
                JsHeap.bool (privateHasMember obj id)

        /// ToBoolean of a descriptor field (a boolean, normally).
        and descriptorFlag (value: JsHeap.Value) =
            let kind = JsHeap.kind value
            if kind = JsHeap.ValueKind.true_ then true
            elif kind = JsHeap.ValueKind.undefined || kind = JsHeap.ValueKind.null_ || kind = JsHeap.ValueKind.false_ then false
            elif kind = JsHeap.ValueKind.number then not (JsHeap.sameValue value (JsHeap.int 0L) = JsHeap.bool true)
            elif kind = JsHeap.ValueKind.string then JsHeap.stringLength value > 0L
            else true

        /// The checks ValidateAndApplyPropertyDescriptor makes when `obj` already has `key`
        /// as a non-configurable own property: none of them passes, `desc` may not change
        /// it, and an object that is not `extensible` takes no new property. (A
        /// configurable property is the definition's own business; a proxy has its own
        /// defineProperty trap.) Returns true when the definition may go ahead; otherwise
        /// throws a TypeError when `throwOnReject` is true, or returns false.
        and definePropertyValidate (_thisArg: JsHeap.Value) (obj: JsHeap.Value) (key: JsHeap.Value) (desc: JsHeap.Value) (throwOnReject: JsHeap.Value) (extensible: JsHeap.Value) =
            let allowed =
                if isPrimitive obj || isPrimitive desc || not (isUndefined (JsHeap.proxyTarget obj)) then true
                else
                    let current = JsHeap.getOwnPropertyDescriptor obj key
                    if isUndefined current then
                        extensible = JsHeap.bool true
                    elif descriptorFlag (JsHeap.getByValue current (JsHeap.stringLiteral "configurable")) then true
                    else
                        let has (field: JsHeap.Value) = JsHeap.hasByValue desc field = JsHeap.bool true
                        let field (field: JsHeap.Value) = JsHeap.getByStringInvokingAccessors desc field
                        let currentField (field: JsHeap.Value) = JsHeap.getByValue current field
                        let currentIsAccessor = JsHeap.hasByValue current (JsHeap.stringLiteral "get") = JsHeap.bool true
                        let descIsAccessor = has (JsHeap.stringLiteral "get") || has (JsHeap.stringLiteral "set")
                        let descIsData = has (JsHeap.stringLiteral "value") || has (JsHeap.stringLiteral "writable")
                        if has (JsHeap.stringLiteral "configurable") && descriptorFlag (field (JsHeap.stringLiteral "configurable")) then false
                        elif has (JsHeap.stringLiteral "enumerable")
                             && descriptorFlag (field (JsHeap.stringLiteral "enumerable")) <> descriptorFlag (currentField (JsHeap.stringLiteral "enumerable")) then false
                        elif not descIsAccessor && not descIsData then true
                        elif currentIsAccessor && descIsData then false
                        elif not currentIsAccessor && descIsAccessor then false
                        elif currentIsAccessor then
                            not (has (JsHeap.stringLiteral "get") && JsHeap.sameValue (field (JsHeap.stringLiteral "get")) (currentField (JsHeap.stringLiteral "get")) <> JsHeap.bool true)
                            && not (has (JsHeap.stringLiteral "set") && JsHeap.sameValue (field (JsHeap.stringLiteral "set")) (currentField (JsHeap.stringLiteral "set")) <> JsHeap.bool true)
                        elif descriptorFlag (currentField (JsHeap.stringLiteral "writable")) then true
                        else
                            not (has (JsHeap.stringLiteral "writable") && descriptorFlag (field (JsHeap.stringLiteral "writable")))
                            && not (has (JsHeap.stringLiteral "value") && JsHeap.sameValue (field (JsHeap.stringLiteral "value")) (currentField (JsHeap.stringLiteral "value")) <> JsHeap.bool true)
            if allowed then JsHeap.bool true
            elif JsHeap.kind obj = JsHeap.ValueKind.array
                 && JsHeap.strictEquals key (JsHeap.stringLiteral "length") = JsHeap.bool true
                 && JsHeap.hasByValue desc (JsHeap.stringLiteral "value") = JsHeap.bool true
                 && not (validArrayLength (JsHeap.getByStringInvokingAccessors desc (JsHeap.stringLiteral "value"))) then
                // ArraySetLength converts the new length before the property is validated:
                // a length that is no array length is a RangeError first.
                let ctor = JsHeap.get (JsHeap.globalThis()) (JsHeap.nameLiteral "RangeError")
                JsHeap.throwValue (JsHeap.call1 ctor (JsHeap.undefined()) (JsHeap.stringLiteral "Invalid array length"))
            elif throwOnReject = JsHeap.bool true then
                let message =
                    if JsHeap.kind key = JsHeap.ValueKind.string then
                        JsHeap.concat (JsHeap.stringLiteral "Cannot redefine property: ") key
                    else JsHeap.stringLiteral "Cannot redefine property"
                JsHeap.throwValue (typeError message)
            else JsHeap.bool false

        /// ToUint32(v) = ToNumber(v): an integral number from 0 to 2^32 - 1.
        and validArrayLength (value: JsHeap.Value) =
            let number = JsHeap.call1 (JsHeap.get (JsHeap.globalThis()) (JsHeap.nameLiteral "Number")) (JsHeap.undefined()) value
            let bits = JsHeap.float64Bits number
            let whole = Float.toInt bits
            bits = -9223372036854775808L || (Float.fromInt whole = bits && whole >= 0L && whole <= 4294967295L)

        and invalidEval (_thisArg: JsHeap.Value) =
            let prototype = JsHeap.arrayGet (realm()) JsHeap.IteratorIntrinsic.errorSyntaxPrototype
            JsHeap.throwValue (errorWithPrototype prototype (JsHeap.stringLiteral "Invalid eval source"))

        and dynamicFunctionSyntaxError (_thisArg: JsHeap.Value) =
            let prototype = JsHeap.arrayGet (realm()) JsHeap.IteratorIntrinsic.errorSyntaxPrototype
            JsHeap.throwValue (errorWithPrototype prototype (JsHeap.dynamicFunctionError()))

        /// CreateDynamicFunction(name, parameters, body, scopes): `parameters` is an array of
        /// parameter names or a string parsed as FormalParameters; `body` is parsed as
        /// FunctionBody; `scopes` (an array, innermost first, or undefined) are the object
        /// environments between the function and the global scope. Each part goes to the
        /// compiler on its own; a syntax error throws a SyntaxError.
        and createDynamicFunctionCore (isAsync: bool) (name: JsHeap.Value) (parameters: JsHeap.Value) (body: JsHeap.Value) (scopes: JsHeap.Value) =
            JsHeap.dynamicFunctionPart 0L (JsHeap.stringLiteral "") |> ignore
            if isAsync then
                JsHeap.dynamicFunctionPart 5L (JsHeap.stringLiteral "") |> ignore
            JsHeap.dynamicFunctionPart 1L (JsHeap.toString name) |> ignore
            if JsHeap.kind parameters = JsHeap.ValueKind.array then
                let count = JsHeap.arrayLength parameters
                let mutable i = 0L
                while i < count do
                    JsHeap.dynamicFunctionPart 2L (JsHeap.toString (JsHeap.arrayGet parameters i)) |> ignore
                    i <- i + 1L
            else
                JsHeap.dynamicFunctionPart 3L (JsHeap.toString parameters) |> ignore
            JsHeap.dynamicFunctionPart 4L (JsHeap.toString body) |> ignore
            let scopeCount = if JsHeap.kind scopes = JsHeap.ValueKind.array then JsHeap.arrayLength scopes else 0L
            let thrower = JsHeap.arrayGet (realm()) JsHeap.IteratorIntrinsic.dynamicFunctionSyntaxThrower
            let compiled = JsHeap.compileDynamicFunction (JsHeap.int scopeCount) thrower
            if scopeCount = 0L then compiled
            else JsHeap.call compiled (JsHeap.undefined()) scopes

        and createDynamicFunction (_thisArg: JsHeap.Value) (name: JsHeap.Value) (parameters: JsHeap.Value) (body: JsHeap.Value) (scopes: JsHeap.Value) =
            createDynamicFunctionCore false name parameters body scopes

        and createDynamicAsyncFunction (_thisArg: JsHeap.Value) (name: JsHeap.Value) (parameters: JsHeap.Value) (body: JsHeap.Value) (scopes: JsHeap.Value) =
            createDynamicFunctionCore true name parameters body scopes

        and indirectEval (_thisArg: JsHeap.Value) (source: JsHeap.Value) =
            if JsHeap.kind source <> JsHeap.ValueKind.string then source
            else
                let fail = JsHeap.arrayGet (realm()) JsHeap.IteratorIntrinsic.evalSyntaxThrower
                JsHeap.compileEval source (JsHeap.int 0L) (JsHeap.int 0L) fail

        and directEval (_thisArg: JsHeap.Value) (args: JsHeap.Value) (environment: JsHeap.Value) (strict: JsHeap.Value) (receiver: JsHeap.Value) =
            let source = if JsHeap.arrayLength args > 0L then JsHeap.arrayGet args 0L else JsHeap.undefined()
            if JsHeap.kind source <> JsHeap.ValueKind.string then source
            else
                let fail = JsHeap.arrayGet (realm()) JsHeap.IteratorIntrinsic.evalSyntaxThrower
                let inherited = if strict = JsHeap.bool true then 1L else 0L
                if JsHeap.kind environment = JsHeap.ValueKind.null_ then
                    JsHeap.compileEval source (JsHeap.int 0L) (JsHeap.int inherited) fail
                else
                    let compiled = JsHeap.compileEval source (JsHeap.int 1L) (JsHeap.int inherited) fail
                    JsHeap.call1 compiled receiver environment

        let intrinsics = realm()
        let publicEval = JsHeap.functionValue indirectEval (JsHeap.nameLiteral "eval")
        JsHeap.arraySet intrinsics JsHeap.IteratorIntrinsic.originalEval publicEval |> ignore
        JsHeap.arraySet intrinsics JsHeap.IteratorIntrinsic.directEval
            (JsHeap.functionValue directEval (JsHeap.nameLiteral "directEval")) |> ignore
        JsHeap.arraySet intrinsics JsHeap.IteratorIntrinsic.evalSyntaxThrower
            (JsHeap.functionValue invalidEval (JsHeap.nameLiteral "invalidEval")) |> ignore
        JsHeap.arraySet intrinsics JsHeap.IteratorIntrinsic.dynamicFunctionSyntaxThrower
            (JsHeap.functionValue dynamicFunctionSyntaxError (JsHeap.nameLiteral "dynamicFunctionSyntaxError")) |> ignore
        JsHeap.arraySet intrinsics JsHeap.IteratorIntrinsic.createDynamicFunction
            (JsHeap.functionValue createDynamicFunction (JsHeap.nameLiteral "createDynamicFunction")) |> ignore
        JsHeap.arraySet intrinsics JsHeap.IteratorIntrinsic.createDynamicAsyncFunction
            (JsHeap.functionValue createDynamicAsyncFunction (JsHeap.nameLiteral "createDynamicAsyncFunction")) |> ignore
        JsHeap.arraySet intrinsics JsHeap.IteratorIntrinsic.privateGet
            (JsHeap.functionValue privateGet (JsHeap.nameLiteral "privateGet")) |> ignore
        JsHeap.arraySet intrinsics JsHeap.IteratorIntrinsic.privateSet
            (JsHeap.functionValue privateSet (JsHeap.nameLiteral "privateSet")) |> ignore
        JsHeap.arraySet intrinsics JsHeap.IteratorIntrinsic.privateDefine
            (JsHeap.functionValue privateDefine (JsHeap.nameLiteral "privateDefine")) |> ignore
        JsHeap.arraySet intrinsics JsHeap.IteratorIntrinsic.privateDefineAccessor
            (JsHeap.functionValue privateDefineAccessor (JsHeap.nameLiteral "privateDefineAccessor")) |> ignore
        JsHeap.arraySet intrinsics JsHeap.IteratorIntrinsic.privateHas
            (JsHeap.functionValue privateHas (JsHeap.nameLiteral "privateHas")) |> ignore
        JsHeap.arraySet intrinsics JsHeap.IteratorIntrinsic.privateNameAlloc
            (JsHeap.functionValue privateNameAlloc (JsHeap.nameLiteral "privateNameAlloc")) |> ignore
        JsHeap.arraySet intrinsics JsHeap.IteratorIntrinsic.superConstructor
            (JsHeap.functionValue superConstructor (JsHeap.nameLiteral "superConstructor")) |> ignore
        JsHeap.arraySet intrinsics JsHeap.IteratorIntrinsic.getNewTarget
            (JsHeap.functionValue getNewTarget (JsHeap.nameLiteral "getNewTarget")) |> ignore
        JsHeap.arraySet intrinsics JsHeap.IteratorIntrinsic.derivedConstructorReturn
            (JsHeap.functionValue derivedConstructorReturn (JsHeap.nameLiteral "derivedConstructorReturn")) |> ignore
        JsHeap.arraySet intrinsics JsHeap.IteratorIntrinsic.definePropertyValidate
            (JsHeap.functionValue definePropertyValidate (JsHeap.nameLiteral "definePropertyValidate")) |> ignore
        JsHeap.arraySet intrinsics JsHeap.IteratorIntrinsic.copyDataExcluding
            (JsHeap.functionValue copyDataExcluding (JsHeap.nameLiteral "copyDataExcluding")) |> ignore
        JsHeap.arraySet intrinsics JsHeap.IteratorIntrinsic.tdzError
            (JsHeap.functionValue tdzError (JsHeap.nameLiteral "tdzError")) |> ignore
        JsHeap.arraySet intrinsics JsHeap.IteratorIntrinsic.privateUndefined
            (JsHeap.newObjectWithPrototype (JsHeap.null_())) |> ignore
        JsHeap.defineOwnData (JsHeap.globalThis()) (JsHeap.nameLiteral "eval") publicEval |> ignore
        JsHeap.setGlobal (JsHeap.nameLiteral "eval") publicEval |> ignore

        // %ReferenceError.prototype%: read from the global object here, while the
        // runtime is being installed and no page code has run.
        let referenceErrorCtor = JsHeap.get (JsHeap.globalThis()) (JsHeap.nameLiteral "ReferenceError")
        JsHeap.runtimeContextSet
            Slot.referenceErrorPrototype
            (JsHeap.get referenceErrorCtor (JsHeap.nameLiteral "prototype"))
        |> ignore
        JsHeap.runtimeContextSet Slot.classInherit
            (JsHeap.functionValue classInherit (JsHeap.nameLiteral "classInherit")) |> ignore
        JsHeap.runtimeContextSet Slot.classDefineMembers
            (JsHeap.functionValue classDefineMembers (JsHeap.nameLiteral "classDefineMembers")) |> ignore
        JsHeap.runtimeContextSet Slot.defineAccessor
            (JsHeap.functionValue defineAccessor (JsHeap.nameLiteral "defineAccessor")) |> ignore
        JsHeap.runtimeContextSet Slot.defineData
            (JsHeap.functionValue defineData (JsHeap.nameLiteral "defineData")) |> ignore
        JsHeap.runtimeContextSet Slot.templateObject
            (JsHeap.functionValue templateObject (JsHeap.nameLiteral "templateObject")) |> ignore
        JsHeap.runtimeContextSet Slot.arrayRest
            (JsHeap.functionValue arrayRest (JsHeap.nameLiteral "arrayRest")) |> ignore
        JsHeap.runtimeContextSet Slot.arrayAppend
            (JsHeap.functionValue arrayAppend (JsHeap.nameLiteral "arrayAppend")) |> ignore
        JsHeap.runtimeContextSet Slot.classCallError
            (JsHeap.functionValue classCallError (JsHeap.nameLiteral "classCallError")) |> ignore
        JsHeap.runtimeContextSet Slot.derivedConstructorCheck
            (JsHeap.functionValue derivedConstructorCheck (JsHeap.nameLiteral "derivedConstructorCheck"))
    @>
