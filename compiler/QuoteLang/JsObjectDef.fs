/// QuoteLang object/prototype definition helpers.
///
/// These marker functions describe and realize objects inside compiled
/// QuoteLang; the host does not allocate JS objects, install properties, or
/// inspect JS values for this API.
module Js.QuoteLang.JsObjectDef

open Js.QuoteLang.JsHeap
open Js.QuoteLang.JsClass

[<Struct>]
type Object<'brand> = private Object of Value

[<Struct>]
type Member<'brand> = private Member of Value

let create<'brand> (_prototype: Value) : Object<'brand> =
    failwith "QuoteLang marker"

let createDefault<'brand> () : Object<'brand> =
    failwith "QuoteLang marker"

let createNullPrototype<'brand> () : Object<'brand> =
    failwith "QuoteLang marker"

let define<'brand> (_prototype: Value) (_members: Member<'brand> list) : Object<'brand> =
    failwith "QuoteLang marker"

let defineDefault<'brand> (_members: Member<'brand> list) : Object<'brand> =
    failwith "QuoteLang marker"

let defineNullPrototypeObject<'brand> (_members: Member<'brand> list) : Object<'brand> =
    failwith "QuoteLang marker"

let ofValue<'brand> (_value: Value) : Object<'brand> =
    failwith "QuoteLang marker"

let value (_object: Object<'brand>) : Value =
    failwith "QuoteLang marker"

let data (_name: Name) (_value: Value) : Member<'brand> =
    failwith "QuoteLang marker"

let method_ (_name: Name) ([<Js.QuoteLang.QuoteLang.JsCallable>] _function: 'fn) : Member<'brand> =
    failwith "QuoteLang marker"

let namedMethod (_name: Name) (_functionName: Name) ([<Js.QuoteLang.QuoteLang.JsCallable>] _function: 'fn) : Member<'brand> =
    failwith "QuoteLang marker"

let property
    (_name: Name)
    (_value: Value)
    (_writable: bool)
    (_enumerable: bool)
    (_configurable: bool)
    : Member<'brand> =
    failwith "QuoteLang marker"

let frozen (_name: Name) (_value: Value) : Member<'brand> =
    failwith "QuoteLang marker"

let set (_name: Name) (_value: Value) (_object: Object<'brand>) : Object<'brand> =
    failwith "QuoteLang marker"

let setMethod (_name: Name) ([<Js.QuoteLang.QuoteLang.JsCallable>] _function: 'fn) (_object: Object<'brand>) : Object<'brand> =
    failwith "QuoteLang marker"

let setNamedMethod
    (_name: Name)
    (_functionName: Name)
    ([<Js.QuoteLang.QuoteLang.JsCallable>] _function: 'fn)
    (_object: Object<'brand>)
    : Object<'brand> =
    failwith "QuoteLang marker"

let publishGlobal (_name: Name) (_object: Object<'brand>) : Object<'brand> =
    failwith "QuoteLang marker"

let ofPrototype (_prototype: Prototype<'brand>) : Object<'brand> =
    failwith "QuoteLang marker"

let asPrototype (_object: Object<'brand>) : Prototype<'brand> =
    failwith "QuoteLang marker"

let defineProperty
    (_name: Name)
    (_value: Value)
    (_writable: bool)
    (_enumerable: bool)
    (_configurable: bool)
    (_object: Object<'brand>)
    : Object<'brand> =
    failwith "QuoteLang marker"

let defineData (_name: Name) (_value: Value) (_object: Object<'brand>) : Object<'brand> =
    failwith "QuoteLang marker"

let defineMethod (_name: Name) ([<Js.QuoteLang.QuoteLang.JsCallable>] _function: 'fn) (_object: Object<'brand>) : Object<'brand> =
    failwith "QuoteLang marker"

let defineNamedMethod
    (_name: Name)
    (_functionName: Name)
    ([<Js.QuoteLang.QuoteLang.JsCallable>] _function: 'fn)
    (_object: Object<'brand>)
    : Object<'brand> =
    failwith "QuoteLang marker"

let defineFrozen (_name: Name) (_value: Value) (_object: Object<'brand>) : Object<'brand> =
    failwith "QuoteLang marker"

let defineAccessor
    (_name: Name)
    (_getter: Value)
    (_setter: Value)
    (_enumerable: bool)
    (_configurable: bool)
    (_object: Object<'brand>)
    : Object<'brand> =
    failwith "QuoteLang marker"

let defineGetter
    (_name: Name)
    (_getter: Value)
    (_enumerable: bool)
    (_configurable: bool)
    (_object: Object<'brand>)
    : Object<'brand> =
    failwith "QuoteLang marker"

let defineSetter
    (_name: Name)
    (_setter: Value)
    (_enumerable: bool)
    (_configurable: bool)
    (_object: Object<'brand>)
    : Object<'brand> =
    failwith "QuoteLang marker"
