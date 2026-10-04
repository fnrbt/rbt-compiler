/// QuoteLang class/prototype helpers for runtime code.
///
/// These are marker functions. QuoteLang lowering maps them to JIT-side object
/// and property operations. The host does not construct prototypes, install
/// methods, or inspect JS values for this path.
module Js.QuoteLang.JsClass

open Js.QuoteLang.JsHeap

[<Struct>]
type Prototype<'brand> = private Prototype of Value

[<Struct>]
type Instance<'brand> = private Instance of Value

[<Struct>]
type Class<'brand> = private Class of ctor: Value * prototype: Prototype<'brand>

let createPrototype<'brand> (_basePrototype: Value) : Prototype<'brand> =
    failwith "QuoteLang marker"

let prototypeValue (_prototype: Prototype<'brand>) : Value =
    failwith "QuoteLang marker"

let defineValue (_name: Name) (_value: Value) (_prototype: Prototype<'brand>) : Prototype<'brand> =
    failwith "QuoteLang marker"

let defineMethod (_name: Name) ([<Js.QuoteLang.QuoteLang.JsCallable>] _function: 'fn) (_prototype: Prototype<'brand>) : Prototype<'brand> =
    failwith "QuoteLang marker"

let defineNamedMethod
    (_name: Name)
    (_functionName: Name)
    ([<Js.QuoteLang.QuoteLang.JsCallable>] _function: 'fn)
    (_prototype: Prototype<'brand>)
    : Prototype<'brand> =
    failwith "QuoteLang marker"

let newInstance (_prototype: Prototype<'brand>) : Instance<'brand> =
    failwith "QuoteLang marker"

let instanceValue (_instance: Instance<'brand>) : Value =
    failwith "QuoteLang marker"

let defineClass<'brand, 'fn> (_name: Name) ([<Js.QuoteLang.QuoteLang.JsCallable>] _constructor: 'fn) (_basePrototype: Value) : Class<'brand> =
    failwith "QuoteLang marker"

let defineNamedClass<'brand, 'fn>
    (_name: Name)
    (_functionName: Name)
    ([<Js.QuoteLang.QuoteLang.JsCallable>] _constructor: 'fn)
    (_basePrototype: Value)
    : Class<'brand> =
    failwith "QuoteLang marker"

let classConstructor (_classHandle: Class<'brand>) : Value =
    failwith "QuoteLang marker"

let classPrototype (_classHandle: Class<'brand>) : Prototype<'brand> =
    failwith "QuoteLang marker"

let defineClassValue (_name: Name) (_value: Value) (_classHandle: Class<'brand>) : Class<'brand> =
    failwith "QuoteLang marker"

let defineClassMethod (_name: Name) ([<Js.QuoteLang.QuoteLang.JsCallable>] _function: 'fn) (_classHandle: Class<'brand>) : Class<'brand> =
    failwith "QuoteLang marker"

let defineNamedClassMethod
    (_name: Name)
    (_functionName: Name)
    ([<Js.QuoteLang.QuoteLang.JsCallable>] _function: 'fn)
    (_classHandle: Class<'brand>)
    : Class<'brand> =
    failwith "QuoteLang marker"

let defineStaticValue (_name: Name) (_value: Value) (_classHandle: Class<'brand>) : Class<'brand> =
    failwith "QuoteLang marker"

let defineStaticMethod (_name: Name) ([<Js.QuoteLang.QuoteLang.JsCallable>] _function: 'fn) (_classHandle: Class<'brand>) : Class<'brand> =
    failwith "QuoteLang marker"

let defineNamedStaticMethod
    (_name: Name)
    (_functionName: Name)
    ([<Js.QuoteLang.QuoteLang.JsCallable>] _function: 'fn)
    (_classHandle: Class<'brand>)
    : Class<'brand> =
    failwith "QuoteLang marker"

let newClassInstance (_classHandle: Class<'brand>) : Instance<'brand> =
    failwith "QuoteLang marker"
