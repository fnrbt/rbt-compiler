/// Global objects (Array, Object, Function, etc.)
module Js.Runtime.Globals

open Js.Value.Tagged
open Js.Runtime.Heap
open Js.Object.JsObject

/// Slot index for __proto__ (always slot 0)
[<Literal>]
let PROTO_SLOT = 0

/// Global objects table
type GlobalsTable = {
    /// Object.prototype (root of prototype chain)
    ObjectPrototype: nativeint
    /// Function.prototype
    FunctionPrototype: nativeint
    /// Array constructor
    Array: nativeint
    /// Array.prototype object
    ArrayPrototype: nativeint
}

/// Create a builtin function value from a BuiltinId
let private ofBuiltin (builtinId: Js.Interp.NetBuiltins.BuiltinId) : JsValue =
    ofFunctionId (int32 builtinId)

/// Set prototype of an object (write to slot 0)
let setPrototype (objPtr: nativeint) (protoPtr: nativeint) =
    writeSlot objPtr PROTO_SLOT (ofObject protoPtr)

/// Get prototype of an object (read from slot 0)
let getPrototype (objPtr: nativeint) : nativeint =
    let value = readSlot objPtr PROTO_SLOT
    if value.IsObject then value.ToPointer() else 0n

/// Initialize global objects
let init () : GlobalsTable =
    // ====================================================================
    // Object.prototype - root of prototype chain
    // Its __proto__ is null (end of chain)
    // ====================================================================
    let objectProto = allocObject()
    // Object.prototype.__proto__ = null (use 0n for null)
    writeSlot objectProto PROTO_SLOT (Null())

    // Add Object.prototype methods
    setProperty objectProto "hasOwnProperty" (ofBuiltin Js.Interp.NetBuiltins.BuiltinId.ObjectHasOwnProperty) |> ignore
    setProperty objectProto "toString" (ofBuiltin Js.Interp.NetBuiltins.BuiltinId.ObjectToString) |> ignore

    // ====================================================================
    // Function.prototype - prototype for all functions
    // Function.prototype.__proto__ = Object.prototype
    // ====================================================================
    let functionProto = allocObject()
    setPrototype functionProto objectProto

    // Add Function.prototype methods (call, apply, bind - if implemented)
    // setProperty functionProto "call" ... etc

    // ====================================================================
    // Array.prototype - prototype for arrays
    // Array.prototype.__proto__ = Object.prototype
    // ====================================================================
    let arrayProto = allocObject()
    setPrototype arrayProto objectProto

    // Populate Array.prototype with builtin methods
    // Each method is a function value containing the builtin ID
    setProperty arrayProto "push" (ofBuiltin Js.Interp.NetBuiltins.BuiltinId.ArrayPush) |> ignore
    setProperty arrayProto "pop" (ofBuiltin Js.Interp.NetBuiltins.BuiltinId.ArrayPop) |> ignore
    setProperty arrayProto "shift" (ofBuiltin Js.Interp.NetBuiltins.BuiltinId.ArrayShift) |> ignore
    setProperty arrayProto "unshift" (ofBuiltin Js.Interp.NetBuiltins.BuiltinId.ArrayUnshift) |> ignore
    setProperty arrayProto "indexOf" (ofBuiltin Js.Interp.NetBuiltins.BuiltinId.ArrayIndexOf) |> ignore
    setProperty arrayProto "includes" (ofBuiltin Js.Interp.NetBuiltins.BuiltinId.ArrayIncludes) |> ignore
    setProperty arrayProto "join" (ofBuiltin Js.Interp.NetBuiltins.BuiltinId.ArrayJoin) |> ignore
    setProperty arrayProto "slice" (ofBuiltin Js.Interp.NetBuiltins.BuiltinId.ArraySlice) |> ignore
    setProperty arrayProto "reverse" (ofBuiltin Js.Interp.NetBuiltins.BuiltinId.ArrayReverse) |> ignore

    // ====================================================================
    // Array constructor
    // Array.__proto__ = Function.prototype (Array is a function)
    // ====================================================================
    let arrayObj = allocObject()
    setPrototype arrayObj functionProto

    // Link Array.prototype to Array
    setProperty arrayObj "prototype" (ofObject arrayProto) |> ignore

    {
        ObjectPrototype = objectProto
        FunctionPrototype = functionProto
        Array = arrayObj
        ArrayPrototype = arrayProto
    }

/// Get Object.prototype from globals
let getObjectPrototype (globals: GlobalsTable) =
    globals.ObjectPrototype

/// Get Function.prototype from globals
let getFunctionPrototype (globals: GlobalsTable) =
    globals.FunctionPrototype

/// Get Array.prototype from globals
let getArrayPrototype (globals: GlobalsTable) =
    globals.ArrayPrototype

/// Allocate a new object with the given prototype
let allocObjectWithProto (protoPtr: nativeint) : nativeint =
    let objPtr = allocObject()
    setPrototype objPtr protoPtr
    objPtr

/// Allocate a new plain object (with Object.prototype)
let allocPlainObject (globals: GlobalsTable) : nativeint =
    allocObjectWithProto globals.ObjectPrototype

/// Allocate a new array (with Array.prototype)
let allocArrayObject (globals: GlobalsTable) : nativeint =
    allocObjectWithProto globals.ArrayPrototype
