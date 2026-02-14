/// Prelude loader - compiles and runs prelude.js to initialize global objects
/// The prelude has access to __ builtins that user code cannot access
module Js.Runtime.Prelude

open System
open System.IO
open Js.Lang.Parser
open Js.Compile.JsToIR
open Js.Compile.Compile
open Js.Runtime.NetRuntime

/// The prelude JavaScript source
/// Defines global objects that user code can access
/// Methods delegate to __ builtins compiled as native intrinsics
let private preludeSource = """
var Array = {
    isArray: function(x) { return $arr_is_array(x); },
    from: function(arr, mapFn) {
        if (mapFn) {
            var result = [];
            for (var i = 0; i < arr.length; i++) {
                result.push(mapFn(arr[i]));
            }
            return result;
        }
        var result2 = [];
        for (var j = 0; j < arr.length; j++) {
            result2.push(arr[j]);
        }
        return result2;
    },
    of: function(...args) { return args; }
};

var Math = {
    PI: 3,
    E: 3,
    LN2: 1,
    LN10: 2,
    LOG2E: 1,
    LOG10E: 0,
    SQRT2: 1,
    SQRT1_2: 1,
    abs: function(x) { return $math_abs(x); },
    floor: function(x) { return $math_floor(x); },
    ceil: function(x) { return $math_ceil(x); },
    round: function(x) { return $math_round(x); },
    max: function(a, b) { return a > b ? a : b; },
    min: function(a, b) { return a < b ? a : b; },
    trunc: function(x) { return x > 0 ? $math_floor(x) : $math_ceil(x); },
    sign: function(x) { return x > 0 ? 1 : (x < 0 ? -1 : 0); },
    random: function() { return $math_random(0); },
    pow: function(x, y) { return $math_pow(x, y); },
    sqrt: function(x) { return $math_sqrt(x); },
    log: function(x) { return $math_log(x); },
    log2: function(x) { return $math_log2(x); },
    log10: function(x) { return $math_log10(x); },
    exp: function(x) { return $math_exp(x); },
    sin: function(x) { return $math_sin(x); },
    cos: function(x) { return $math_cos(x); },
    tan: function(x) { return $math_tan(x); },
    cbrt: function(x) { return $math_cbrt(x); },
    atan2: function(y, x) { return $math_atan2(y, x); },
    hypot: function(a, b) { return $math_hypot(a, b); }
};

var Number = {
    isNaN: function(x) { return $number_isNaN(x); },
    isFinite: function(x) { return $number_isFinite(x); },
    isInteger: function(x) { return $number_isInteger(x); },
    parseInt: function(s) { return $parseInt(s); },
    parseFloat: function(s) { return $to_number(s); },
    MAX_SAFE_INTEGER: 9007199254740991,
    MIN_SAFE_INTEGER: -9007199254740991,
    EPSILON: 0,
    NaN: 0,
    POSITIVE_INFINITY: 0,
    NEGATIVE_INFINITY: 0
};

var String = {
    fromCharCode: function(code) { return $str_fromCharCode(code); },
    fromCodePoint: function(code) { return $str_fromCharCode(code); }
};

var Object = {
    keys: function(obj) { return $obj_keys_enum(obj); },
    values: function(obj) { return $obj_values(obj); },
    entries: function(obj) { return $obj_entries(obj); },
    assign: function(target, source) { return $obj_assign(target, source); },
    defineProperty: function(obj, key, desc) {
        var value = desc.value;
        $obj_set_prop(obj, key, value);
        var w = desc.writable;
        var e = desc.enumerable;
        var c = desc.configurable;
        var flags = 0;
        if (w === undefined || w) flags = flags + 1;
        if (e === undefined || e) flags = flags + 2;
        if (c === undefined || c) flags = flags + 4;
        $obj_set_prop_flags(obj, key, flags);
        return obj;
    },
    getPrototypeOf: function(obj) { return $obj_get_prototype(obj); },
    getOwnPropertyDescriptor: function(obj, key) {
        var flags = $obj_get_prop_flags(obj, key);
        if (flags === -1) return undefined;
        var value = $obj_get_by_name(obj, key);
        return {
            value: value,
            writable: (flags & 1) !== 0,
            enumerable: (flags & 2) !== 0,
            configurable: (flags & 4) !== 0
        };
    },
    getOwnPropertyNames: function(obj) { return $obj_keys(obj); },
    create: function(proto) { return $obj_create(proto); },
    freeze: function(obj) { return obj; },
    seal: function(obj) { return obj; },
    isFrozen: function(obj) { return false; },
    isSealed: function(obj) { return false; },
    prototype: {
        hasOwnProperty: function(key) {
            var self = $this_arg();
            return $obj_get_prop_flags(self, key) !== -1;
        },
        toString: function() {
            var self = $this_arg();
            return $obj_tostring_tag(self);
        },
        propertyIsEnumerable: function(key) {
            var self = $this_arg();
            var flags = $obj_get_prop_flags(self, key);
            if (flags === -1) return false;
            return (flags & 2) !== 0;
        },
        isPrototypeOf: function(obj) {
            var self = $this_arg();
            var proto = Object.getPrototypeOf(obj);
            while (proto !== null && proto !== undefined) {
                if (proto === self) return true;
                proto = Object.getPrototypeOf(proto);
            }
            return false;
        },
        valueOf: function() {
            return $this_arg();
        }
    }
};

var __FunctionProto = {
    call: function(thisArg, ...callArgs) {
        var fn = $this_arg();
        return $fn_apply(fn, thisArg, callArgs);
    },
    apply: function(thisArg, argsArray) {
        var fn = $this_arg();
        return $fn_apply(fn, thisArg, argsArray);
    },
    bind: function(thisArg, ...boundArgs) {
        var fn = $this_arg();
        return function(...innerArgs) {
            var callArgs = [];
            for (var j = 0; j < boundArgs.length; j++) {
                callArgs.push(boundArgs[j]);
            }
            for (var k = 0; k < innerArgs.length; k++) {
                callArgs.push(innerArgs[k]);
            }
            return $fn_apply(fn, thisArg, callArgs);
        };
    }
};

var JSON = {
    stringify: function(x) { return $json_stringify(x); },
    parse: function(s) { return $json_parse(s); }
};

var console = {
    log: function(...args) {
        for (var i = 0; i < args.length; i++) {
            if (i > 0) { $console_log_space(0); }
            $console_log_val(args[i]);
        }
        $console_log_newline(0);
    },
    warn: function(...args) {
        for (var i = 0; i < args.length; i++) {
            if (i > 0) { $console_log_space(0); }
            $console_log_val(args[i]);
        }
        $console_log_newline(0);
    },
    error: function(...args) {
        for (var i = 0; i < args.length; i++) {
            if (i > 0) { $console_log_space(0); }
            $console_log_val(args[i]);
        }
        $console_log_newline(0);
    }
};

var Date = {
    now: function() { return $date_now(0); }
};

var Symbol = {
    iterator: $symbol_wellknown(1),
    toPrimitive: $symbol_wellknown(2),
    toStringTag: $symbol_wellknown(3),
    hasInstance: $symbol_wellknown(4)
};

var isNaN = function(x) { return $number_isNaN(x); };
var isFinite = function(x) { return $number_isFinite(x); };
var parseInt = function(s) { return $parseInt(s); };
var parseFloat = function(s) { return $to_number(s); };

var Promise = {
    resolve: function(value) {
        var p = $promise_create(0);
        $promise_resolve(p, value);
        return p;
    },
    reject: function(reason) {
        var p = $promise_create(0);
        $promise_reject(p, reason);
        return p;
    }
};

var Function = function(a, b, c, d) {
    var args = [];
    if (typeof a !== "undefined") args.push(a);
    if (typeof b !== "undefined") args.push(b);
    if (typeof c !== "undefined") args.push(c);
    if (typeof d !== "undefined") args.push(d);
    return $dyn_compile(args);
};

var Error = function(msg) { return {name: "Error", message: msg || ""}; };
var TypeError = function(msg) { return {name: "TypeError", message: msg || ""}; };
var RangeError = function(msg) { return {name: "RangeError", message: msg || ""}; };
var SyntaxError = function(msg) { return {name: "SyntaxError", message: msg || ""}; };
var ReferenceError = function(msg) { return {name: "ReferenceError", message: msg || ""}; };
var URIError = function(msg) { return {name: "URIError", message: msg || ""}; };
var EvalError = function(msg) { return {name: "EvalError", message: msg || ""}; };

var __compiledCount = function() { return $lazy_compiled_count(); };

var __globals = {
    Array: Array,
    Math: Math,
    Number: Number,
    String: String,
    Object: Object,
    Symbol: Symbol,
    JSON: JSON,
    console: console,
    Date: Date,
    Promise: Promise,
    Function: Function,
    Error: Error,
    TypeError: TypeError,
    RangeError: RangeError,
    SyntaxError: SyntaxError,
    ReferenceError: ReferenceError,
    URIError: URIError,
    EvalError: EvalError,
    isNaN: isNaN,
    isFinite: isFinite,
    parseInt: parseInt,
    parseFloat: parseFloat,
    __FunctionProto: __FunctionProto,
    __compiledCount: __compiledCount
};
__globals
"""

/// Compiled prelude state
type PreludeState = {
    /// Array constructor/prototype
    ArrayConstructor: int64
    ArrayPrototype: int64
    /// Promise constructor
    PromiseConstructor: int64
    /// Math object
    MathObject: int64
}

/// Helper to set a float property on a global object
let private setGlobalFloatProp (globalName: string) (propName: string) (value: float) =
    match Js.Runtime.NetRuntime.tryGetGlobal globalName with
    | Some addr ->
        let ptr = nativeint (Js.Value.Tagged.heapAbsolute (int32 addr))
        let numValue = Js.Runtime.Heap.allocNumber value
        Js.Object.JsObject.setProperty ptr propName numValue |> ignore
    | None -> ()

/// Load and compile the prelude
/// Returns the global bindings created by the prelude
let load (jit: Js.Asm.Jit.JitCompiler) : unit =
    // Parse and analyze
    let ast = Js.Lang.Parser.parse preludeSource

    // Compile with builtin access ($ syntax → EBuiltinCall rewrite)
    let func = compilePrelude jit preludeSource

    // Run to initialize globals - returns the __globals object
    let result = runWithHeap func

    // Check what we got back (raw 32-bit tagged value in int64)
    let tag = result &&& 7L

    if tag = 0L && result <> 0L then
        // Got the globals object - convert heap offset to absolute pointer
        let globalsPtr = nativeint (Js.Compile.Compile.jitValueToAbsolute result)

        // Helper to get property value
        let getGlobalProp name =
            let value = Js.Object.JsObject.getProperty globalsPtr name
            int64 value.Bits

        // Extract and register each global object
        let globalNames = ["Math"; "Array"; "Object"; "Number"; "String";
                           "Symbol"; "JSON"; "console"; "Date"; "Promise";
                           "Function"; "Error"; "TypeError"; "RangeError";
                           "SyntaxError"; "ReferenceError"; "URIError"; "EvalError";
                           "isNaN"; "isFinite"; "parseInt"; "parseFloat";
                           "__compiledCount"]
        let mutable registered = 0
        for name in globalNames do
            let value = getGlobalProp name
            if int32 value <> Js.Value.Tagged.jsUndefined then
                Js.Runtime.NetRuntime.setGlobal name value
                registered <- registered + 1

        // Set Math constants to actual float values (JIT uses integer placeholders)
        setGlobalFloatProp "Math" "PI" System.Math.PI
        setGlobalFloatProp "Math" "E" System.Math.E
        setGlobalFloatProp "Math" "LN2" (System.Math.Log 2.0)
        setGlobalFloatProp "Math" "LN10" (System.Math.Log 10.0)
        setGlobalFloatProp "Math" "LOG2E" (System.Math.Log(System.Math.E, 2.0))
        setGlobalFloatProp "Math" "LOG10E" (System.Math.Log10 System.Math.E)
        setGlobalFloatProp "Math" "SQRT2" (System.Math.Sqrt 2.0)
        setGlobalFloatProp "Math" "SQRT1_2" (System.Math.Sqrt 0.5)

        // Set Number constants to actual float values
        setGlobalFloatProp "Number" "MAX_SAFE_INTEGER" 9007199254740991.0
        setGlobalFloatProp "Number" "MIN_SAFE_INTEGER" -9007199254740991.0
        setGlobalFloatProp "Number" "EPSILON" 2.220446049250313e-16
        setGlobalFloatProp "Number" "NaN" System.Double.NaN
        setGlobalFloatProp "Number" "POSITIVE_INFINITY" System.Double.PositiveInfinity
        setGlobalFloatProp "Number" "NEGATIVE_INFINITY" System.Double.NegativeInfinity

        // Set NaN and Infinity as global bindings
        let nanValue = Js.Runtime.Heap.allocNumber System.Double.NaN
        Js.Runtime.NetRuntime.setGlobal "NaN" (int64 nanValue.Bits)
        let infValue = Js.Runtime.Heap.allocNumber System.Double.PositiveInfinity
        Js.Runtime.NetRuntime.setGlobal "Infinity" (int64 infValue.Bits)

        // Store Function.prototype address in RuntimeContext for IC slow path
        let fnProtoValue = getGlobalProp "__FunctionProto"
        if int32 fnProtoValue <> Js.Value.Tagged.jsUndefined && (fnProtoValue &&& 7L) = 0L then
            Js.Runtime.Context.writeCtx64 (int Js.Runtime.Context.ContextOffsets.FunctionProtoAddr) fnProtoValue
            printfn "  Function.prototype stored at offset %d" fnProtoValue

        // Populate globalThis with all registered globals
        // globalThis is the object at ContextOffsets.GlobalThis
        for name in globalNames do
            match Js.Runtime.NetRuntime.tryGetGlobal name with
            | Some value ->
                Js.Runtime.NetRuntime.setGlobalProperty name value
            | None -> ()
        // Also set NaN, Infinity, undefined on globalThis
        Js.Runtime.NetRuntime.setGlobalProperty "NaN" (int64 nanValue.Bits)
        Js.Runtime.NetRuntime.setGlobalProperty "Infinity" (int64 infValue.Bits)
        Js.Runtime.NetRuntime.setGlobalProperty "undefined" (int64 Js.Value.Tagged.jsUndefined)
        // Set globalThis as its own property and register it as a global
        let globalThisOff = Js.Runtime.NetRuntime.getGlobalThis()
        Js.Runtime.NetRuntime.setGlobalProperty "globalThis" globalThisOff
        Js.Runtime.NetRuntime.setGlobal "globalThis" globalThisOff
        // Set self and global as aliases for globalThis (needed by lodash/UMD modules)
        Js.Runtime.NetRuntime.setGlobalProperty "self" globalThisOff
        Js.Runtime.NetRuntime.setGlobal "self" globalThisOff
        Js.Runtime.NetRuntime.setGlobalProperty "global" globalThisOff
        Js.Runtime.NetRuntime.setGlobal "global" globalThisOff

        printfn "  Prelude loaded (%d globals)" registered
    else
        printfn "  Prelude failed to return globals object (tag=%d)" tag

/// Check if a name is a global (defined by prelude)
let isGlobal (name: string) : bool =
    match name with
    | "Array" | "Promise" | "Math" | "Object" | "console" -> true
    | "parseInt" | "parseFloat" | "Number" | "String" | "Symbol" | "Function" -> true
    | "JSON" | "Date" | "isNaN" | "isFinite" -> true
    | "Error" | "TypeError" | "RangeError" | "SyntaxError" -> true
    | "ReferenceError" | "URIError" | "EvalError" -> true
    | "NaN" | "Infinity" -> true
    | "undefined" | "null" | "true" | "false" -> true
    | "globalThis" | "self" | "global" -> true
    | "__compiledCount" -> true
    | _ -> false
