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
    isArray: function(x) { return __arr_is_array(x); },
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
    of: function() { return []; }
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
    abs: function(x) { return __math_abs(x); },
    floor: function(x) { return __math_floor(x); },
    ceil: function(x) { return __math_ceil(x); },
    round: function(x) { return __math_round(x); },
    max: function(a, b) { return a > b ? a : b; },
    min: function(a, b) { return a < b ? a : b; },
    trunc: function(x) { return x > 0 ? __math_floor(x) : __math_ceil(x); },
    sign: function(x) { return x > 0 ? 1 : (x < 0 ? -1 : 0); },
    random: function() { return 0; },
    pow: function(x, y) { return __math_pow(x, y); },
    sqrt: function(x) { return __math_sqrt(x); },
    log: function(x) { return __math_log(x); },
    log2: function(x) { return __math_log2(x); },
    log10: function(x) { return __math_log10(x); },
    exp: function(x) { return __math_exp(x); },
    sin: function(x) { return __math_sin(x); },
    cos: function(x) { return __math_cos(x); },
    tan: function(x) { return __math_tan(x); },
    cbrt: function(x) { return __math_cbrt(x); },
    atan2: function(y, x) { return __math_atan2(y, x); },
    hypot: function(a, b) { return __math_hypot(a, b); }
};

var Number = {
    isNaN: function(x) { return __number_isNaN(x); },
    isFinite: function(x) { return __number_isFinite(x); },
    isInteger: function(x) { return __number_isInteger(x); },
    parseInt: function(s) { return __parseInt(s); },
    parseFloat: function(s) { return __to_number(s); },
    MAX_SAFE_INTEGER: 9007199254740991,
    MIN_SAFE_INTEGER: -9007199254740991,
    EPSILON: 0,
    NaN: 0,
    POSITIVE_INFINITY: 0,
    NEGATIVE_INFINITY: 0
};

var String = {
    fromCharCode: function(code) { return __str_fromCharCode(code); },
    fromCodePoint: function(code) { return __str_fromCharCode(code); }
};

var Object = {
    keys: function(obj) { return __obj_keys(obj); },
    values: function(obj) { return __obj_values(obj); },
    entries: function(obj) { return __obj_entries(obj); },
    assign: function(target, source) { return __obj_assign(target, source); }
};

var JSON = {
    stringify: function(x) { return __to_string(x); },
    parse: function(s) { return __parseInt(s); }
};

var console = {
    log: function() {},
    warn: function() {},
    error: function() {}
};

var Date = {
    now: function() { return 0; }
};

var isNaN = function(x) { return __number_isNaN(x); };
var isFinite = function(x) { return __number_isFinite(x); };
var parseInt = function(s) { return __parseInt(s); };
var parseFloat = function(s) { return __to_number(s); };

var __globals = {
    Array: Array,
    Math: Math,
    Number: Number,
    String: String,
    Object: Object,
    JSON: JSON,
    console: console,
    Date: Date,
    isNaN: isNaN,
    isFinite: isFinite,
    parseInt: parseInt,
    parseFloat: parseFloat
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

    // Compile with builtin access
    let func = compileWithFunctions jit preludeSource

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
                           "JSON"; "console"; "Date";
                           "isNaN"; "isFinite"; "parseInt"; "parseFloat"]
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

        printfn "  Prelude loaded (%d globals)" registered
    else
        printfn "  Prelude failed to return globals object (tag=%d)" tag

/// Check if a name is a global (defined by prelude)
let isGlobal (name: string) : bool =
    match name with
    | "Array" | "Promise" | "Math" | "Object" | "console" -> true
    | "parseInt" | "parseFloat" | "Number" | "String" -> true
    | "JSON" | "Date" | "isNaN" | "isFinite" -> true
    | "NaN" | "Infinity" -> true
    | "undefined" | "null" | "true" | "false" -> true
    | "globalThis" -> true
    | _ -> false
