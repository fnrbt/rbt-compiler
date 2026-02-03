/// Prelude loader - compiles and runs prelude.js to initialize global objects
/// The prelude has access to __ builtins that user code cannot access
module Js.Runtime.Prelude

open System
open System.IO
open Js.Lang.Parser
open Js.Compile.JsToIR
open Js.Compile.Compile
open Js.Runtime.Builtins

/// The prelude JavaScript source
/// Defines Array, Object, Promise, Math, console, etc.
let private preludeSource = """
// JavaScript Prelude - defines global objects using builtins

// ============================================================================
// Array
// ============================================================================

var Array = {};

Array.isArray = function(value) {
    var tag = value & 7;
    if (tag !== 0) return false;
    if (value === 0) return false;
    var objTag = __arr_shape(value);
    return objTag === 0 || objTag === 1;
};

Array.prototype = {};

Array.prototype.push = function(value) {
    __arr_push(this, value);
    return __arr_len(this);
};

Array.prototype.pop = function() {
    return __arr_pop(this);
};

Array.prototype.map = function(callback) {
    var len = __arr_len(this);
    var result = __arr_alloc(len);
    for (var i = 0; i < len; i = i + 1) {
        var elem = __arr_get(this, i);
        var mapped = callback(elem, i, this);
        __arr_set(result, i, mapped);
    }
    return result;
};

Array.prototype.filter = function(callback) {
    var len = __arr_len(this);
    var result = __arr_alloc(0);
    for (var i = 0; i < len; i = i + 1) {
        var elem = __arr_get(this, i);
        if (callback(elem, i, this)) {
            __arr_push(result, elem);
        }
    }
    return result;
};

Array.prototype.forEach = function(callback) {
    var len = __arr_len(this);
    for (var i = 0; i < len; i = i + 1) {
        callback(__arr_get(this, i), i, this);
    }
};

Array.prototype.reduce = function(callback, initialValue) {
    var len = __arr_len(this);
    var acc = initialValue;
    var startIdx = 0;
    if (acc === undefined) {
        if (len > 0) {
            acc = __arr_get(this, 0);
            startIdx = 1;
        }
    }
    for (var i = startIdx; i < len; i = i + 1) {
        acc = callback(acc, __arr_get(this, i), i, this);
    }
    return acc;
};

Array.prototype.indexOf = function(searchElement) {
    var len = __arr_len(this);
    for (var i = 0; i < len; i = i + 1) {
        if (__arr_get(this, i) === searchElement) {
            return i;
        }
    }
    return -1;
};

Array.prototype.includes = function(searchElement) {
    return this.indexOf(searchElement) !== -1;
};

Array.prototype.find = function(callback) {
    var len = __arr_len(this);
    for (var i = 0; i < len; i = i + 1) {
        var elem = __arr_get(this, i);
        if (callback(elem, i, this)) {
            return elem;
        }
    }
    return undefined;
};

Array.prototype.every = function(callback) {
    var len = __arr_len(this);
    for (var i = 0; i < len; i = i + 1) {
        if (!callback(__arr_get(this, i), i, this)) {
            return false;
        }
    }
    return true;
};

Array.prototype.some = function(callback) {
    var len = __arr_len(this);
    for (var i = 0; i < len; i = i + 1) {
        if (callback(__arr_get(this, i), i, this)) {
            return true;
        }
    }
    return false;
};

Array.prototype.slice = function(start, end) {
    var len = __arr_len(this);
    if (start === undefined) start = 0;
    if (end === undefined) end = len;
    if (start < 0) start = len + start;
    if (end < 0) end = len + end;
    if (start < 0) start = 0;
    if (end > len) end = len;
    var newLen = end - start;
    if (newLen < 0) newLen = 0;
    var result = __arr_alloc(newLen);
    for (var i = 0; i < newLen; i = i + 1) {
        __arr_set(result, i, __arr_get(this, start + i));
    }
    return result;
};

Array.prototype.reverse = function() {
    var len = __arr_len(this);
    var mid = len / 2;
    for (var i = 0; i < mid; i = i + 1) {
        var j = len - 1 - i;
        var temp = __arr_get(this, i);
        __arr_set(this, i, __arr_get(this, j));
        __arr_set(this, j, temp);
    }
    return this;
};

// ============================================================================
// Promise
// ============================================================================

var Promise = function(executor) {
    var promise = __promise_create();
    var resolve = function(value) {
        __promise_resolve(promise, value);
    };
    var reject = function(reason) {
        __promise_reject(promise, reason);
    };
    executor(resolve, reject);
    return promise;
};

Promise.resolve = function(value) {
    var promise = __promise_create();
    __promise_resolve(promise, value);
    return promise;
};

Promise.reject = function(reason) {
    var promise = __promise_create();
    __promise_reject(promise, reason);
    return promise;
};

// ============================================================================
// Math
// ============================================================================

var Math = {};

Math.abs = function(x) {
    if (x < 0) return 0 - x;
    return x;
};

Math.min = function(a, b) {
    if (a < b) return a;
    return b;
};

Math.max = function(a, b) {
    if (a > b) return a;
    return b;
};

// Return 0 to indicate success
0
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

/// Load and compile the prelude
/// Returns the global bindings created by the prelude
let load (jit: Js.Asm.Jit.JitCompiler) (registry: IntrinsicRegistry) : unit =
    printfn "Loading prelude..."

    // Parse the prelude source
    let ast = parse preludeSource

    // Compile with builtin access (prelude mode)
    let func = compilePreludeSource jit registry preludeSource

    // Run to initialize globals
    let result = runWithHeap func

    printfn "  Prelude loaded (result: %d)" result

/// Check if a name is a global (defined by prelude)
let isGlobal (name: string) : bool =
    match name with
    | "Array" | "Promise" | "Math" | "Object" | "console" -> true
    | "undefined" | "null" | "true" | "false" -> true
    | "globalThis" -> true
    | _ -> false
