// JavaScript Prelude
// Loaded at startup with access to __ builtin functions
// User code CANNOT access __ builtins directly

// ============================================================================
// Global Objects
// ============================================================================

var globalThis = {};

// ============================================================================
// Object
// ============================================================================

var Object = {};

Object.keys = function(obj) {
    // TODO: implement with __obj_keys builtin
    return [];
};

Object.values = function(obj) {
    // TODO: implement with __obj_values builtin
    return [];
};

// ============================================================================
// Array
// ============================================================================

var __setArrayProto = function(arr) {
    if (typeof Object === "function" && typeof Object.setPrototypeOf === "function") {
        Object.setPrototypeOf(arr, Array.prototype);
    } else {
        arr.__proto__ = Array.prototype;
    }
    return arr;
};

var Array = function Array() {
    if (arguments.length === 1 && typeof arguments[0] === "number") {
        return __setArrayProto(__arr_alloc(arguments[0] >>> 0));
    }
    var arr = __setArrayProto(__arr_alloc(0));
    for (var i = 0; i < arguments.length; i = i + 1) {
        __arr_push(arr, arguments[i]);
    }
    return arr;
};

// Array constructor - creates a new array
Array.of = function() {
    var len = arguments.length;
    var arr = __setArrayProto(__arr_alloc(len));
    for (var i = 0; i < len; i = i + 1) {
        __arr_set(arr, i, arguments[i]);
    }
    return arr;
};

Array.isArray = function(value) {
    // Check if value is an array by checking heap tag
    if (__is_heap(value)) {
        return __arr_shape(value) === 0 || __arr_shape(value) === 1;
    }
    return false;
};

// Array.prototype methods
Array.prototype = (typeof __ArrayProto !== "undefined") ? __ArrayProto : {};

Array.prototype.push = function() {
    for (var __i = 0; __i < arguments.length; __i++) {
        __arr_push(this, arguments[__i]);
    }
    return __arr_len(this);
};

Array.prototype.pop = function() {
    return __arr_pop(this);
};

Array.prototype.length = 0; // Getter will be handled specially

Array.prototype.map = function(callback) {
    var len = __arr_len(this);
    var result = __setArrayProto(__arr_alloc(len));
    for (var i = 0; i < len; i = i + 1) {
        var elem = __arr_get(this, i);
        var mapped = callback(elem, i, this);
        __arr_set(result, i, mapped);
    }
    return result;
};

Array.prototype.filter = function(callback) {
    var len = __arr_len(this);
    var result = __setArrayProto(__arr_alloc(0));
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
    if (acc === undefined && len > 0) {
        acc = __arr_get(this, 0);
        startIdx = 1;
    }
    for (var i = startIdx; i < len; i = i + 1) {
        acc = callback(acc, __arr_get(this, i), i, this);
    }
    return acc;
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

Array.prototype.findIndex = function(callback) {
    var len = __arr_len(this);
    for (var i = 0; i < len; i = i + 1) {
        if (callback(__arr_get(this, i), i, this)) {
            return i;
        }
    }
    return -1;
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

Array.prototype.join = function(separator) {
    if (separator === undefined) {
        separator = ",";
    }
    var len = __arr_len(this);
    if (len === 0) {
        return "";
    }
    var result = "" + __arr_get(this, 0);
    for (var i = 1; i < len; i = i + 1) {
        result = result + separator + __arr_get(this, i);
    }
    return result;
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
    var result = __setArrayProto(__arr_alloc(newLen));
    for (var i = 0; i < newLen; i = i + 1) {
        __arr_set(result, i, __arr_get(this, start + i));
    }
    return result;
};

Array.prototype.concat = function() {
    var result = __setArrayProto(__arr_alloc(0));
    var thisLen = __arr_len(this);
    for (var i = 0; i < thisLen; i = i + 1) {
        __arr_push(result, __arr_get(this, i));
    }
    for (var j = 0; j < arguments.length; j = j + 1) {
        var arg = arguments[j];
        if (Array.isArray(arg)) {
            var argLen = __arr_len(arg);
            for (var k = 0; k < argLen; k = k + 1) {
                __arr_push(result, __arr_get(arg, k));
            }
        } else {
            __arr_push(result, arg);
        }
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

// ============================================================================
// Promise
// ============================================================================
// Promise uses privileged builtins because:
// 1. resolve/reject must only be callable once (OneShot semantics)
// 2. Internal state must not be accessible to user code
// 3. Continuation must be properly managed for async/await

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
// Console (basic)
// ============================================================================

var console = {};

console.log = function() {
    // TODO: implement with __console_log builtin
};

// ============================================================================
// Math
// ============================================================================

var Math = {};

Math.floor = function(x) {
    // For integers, just return the value
    // TODO: implement properly for floats
    return x;
};

Math.ceil = function(x) {
    return x;
};

Math.round = function(x) {
    return x;
};

Math.abs = function(x) {
    if (x < 0) return -x;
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

// ============================================================================
// Export to globalThis
// ============================================================================

globalThis.Object = Object;
globalThis.Array = Array;
globalThis.Promise = Promise;
globalThis.console = console;
globalThis.Math = Math;
globalThis.undefined = undefined;
globalThis.null = null;
globalThis.true = true;
globalThis.false = false;
