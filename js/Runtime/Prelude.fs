/// Prelude loader - compiles and runs prelude.js to initialize global objects
/// The prelude has access to __ builtins that user code cannot access
module Js.Runtime.Prelude

open System
open System.IO
open Js.Lang.Parser
open Js.Compile.JsToHL
open Js.Compile.Compile
open Js.Runtime.NetRuntime

/// The prelude JavaScript source
/// Defines global objects that user code can access
/// Methods delegate to __ builtins compiled as native intrinsics
let private preludeSource = """
(function(g) {
var __ArrayProto = {};
__ArrayProto.push = function(...items) {
    var self = $this_arg();
    if ($arr_is_array(self)) {
        for (var pi = 0; pi < items.length; pi++) {
            $method_arr_push(self, items[pi]);
        }
    } else {
        // Proxy or array-like: use generic property access (goes through Proxy set trap)
        var len = self.length;
        if (len === undefined) len = 0;
        for (var pi = 0; pi < items.length; pi++) {
            self[len + pi] = items[pi];
        }
        self.length = len + items.length;
    }
    return self.length;
};
__ArrayProto.pop = function() {
    var self = $this_arg();
    if ($arr_is_array(self)) return $method_arr_pop(self);
    var len = self.length;
    if (len === 0 || len === undefined) return undefined;
    var val = self[len - 1];
    self.length = len - 1;
    return val;
};
__ArrayProto.shift = function() {
    var self = $this_arg();
    if ($arr_is_array(self)) return $method_arr_shift(self);
    var len = self.length;
    if (len === 0 || len === undefined) return undefined;
    var val = self[0];
    for (var i = 1; i < len; i++) self[i - 1] = self[i];
    self.length = len - 1;
    return val;
};
__ArrayProto.unshift = function(a, b, c, d, e) {
    var self = $this_arg();
    if ($arr_is_array(self)) {
        if (e !== undefined) { $method_arr_unshift(self, e); $method_arr_unshift(self, d); $method_arr_unshift(self, c); $method_arr_unshift(self, b); $method_arr_unshift(self, a); }
        else if (d !== undefined) { $method_arr_unshift(self, d); $method_arr_unshift(self, c); $method_arr_unshift(self, b); $method_arr_unshift(self, a); }
        else if (c !== undefined) { $method_arr_unshift(self, c); $method_arr_unshift(self, b); $method_arr_unshift(self, a); }
        else if (b !== undefined) { $method_arr_unshift(self, b); $method_arr_unshift(self, a); }
        else if (a !== undefined) { $method_arr_unshift(self, a); }
    } else {
        // Proxy or array-like: generic unshift
        var len = self.length;
        var argCount = arguments.length;
        for (var i = len - 1; i >= 0; i--) self[i + argCount] = self[i];
        for (var i = 0; i < argCount; i++) self[i] = arguments[i];
        self.length = len + argCount;
    }
    return self.length;
};
__ArrayProto.slice = function(start, end) {
    var self = $this_arg();
    var len = self.length;
    if (start === undefined) start = 0;
    if (start < 0) start = len + start;
    if (start < 0) start = 0;
    if (end === undefined) end = len;
    if (end < 0) end = len + end;
    if (end > len) end = len;
    if (!Array.isArray(self)) {
        // Array-like object: use property access
        var result = [];
        for (var i = start; i < end; i++) result.push(self[i]);
        return result;
    }
    return $method_arr_slice(self, start, end);
};
__ArrayProto.splice = function(start, deleteCount) {
    var self = $this_arg();
    var len = self.length;
    var s = start;
    if (s < 0) s = len + s;
    if (s < 0) s = 0;
    if (s > len) s = len;
    if (deleteCount === undefined) deleteCount = len - s;
    var dc = deleteCount;
    if (dc < 0) dc = 0;
    if (dc > len - s) dc = len - s;
    var items = [];
    var i = 2;
    while (i < arguments.length) {
        items[items.length] = arguments[i];
        i = i + 1;
    }
    var removed;
    if ($arr_is_array(self)) {
        removed = $method_arr_splice(self, s, dc);
    } else {
        // Proxy or array-like: use generic property access
        removed = [];
        for (var ri = 0; ri < dc; ri++) removed[ri] = self[s + ri];
        // Shift elements
        var insertCount = items.length;
        var delta = insertCount - dc;
        if (delta < 0) {
            for (i = s + dc; i < len; i++) self[i + delta] = self[i];
            self.length = len + delta;
        } else if (delta > 0) {
            for (i = len - 1; i >= s + dc; i--) self[i + delta] = self[i];
            self.length = len + delta;
        }
        for (i = 0; i < insertCount; i++) self[s + i] = items[i];
        return removed;
    }
    var insertCount = items.length;
    if (insertCount > 0) {
        var curLen = self.length;
        i = curLen - 1;
        while (i >= s) {
            self[i + insertCount] = self[i];
            i = i - 1;
        }
        i = 0;
        while (i < insertCount) {
            self[s + i] = items[i];
            i = i + 1;
        }
    }
    return removed;
};
__ArrayProto.join = function(sep) {
    var self = $this_arg();
    if (sep === undefined) sep = ",";
    var result = "";
    for (var ji = 0; ji < self.length; ji++) {
        if (ji > 0) result = result + sep;
        var item = self[ji];
        if (item !== null && item !== undefined) result = result + item;
    }
    return result;
};
__ArrayProto.reverse = function() { return $method_arr_reverse($this_arg()); };
__ArrayProto.sort = function(compareFn) {
    var self = $this_arg();
    var len = self.length;
    if (compareFn) {
        for (var si = 0; si < len; si++) {
            for (var sj = si + 1; sj < len; sj++) {
                if (compareFn(self[si], self[sj]) > 0) {
                    var tmp = self[si];
                    self[si] = self[sj];
                    self[sj] = tmp;
                }
            }
        }
        return self;
    }
    // Default: lexicographic string comparison per JS spec
    for (var si = 0; si < len; si++) {
        for (var sj = si + 1; sj < len; sj++) {
            if (("" + self[si]) > ("" + self[sj])) {
                var tmp = self[si];
                self[si] = self[sj];
                self[sj] = tmp;
            }
        }
    }
    return self;
};
__ArrayProto.indexOf = function(elem, fromIndex) {
    var self = $this_arg();
    var start = fromIndex !== undefined ? (fromIndex < 0 ? Math.max(self.length + fromIndex, 0) : fromIndex) : 0;
    for (var ii = start; ii < self.length; ii++) { if (self[ii] === elem) return ii; }
    return -1;
};
__ArrayProto.lastIndexOf = function(elem) {
    var self = $this_arg();
    for (var i = self.length - 1; i >= 0; i--) { if (self[i] === elem) return i; }
    return -1;
};
__ArrayProto.includes = function(elem) { return $method_arr_includes($this_arg(), elem); };
__ArrayProto.concat = function() {
    var result = $this_arg();
    for (var ci = 0; ci < arguments.length; ci++) {
        result = $method_arr_concat(result, arguments[ci]);
    }
    return result;
};
__ArrayProto.forEach = function(fn, thisArg) {
    var self = $this_arg();
    for (var fi = 0; fi < self.length; fi++) {
        if (fi in self) {
            if (thisArg !== undefined) fn.call(thisArg, self[fi], fi, self);
            else fn(self[fi], fi, self);
        }
    }
};
__ArrayProto.map = function(fn, thisArg) {
    var self = $this_arg();
    var res = [];
    for (var mi = 0; mi < self.length; mi++) {
        if (thisArg !== undefined) res.push(fn.call(thisArg, self[mi], mi, self));
        else res.push(fn(self[mi], mi, self));
    }
    return res;
};
__ArrayProto.filter = function(fn, thisArg) {
    var self = $this_arg();
    var res = [];
    for (var fi2 = 0; fi2 < self.length; fi2++) {
        var pass = thisArg !== undefined ? fn.call(thisArg, self[fi2], fi2, self) : fn(self[fi2], fi2, self);
        if (pass) { res.push(self[fi2]); }
    }
    return res;
};
__ArrayProto.reduce = function(fn, init) {
    var self = $this_arg();
    var acc = init;
    var ri = 0;
    if (acc === undefined) { acc = self[0]; ri = 1; }
    while (ri < self.length) { acc = fn(acc, self[ri], ri, self); ri = ri + 1; }
    return acc;
};
__ArrayProto.find = function(fn, thisArg) {
    var self = $this_arg();
    for (var fi3 = 0; fi3 < self.length; fi3++) {
        var match = thisArg !== undefined ? fn.call(thisArg, self[fi3], fi3, self) : fn(self[fi3], fi3, self);
        if (match) return self[fi3];
    }
    return undefined;
};
__ArrayProto.findIndex = function(fn, thisArg) {
    var self = $this_arg();
    for (var fi4 = 0; fi4 < self.length; fi4++) {
        var match2 = thisArg !== undefined ? fn.call(thisArg, self[fi4], fi4, self) : fn(self[fi4], fi4, self);
        if (match2) return fi4;
    }
    return -1;
};
__ArrayProto.every = function(fn, thisArg) {
    var self = $this_arg();
    for (var ei = 0; ei < self.length; ei++) {
        var pass2 = thisArg !== undefined ? fn.call(thisArg, self[ei], ei, self) : fn(self[ei], ei, self);
        if (!pass2) return false;
    }
    return true;
};
__ArrayProto.some = function(fn, thisArg) {
    var self = $this_arg();
    for (var si2 = 0; si2 < self.length; si2++) {
        var pass3 = thisArg !== undefined ? fn.call(thisArg, self[si2], si2, self) : fn(self[si2], si2, self);
        if (pass3) return true;
    }
    return false;
};
__ArrayProto.fill = function(value) { return $method_arr_fill($this_arg(), value); };
__ArrayProto.findLast = function(fn) {
    var self = $this_arg();
    for (var fli = self.length - 1; fli >= 0; fli--) {
        if (fn(self[fli], fli, self)) return self[fli];
    }
    return undefined;
};
__ArrayProto.findLastIndex = function(fn) {
    var self = $this_arg();
    for (var flii = self.length - 1; flii >= 0; flii--) {
        if (fn(self[flii], flii, self)) return flii;
    }
    return -1;
};
__ArrayProto.reduceRight = function(fn, init) {
    var self = $this_arg();
    var acc = init;
    var rri = self.length - 1;
    if (acc === undefined) { acc = self[rri]; rri = rri - 1; }
    while (rri >= 0) { acc = fn(acc, self[rri], rri, self); rri = rri - 1; }
    return acc;
};
// Bootstrap Symbol before any iterator helpers reference Symbol.iterator.
var __symbolRegistry = {};
var __SymbolProto = {
    toString: function() {
        var d = $this_arg().description;
        if (d === undefined) return "Symbol()";
        return "Symbol(" + d + ")";
    },
    valueOf: function() { return $this_arg(); }
};
var __symbolKeyMap = {};
var Symbol = function Symbol(description) {
    var sym = $symbol_alloc(0);
    if (description !== undefined) sym.description = "" + description;
    else sym.description = undefined;
    sym.__proto__ = __SymbolProto;
    __symbolKeyMap[$symbol_to_key(sym)] = sym;
    return sym;
};
Symbol.iterator = $symbol_wellknown(1);
Symbol.toPrimitive = $symbol_wellknown(2);
Symbol.toStringTag = $symbol_wellknown(3);
Symbol.hasInstance = $symbol_wellknown(4);
__symbolKeyMap[$symbol_to_key(Symbol.iterator)] = Symbol.iterator;
__symbolKeyMap[$symbol_to_key(Symbol.toPrimitive)] = Symbol.toPrimitive;
__symbolKeyMap[$symbol_to_key(Symbol.toStringTag)] = Symbol.toStringTag;
__symbolKeyMap[$symbol_to_key(Symbol.hasInstance)] = Symbol.hasInstance;
Symbol.for = function(key) {
    key = "" + key;
    if (__symbolRegistry[key] !== undefined) return __symbolRegistry[key];
    var s = Symbol(key);
    __symbolRegistry[key] = s;
    return s;
};
Symbol.keyFor = function(sym) {
    var keys = Object.keys(__symbolRegistry);
    for (var ski = 0; ski < keys.length; ski++) {
        if (__symbolRegistry[keys[ski]] === sym) return keys[ski];
    }
    return undefined;
};
__ArrayProto.keys = function() {
    var self = $this_arg();
    var idx = 0;
    var iter = { next: function() {
        if (idx < self.length) { var v = idx; idx = idx + 1; return {value: v, done: false}; }
        return {value: undefined, done: true};
    }};
    iter[Symbol.iterator] = function() { return iter; };
    return iter;
};
__ArrayProto.values = function() {
    var self = $this_arg();
    var idx = 0;
    var iter = { next: function() {
        if (idx < self.length) { var v = self[idx]; idx = idx + 1; return {value: v, done: false}; }
        return {value: undefined, done: true};
    }};
    iter[Symbol.iterator] = function() { return iter; };
    return iter;
};
__ArrayProto.entries = function() {
    var self = $this_arg();
    var idx = 0;
    var iter = { next: function() {
        if (idx < self.length) { var v = [idx, self[idx]]; idx = idx + 1; return {value: v, done: false}; }
        return {value: undefined, done: true};
    }};
    iter[Symbol.iterator] = function() { return iter; };
    return iter;
};
__ArrayProto.flat = function(depth) {
    var self = $this_arg();
    if (depth === undefined) depth = 1;
    var result = [];
    for (var fi = 0; fi < self.length; fi++) {
        if (!(fi in self)) continue;
        var item = self[fi];
        if (depth > 0 && $arr_is_array(item)) {
            var sub = item.flat(depth - 1);
            for (var fj = 0; fj < sub.length; fj++) { result.push(sub[fj]); }
        } else {
            result.push(item);
        }
    }
    return result;
};
__ArrayProto.flatMap = function(fn) {
    var self = $this_arg();
    var result = [];
    for (var fmi = 0; fmi < self.length; fmi++) {
        var mapped = fn(self[fmi], fmi, self);
        if ($arr_is_array(mapped)) {
            for (var fmj = 0; fmj < mapped.length; fmj++) { result.push(mapped[fmj]); }
        } else {
            result.push(mapped);
        }
    }
    return result;
};
__ArrayProto.toString = function() { return $this_arg().join(","); };
__ArrayProto.at = function(index) {
    var self = $this_arg();
    if (index < 0) index = self.length + index;
    if (index < 0 || index >= self.length) return undefined;
    return self[index];
};
__ArrayProto.fill = function(value, start, end) {
    var self = $this_arg();
    if (start === undefined) start = 0;
    if (end === undefined) end = self.length;
    if (start < 0) start = self.length + start;
    if (end < 0) end = self.length + end;
    for (var fi = start; fi < end; fi++) self[fi] = value;
    return self;
};
__ArrayProto.copyWithin = function(target, start, end) {
    var self = $this_arg();
    var len = self.length;
    if (end === undefined) end = len;
    if (target < 0) target = len + target;
    if (start < 0) start = len + start;
    if (end < 0) end = len + end;
    var count = end - start;
    if (count > len - target) count = len - target;
    var temp = [];
    for (var ci = 0; ci < count; ci++) temp.push(self[start + ci]);
    for (var cj = 0; cj < count; cj++) self[target + cj] = temp[cj];
    return self;
};
__ArrayProto.findIndex = function(fn) {
    var self = $this_arg();
    for (var fi = 0; fi < self.length; fi++) {
        if (fn(self[fi], fi, self)) return fi;
    }
    return -1;
};
__ArrayProto.findLast = function(fn) {
    var self = $this_arg();
    for (var fi = self.length - 1; fi >= 0; fi--) {
        if (fn(self[fi], fi, self)) return self[fi];
    }
    return undefined;
};
__ArrayProto.findLastIndex = function(fn) {
    var self = $this_arg();
    for (var fi = self.length - 1; fi >= 0; fi--) {
        if (fn(self[fi], fi, self)) return fi;
    }
    return -1;
};
__ArrayProto.reduceRight = function(fn, init) {
    var self = $this_arg();
    var i = self.length - 1;
    var acc;
    if (init !== undefined) { acc = init; }
    else { acc = self[i]; i = i - 1; }
    while (i >= 0) { acc = fn(acc, self[i], i, self); i = i - 1; }
    return acc;
};
// every/some already defined above with thisArg support
__ArrayProto.lastIndexOf = function(val, fromIdx) {
    var self = $this_arg();
    var start = fromIdx !== undefined ? fromIdx : self.length - 1;
    for (var li = start; li >= 0; li--) {
        if (self[li] === val) return li;
    }
    return -1;
};
__ArrayProto.keys = function() {
    var self = $this_arg();
    var idx = 0;
    var iter = { next: function() {
        if (idx < self.length) { var v = idx; idx = idx + 1; return {value: v, done: false}; }
        return {value: undefined, done: true};
    }};
    iter[Symbol.iterator] = function() { return iter; };
    return iter;
};
// Mark all __ArrayProto methods as non-enumerable — using __markNonEnum-style function
// (the top-level loop form hangs in prelude compilation)

function Array() {
    var n = arguments[0];
    if (arguments.length === 0) return [];
    if (arguments.length === 1 && typeof n === 'number') {
        if (n < 0 || n !== (n >>> 0)) throw new RangeError("Invalid array length");
        return $arr_alloc(n);
    }
    var r = [];
    for (var i = 0; i < arguments.length; i++) { r.push(arguments[i]); }
    return r;
}
Array.isArray = function(x) {
    if ($arr_is_array(x)) return true;
    var t = $proxy_get_target(x);
    while (t !== undefined) {
        if ($arr_is_array(t)) return true;
        t = $proxy_get_target(t);
    }
    return false;
};
Array.from = function(arr, mapFn, thisArg) {
    var result = [];
    var iterFn = arr[Symbol.iterator];
    if (iterFn) {
        var iter = iterFn.call(arr);
        var idx = 0;
        while (true) {
            var r = iter.next();
            if (r.done) break;
            result.push(mapFn ? (thisArg !== undefined ? mapFn.call(thisArg, r.value, idx) : mapFn(r.value, idx)) : r.value);
            idx = idx + 1;
        }
    } else {
        for (var j = 0; j < arr.length; j++) {
            result.push(mapFn ? (thisArg !== undefined ? mapFn.call(thisArg, arr[j], j) : mapFn(arr[j], j)) : arr[j]);
        }
    }
    return result;
};
Array.of = function() { return arguments; };
Array.prototype = __ArrayProto;

var Math = {
    PI: 3.141592653589793,
    E: 2.718281828459045,
    LN2: 0.6931471805599453,
    LN10: 2.302585092994046,
    LOG2E: 1.4426950408889634,
    LOG10E: 0.4342944819032518,
    SQRT2: 1.4142135623730951,
    SQRT1_2: 0.7071067811865476,
    abs: function(x) { return $math_abs(x); },
    floor: function(x) { return $math_floor(x); },
    ceil: function(x) { return $math_ceil(x); },
    round: function(x) { return $math_round(x); },
    max: function(...args) {
        if (args.length === 0) return -1/0;
        var result = args[0];
        for (var i = 1; i < args.length; i++) {
            if (args[i] > result) result = args[i];
        }
        return result;
    },
    min: function(...args) {
        if (args.length === 0) return 1/0;
        var result = args[0];
        for (var i = 1; i < args.length; i++) {
            if (args[i] < result) result = args[i];
        }
        return result;
    },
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
    hypot: function(a, b) { return $math_hypot(a, b); },
    asin: function(x) { return $math_asin(x); },
    acos: function(x) { return $math_acos(x); },
    atan: function(x) { return $math_atan(x); },
    sinh: function(x) { return $math_sinh(x); },
    cosh: function(x) { return $math_cosh(x); },
    tanh: function(x) { return $math_tanh(x); },
    log1p: function(x) { return $math_log1p(x); },
    expm1: function(x) { return $math_expm1(x); },
    asinh: function(x) { return $math_asinh(x); },
    acosh: function(x) { return $math_acosh(x); },
    atanh: function(x) { return $math_atanh(x); },
    fround: function(x) { return +x; },
    clz32: function(x) { return $math_clz32(x); },
    imul: function(a, b) { return $math_imul(a, b); }
};

var __NumberProto = {
    toString: function(radix) {
        if (radix === undefined || radix === 10) return $to_string($this_arg());
        return $num_toString_radix($this_arg(), radix);
    },
    valueOf: function() { return $this_arg(); },
    toFixed: function(n) { if (n === undefined) n = 0; return $num_toFixed($this_arg(), n); },
    toExponential: function(fractionDigits) {
        var x = $this_arg();
        if (x !== x) return "NaN";
        if (x === Infinity) return "Infinity";
        if (x === -Infinity) return "-Infinity";
        var neg = x < 0;
        if (neg) x = -x;
        if (x === 0) {
            var z = "0";
            if (fractionDigits !== undefined && fractionDigits > 0) {
                z = z + ".";
                for (var zi = 0; zi < fractionDigits; zi++) z = z + "0";
            }
            return (neg ? "-" : "") + z + "e+0";
        }
        var e = Math.floor(Math.log10(x));
        var m = x / Math.pow(10, e);
        if (fractionDigits === undefined) {
            var s = "" + m;
            return (neg ? "-" : "") + s + "e" + (e >= 0 ? "+" : "") + e;
        }
        var rounded = Math.round(m * Math.pow(10, fractionDigits)) / Math.pow(10, fractionDigits);
        if (rounded >= 10) { rounded = rounded / 10; e = e + 1; }
        var s = rounded.toFixed(fractionDigits);
        return (neg ? "-" : "") + s + "e" + (e >= 0 ? "+" : "") + e;
    },
    toPrecision: function(precision) {
        var x = $this_arg();
        if (precision === undefined) return "" + x;
        if (x !== x) return "NaN";
        if (x === Infinity) return "Infinity";
        if (x === -Infinity) return "-Infinity";
        var neg = x < 0;
        if (neg) x = -x;
        if (x === 0) {
            var z = "0";
            if (precision > 1) {
                z = z + ".";
                for (var zi = 0; zi < precision - 1; zi++) z = z + "0";
            }
            return (neg ? "-" : "") + z;
        }
        var e = Math.floor(Math.log10(x));
        var rounded = Math.round(x / Math.pow(10, e - precision + 1)) * Math.pow(10, e - precision + 1);
        if (e >= 0 && e < precision) {
            var fd = precision - e - 1;
            return (neg ? "-" : "") + rounded.toFixed(fd);
        }
        var m = rounded / Math.pow(10, e);
        var s = m.toFixed(precision - 1);
        return (neg ? "-" : "") + s + "e" + (e >= 0 ? "+" : "") + e;
    },
    toLocaleString: function() {
        var x = $this_arg();
        if (x !== x) return "NaN";
        if (x === Infinity) return "Infinity";
        if (x === -Infinity) return "-Infinity";
        var neg = x < 0;
        if (neg) x = -x;
        var intPart = Math.floor(x);
        var fracPart = x - intPart;
        var s = "" + intPart;
        var result = "";
        var len = s.length;
        for (var i = 0; i < len; i++) {
            if (i > 0 && (len - i) % 3 === 0) result = result + ",";
            result = result + s[i];
        }
        if (fracPart > 0) {
            var frac = x.toFixed(3);
            var dotIdx = frac.indexOf(".");
            if (dotIdx >= 0) result = result + frac.slice(dotIdx);
        }
        return (neg ? "-" : "") + result;
    }
};

var __BooleanProto = {
    toString: function() { var self = $this_arg(); if (self) return "true"; return "false"; },
    valueOf: function() { return $this_arg(); }
};

var __toNumber = function(x) {
    if (typeof x === "object" && x !== null) {
        var toPrim = x[Symbol.toPrimitive];
        if (typeof toPrim === "function") {
            var prim = toPrim.call(x, "number");
            if (typeof prim === "object" && prim !== null) throw new TypeError("Cannot convert object to primitive value");
            return $to_number(prim);
        }
        if (typeof x.valueOf === "function") {
            var prim2 = x.valueOf();
            if (typeof prim2 !== "object" || prim2 === null) return $to_number(prim2);
        }
        if (typeof x.toString === "function") {
            var str = x.toString();
            if (typeof str === "string") return $to_number(str);
        }
        return 0/0;
    }
    return $to_number(x);
};
var Number = function Number(x) { if (arguments.length === 0) return 0; return __toNumber(x); };
Number.isNaN = function(x) { return $number_isNaN(x); };
Number.isFinite = function(x) { return $number_isFinite(x); };
Number.isInteger = function(x) { return $number_isInteger(x); };
Number.parseInt = function(s, radix) { return radix === undefined ? $parseInt(s) : $parseInt_radix(s, radix); };
Number.parseFloat = function(s) { return $to_number(s); };
Number.MAX_SAFE_INTEGER = 9007199254740991;
Number.MIN_SAFE_INTEGER = -9007199254740991;
Number.EPSILON = 2.220446049250313e-16;
Number.NaN = 0/0;
Number.POSITIVE_INFINITY = 1/0;
Number.NEGATIVE_INFINITY = -(1/0);
Number.MAX_VALUE = 1.7976931348623157e+308;
Number.MIN_VALUE = 5e-324;
Number.isSafeInteger = function(x) { return Number.isInteger(x) && x >= -9007199254740991 && x <= 9007199254740991; };
Number.prototype = __NumberProto;

var Boolean = function Boolean(x) { if (x) return true; return false; };
Boolean.prototype = __BooleanProto;

var __StringProto = {};
__StringProto.replace = function(search, replacement) {
    var self = $this_arg();
    if ($is_regex(search)) {
        var isGlobal = $regex_is_global(search);
        var result = "";
        var lastEnd = 0;
        for (;;) {
            var m = $regex_exec_from(search, self, lastEnd);
            if (m === null) { result = result + self.substring(lastEnd); break; }
            var matched = m[0];
            var mlen = matched.length;
            // Find position: indexOf from lastEnd. For zero-width matches use lastEnd.
            var pos = mlen > 0 ? self.indexOf(matched, lastEnd) : lastEnd;
            if (pos < lastEnd) pos = lastEnd; // safety
            result = result + self.substring(lastEnd, pos);
            if (typeof replacement === 'function') {
                var args = [matched];
                for (var gi = 1; gi < m.length; gi++) args.push(m[gi]);
                args.push(pos);
                args.push(self);
                result = result + replacement.apply(undefined, args);
            } else {
                // Process $1, $2, $&, $` etc. in replacement
                var r = "" + replacement;
                var rout = "";
                var ri = 0;
                while (ri < r.length) {
                    if (r.charCodeAt(ri) === 36 && ri + 1 < r.length) {
                        var nc = r.charCodeAt(ri + 1);
                        if (nc === 38) { rout = rout + matched; ri = ri + 2; }
                        else if (nc === 96) { rout = rout + self.substring(0, pos); ri = ri + 2; }
                        else if (nc === 39) { rout = rout + self.substring(pos + mlen); ri = ri + 2; }
                        else if (nc >= 49 && nc <= 57) {
                            var gn = nc - 48;
                            if (ri + 2 < r.length && r.charCodeAt(ri + 2) >= 48 && r.charCodeAt(ri + 2) <= 57) {
                                var gn2 = gn * 10 + (r.charCodeAt(ri + 2) - 48);
                                if (gn2 < m.length) { rout = rout + (m[gn2] !== undefined ? m[gn2] : ""); ri = ri + 3; }
                                else if (gn < m.length) { rout = rout + (m[gn] !== undefined ? m[gn] : ""); ri = ri + 2; }
                                else { rout = rout + "$"; ri = ri + 1; }
                            } else {
                                if (gn < m.length) rout = rout + (m[gn] !== undefined ? m[gn] : "");
                                else rout = rout + "$" + r.charAt(ri + 1);
                                ri = ri + 2;
                            }
                        } else if (nc === 36) { rout = rout + "$"; ri = ri + 2; }
                        else { rout = rout + "$"; ri = ri + 1; }
                    } else { rout = rout + r.charAt(ri); ri = ri + 1; }
                }
                result = result + rout;
            }
            if (mlen === 0) {
                // Zero-width match: include current char and advance by 1
                if (pos < self.length) result = result + self.charAt(pos);
                lastEnd = pos + 1;
            } else {
                lastEnd = pos + mlen;
            }
            if (!isGlobal) { result = result + self.substring(lastEnd); break; }
        }
        return result;
    }
    if (typeof replacement === 'function') {
        var pos = self.indexOf(search);
        if (pos === -1) return self;
        return self.substring(0, pos) + replacement(search, pos, self) + self.substring(pos + search.length);
    }
    // Process $$ in replacement string for non-regex path
    var rep = "" + replacement;
    if (rep.indexOf("$") !== -1) {
        var pos = self.indexOf(search);
        if (pos === -1) return self;
        var rout = "";
        var ri = 0;
        while (ri < rep.length) {
            if (rep.charCodeAt(ri) === 36 && ri + 1 < rep.length) {
                var nc = rep.charCodeAt(ri + 1);
                if (nc === 36) { rout = rout + "$"; ri = ri + 2; }
                else if (nc === 38) { rout = rout + search; ri = ri + 2; }
                else if (nc === 96) { rout = rout + self.substring(0, pos); ri = ri + 2; }
                else if (nc === 39) { rout = rout + self.substring(pos + search.length); ri = ri + 2; }
                else { rout = rout + "$"; ri = ri + 1; }
            } else { rout = rout + rep.charAt(ri); ri = ri + 1; }
        }
        return self.substring(0, pos) + rout + self.substring(pos + search.length);
    }
    return $method_str_replace(self, search, rep);
};
__StringProto.split = function(sep, limit) {
    var self = $this_arg();
    if ($is_regex(sep)) {
        // Regex split: use search for position, match for matched text
        var result = [];
        var lastEnd = 0;
        while (lastEnd <= self.length) {
            var remaining = self.substring(lastEnd);
            var idx = $str_search_re(remaining, sep);
            if (idx < 0) break;
            var m = $str_match_re(remaining, sep);
            result.push(remaining.substring(0, idx));
            for (var ci = 1; ci < m.length; ci++) {
                result.push(m[ci]);
            }
            var matchLen = m[0].length;
            if (matchLen === 0) matchLen = 1;
            lastEnd = lastEnd + idx + matchLen;
        }
        result.push(self.substring(lastEnd));
        if (limit !== undefined && limit < result.length) {
            var trimmed = [];
            for (var i = 0; i < limit; i++) trimmed.push(result[i]);
            return trimmed;
        }
        return result;
    }
    var result = $method_str_split(self, sep);
    if (limit !== undefined && limit < result.length) {
        var trimmed = [];
        for (var i = 0; i < limit; i++) trimmed.push(result[i]);
        return trimmed;
    }
    return result;
};
__StringProto.charAt = function(idx) { return $method_str_charAt($this_arg(), idx); };
__StringProto.charCodeAt = function(idx) { return $method_str_charCodeAt($this_arg(), idx); };
__StringProto.substring = function(start, end) {
    var self = $this_arg();
    if (end === undefined) end = self.length;
    return $method_str_substring(self, start, end);
};
__StringProto.slice = function(start, end) {
    var self = $this_arg();
    if (end === undefined) end = self.length;
    return $method_str_slice(self, start, end);
};
__StringProto.indexOf = function(search, fromIdx) {
    var self = $this_arg();
    if (fromIdx === undefined) fromIdx = 0;
    return $method_str_indexOf(self, search, fromIdx);
};
__StringProto.lastIndexOf = function(search) { return $method_str_lastIndexOf($this_arg(), search); };
__StringProto.toUpperCase = function() { return $method_str_toUpperCase($this_arg()); };
__StringProto.toLowerCase = function() { return $method_str_toLowerCase($this_arg()); };
__StringProto.trim = function() { return $method_str_trim($this_arg()); };
__StringProto.trimStart = function() { return $method_str_trimStart($this_arg()); };
__StringProto.trimEnd = function() { return $method_str_trimEnd($this_arg()); };
__StringProto.trimLeft = __StringProto.trimStart;
__StringProto.trimRight = __StringProto.trimEnd;
__StringProto.substr = function(start, length) {
    var self = $this_arg();
    if (length === undefined) length = self.length - start;
    return $method_str_substr(self, start, length);
};
__StringProto.startsWith = function(prefix, position) {
    var self = $this_arg();
    if (position !== undefined && position > 0) {
        self = self.substring(position);
    }
    return $method_str_startsWith(self, prefix);
};
__StringProto.endsWith = function(suffix, endPosition) {
    var self = $this_arg();
    if (endPosition !== undefined) {
        self = self.substring(0, endPosition);
    }
    return $method_str_endsWith(self, suffix);
};
__StringProto.includes = function(search, fromIndex) {
    var self = $this_arg();
    if (fromIndex !== undefined && fromIndex > 0) {
        return self.indexOf(search, fromIndex) !== -1;
    }
    return $method_str_includes(self, search);
};
__StringProto.repeat = function(count) { return $method_str_repeat($this_arg(), count); };
__StringProto.padStart = function(targetLen, fillStr) {
    if (fillStr === undefined) fillStr = " ";
    return $method_str_padStart($this_arg(), targetLen, fillStr);
};
__StringProto.padEnd = function(targetLen, fillStr) {
    if (fillStr === undefined) fillStr = " ";
    return $method_str_padEnd($this_arg(), targetLen, fillStr);
};
__StringProto.match = function(re) {
    if (typeof re === "string") re = RegExp(re);
    var self = $this_arg();
    var result = $str_match_re(self, re);
    if (result !== null) {
        result.index = $str_search_re(self, re);
        result.input = self;
    }
    return result;
};
__StringProto.search = function(re) {
    if (typeof re === "string") re = RegExp(re);
    return $str_search_re($this_arg(), re);
};
__StringProto.concat = function() {
    var self = $this_arg();
    for (var sci = 0; sci < arguments.length; sci++) {
        self = self + arguments[sci];
    }
    return self;
};
__StringProto.toString = function() { return $this_arg(); };
__StringProto.valueOf = function() { return $this_arg(); };
__StringProto.codePointAt = function(idx) { return $method_str_charCodeAt($this_arg(), idx); };
__StringProto.replaceAll = function(search, replacement) {
    var self = $this_arg();
    if ($is_regex(search)) {
        if (!$regex_is_global(search)) throw new TypeError("String.prototype.replaceAll called with a non-global RegExp");
        return self.replace(search, replacement);
    }
    if (typeof replacement === 'function') {
        var result = "";
        var slen = search.length;
        var pos = 0;
        var idx = self.indexOf(search, pos);
        while (idx !== -1) {
            result = result + self.substring(pos, idx) + replacement(search, idx, self);
            pos = idx + slen;
            idx = self.indexOf(search, pos);
        }
        return result + self.substring(pos);
    }
    var result = "";
    var slen = search.length;
    if (slen === 0) {
        for (var ri = 0; ri < self.length; ri++) {
            result = result + replacement + self.charAt(ri);
        }
        return result + replacement;
    }
    var pos = 0;
    var idx = self.indexOf(search, pos);
    while (idx !== -1) {
        result = result + self.substring(pos, idx) + replacement;
        pos = idx + slen;
        idx = self.indexOf(search, pos);
    }
    return result + self.substring(pos);
};
__StringProto.at = function(index) {
    var self = $this_arg();
    if (index < 0) index = self.length + index;
    if (index < 0 || index >= self.length) return undefined;
    return self.charAt(index);
};
__StringProto.padStart = function(targetLength, padString) {
    var self = $this_arg();
    if (self.length >= targetLength) return self;
    if (padString === undefined) padString = " ";
    while (self.length < targetLength) {
        self = padString + self;
    }
    return self.substring(self.length - targetLength);
};
__StringProto.padEnd = function(targetLength, padString) {
    var self = $this_arg();
    if (self.length >= targetLength) return self;
    if (padString === undefined) padString = " ";
    while (self.length < targetLength) {
        self = self + padString;
    }
    return self.substring(0, targetLength);
};
__StringProto.repeat = function(count) {
    var self = $this_arg();
    var result = "";
    for (var ri = 0; ri < count; ri++) result = result + self;
    return result;
};
__StringProto.matchAll = function(regexp) {
    var self = $this_arg();
    var re;
    if ($is_regex(regexp)) {
        var flags = regexp.flags;
        if (flags.indexOf("g") === -1) flags = flags + "g";
        re = new RegExp(regexp.source, flags);
    } else {
        re = new RegExp(regexp, "g");
    }
    var matches = [];
    var m = re.exec(self);
    while (m !== null) {
        matches.push(m);
        if (m[0].length === 0) re.lastIndex = re.lastIndex + 1;
        m = re.exec(self);
    }
    var idx = 0;
    var iter = {};
    iter.next = function() {
        if (idx < matches.length) return {value: matches[idx++], done: false};
        return {value: undefined, done: true};
    };
    iter[Symbol.iterator] = function() { return iter; };
    return iter;
};
__StringProto.localeCompare = function(other) {
    var self = $this_arg();
    if (self < other) return -1;
    if (self > other) return 1;
    return 0;
};
__StringProto.normalize = function(form) {
    var self = $this_arg();
    if (form === undefined) form = "NFC";
    return $bc_str_normalize(self, form);
};

var String = function String(x) {
    if (x === undefined) return "undefined";
    if (x === null) return "null";
    if (typeof x === "object" && x !== null) {
        var toPrim = x[Symbol.toPrimitive];
        if (typeof toPrim === "function") {
            var prim = toPrim.call(x, "string");
            if (typeof prim === "object" && prim !== null) throw new TypeError("Cannot convert object to primitive value");
            return $to_string(prim);
        }
        if (typeof x.toString === "function") {
            return x.toString();
        }
    }
    return $to_string(x);
};
String.fromCharCode = function() {
    var result = "";
    for (var i = 0; i < arguments.length; i++) {
        result = result + $str_fromCharCode(arguments[i]);
    }
    return result;
};
String.fromCodePoint = function() {
    var result = "";
    for (var i = 0; i < arguments.length; i++) {
        result = result + $str_fromCharCode(arguments[i]);
    }
    return result;
};
String.raw = function(strings) {
    var raw = strings.raw;
    var result = "";
    for (var i = 0; i < raw.length; i++) {
        result = result + raw[i];
        if (i + 1 < arguments.length) {
            result = result + arguments[i + 1];
        }
    }
    return result;
};
String.prototype = __StringProto;

var __ObjectProto = {
    hasOwnProperty: function(key) {
        var self = $this_arg();
        // For proxies, check the target object's own properties
        var handler = $proxy_get_handler(self);
        if (handler !== undefined) {
            self = $proxy_get_target(self);
        }
        if (Array.isArray(self)) {
            if (key === "length") return true;
            var idx = +key;
            if (idx === (idx | 0) && idx >= 0 && idx < self.length) return true;
        } else if (typeof self === "string") {
            if (key === "length") return true;
            var idx2 = +key;
            if (idx2 === (idx2 | 0) && idx2 >= 0 && idx2 < self.length) return true;
        }
        if (typeof key !== "string") key = "" + key;
        return $obj_get_prop_flags(self, key) !== -1;
    },
    toString: function() {
        var self = $this_arg();
        if (typeof self === "object" && self !== null && self.__proto__ === __DateProto) return "[object Date]";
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
};
// Mark __ObjectProto methods as non-enumerable (writable+configurable = 5)
$obj_set_prop_flags(__ObjectProto, "hasOwnProperty", 5);
$obj_set_prop_flags(__ObjectProto, "toString", 5);
$obj_set_prop_flags(__ObjectProto, "propertyIsEnumerable", 5);
$obj_set_prop_flags(__ObjectProto, "isPrototypeOf", 5);
$obj_set_prop_flags(__ObjectProto, "valueOf", 5);

function __forin_keys(obj) {
    if (obj === null || obj === undefined) return [];
    // For proxies, enumerate the target's keys
    var handler = $proxy_get_handler(obj);
    if (handler !== undefined) {
        if (typeof handler.ownKeys === "function") {
            return handler.ownKeys($proxy_get_target(obj));
        }
        obj = $proxy_get_target(obj);
    }
    var result = __sortKeys($obj_keys_enum(obj));
    var cur = obj.__proto__;
    while (cur !== null && cur !== undefined) {
        var pk = $obj_keys_enum(cur);
        for (var fi = 0; fi < pk.length; fi++) {
            var k = pk[fi];
            var dup = false;
            for (var fj = 0; fj < result.length; fj++) {
                if (result[fj] === k) { dup = true; break; }
            }
            if (!dup) result.push(k);
        }
        cur = cur.__proto__;
    }
    return result;
}

function __sortKeys(raw) {
    var nums = [];
    var strs = [];
    for (var si = 0; si < raw.length; si++) {
        var k = raw[si];
        var n = +k;
        if (k !== '' && n >= 0 && n < 4294967294 && n === (n >>> 0) && ('' + n) === k) {
            nums.push(n);
        } else {
            strs.push(k);
        }
    }
    // Sort integer indices numerically
    for (var a = 0; a < nums.length; a++) {
        for (var b = a + 1; b < nums.length; b++) {
            if (nums[b] < nums[a]) {
                var tmp = nums[a]; nums[a] = nums[b]; nums[b] = tmp;
            }
        }
    }
    var result = [];
    for (var ni = 0; ni < nums.length; ni++) { result.push('' + nums[ni]); }
    for (var sj = 0; sj < strs.length; sj++) { result.push(strs[sj]); }
    return result;
}
var Object = function Object(x) { if (x === null || x === undefined || arguments.length === 0) return {}; return x; };
Object.keys = function(obj) {
        var handler = $proxy_get_handler(obj);
        if (handler !== undefined && typeof handler.ownKeys === "function") {
            return handler.ownKeys($proxy_get_target(obj));
        }
        if (handler !== undefined) {
            return __sortKeys($obj_keys_enum($proxy_get_target(obj)));
        }
        return __sortKeys($obj_keys_enum(obj));
    };
Object.values = function(obj) {
        var ks = Object.keys(obj);
        var vs = [];
        for (var vi = 0; vi < ks.length; vi++) { vs.push(obj[ks[vi]]); }
        return vs;
    };
Object.entries = function(obj) {
        var ks = Object.keys(obj);
        var es = [];
        for (var ei = 0; ei < ks.length; ei++) { es.push([ks[ei], obj[ks[ei]]]); }
        return es;
    };
Object.assign = function(target) {
        var ai = 1;
        while (ai < arguments.length) {
            var source = arguments[ai];
            if (source !== undefined && source !== null) {
                var keys = $obj_keys_enum(source);
                for (var i = 0; i < keys.length; i++) {
                    target[keys[i]] = source[keys[i]];
                }
            }
            ai = ai + 1;
        }
        return target;
    };
Object.defineProperty = function(obj, key, desc) {
        var handler = $proxy_get_handler(obj);
        if (handler !== undefined) {
            if (typeof handler.defineProperty === "function") {
                handler.defineProperty($proxy_get_target(obj), key, desc);
                return obj;
            }
            obj = $proxy_get_target(obj);
        }
        // Check if property exists and is non-configurable
        var existingFlags = $obj_get_prop_flags(obj, key);
        if (existingFlags !== -1 && (existingFlags & 4) === 0) {
            // Property exists and is non-configurable
            var newVal = desc.value;
            var oldVal = $obj_get_by_name(obj, key);
            if (desc.get !== undefined || desc.set !== undefined) {
                throw new TypeError("Cannot redefine property: " + key);
            }
            if (newVal !== undefined && newVal !== oldVal) {
                throw new TypeError("Cannot redefine property: " + key);
            }
            // Allow no-op redefinition of same value
            return obj;
        }
        var getter = desc.get;
        var setter = desc.set;
        if (getter !== undefined || setter !== undefined) {
            // Accessor descriptor
            var flags = 0;
            var e = desc.enumerable;
            var c = desc.configurable;
            if (e) flags = flags + 2;
            if (c) flags = flags + 4;
            if (getter !== undefined) {
                $obj_set_prop(obj, key, getter);
                $obj_set_prop(obj, "__get_" + key, getter);
                flags = flags + 8;
            } else {
                $obj_set_prop(obj, key, undefined);
            }
            if (setter !== undefined) {
                flags = flags + 16;
                // Store setter alongside getter — use a paired slot approach:
                // The getter goes in the main slot, setter goes in a companion "__set_<key>" slot
                $obj_set_prop(obj, "__set_" + key, setter);
            }
            $obj_set_prop_flags(obj, key, flags);
            return obj;
        }
        var hasValue = "value" in desc;
        var value = hasValue ? desc.value : undefined;
        // Clear accessor flags first so obj_set_prop doesn't treat this as a no-op
        if (existingFlags !== -1 && ((existingFlags & 8) !== 0 || (existingFlags & 16) !== 0)) {
            $obj_set_prop_flags(obj, key, 7);
        }
        if (hasValue) {
            $obj_set_prop(obj, key, value);
        }
        var w = "writable" in desc ? desc.writable : (existingFlags !== -1 ? (existingFlags & 1) !== 0 : false);
        var e2 = "enumerable" in desc ? desc.enumerable : (existingFlags !== -1 ? (existingFlags & 2) !== 0 : false);
        var c2 = "configurable" in desc ? desc.configurable : (existingFlags !== -1 ? (existingFlags & 4) !== 0 : false);
        var flags2 = 0;
        if (w) flags2 = flags2 + 1;
        if (e2) flags2 = flags2 + 2;
        if (c2) flags2 = flags2 + 4;
        $obj_set_prop_flags(obj, key, flags2);
        return obj;
    };
var __protoShadowKey = "__proto_shadow__";
Object.getPrototypeOf = function(obj) {
        if (obj === null || obj === undefined) return undefined;
        var p = obj.__proto__;
        if (p !== undefined) return p;
        var shadow = obj[__protoShadowKey];
        if (shadow !== undefined) return shadow;
        if (typeof obj === "function") return __FunctionProto;
        if (Array.isArray(obj)) return __ArrayProto;
        if (typeof obj === "string") return __StringProto;
        if (typeof obj === "number") return __NumberProto;
        if (typeof obj === "boolean") return __BooleanProto;
        if (typeof obj === "object") return __ObjectProto;
        return undefined;
    };
Object.setPrototypeOf = function(obj, proto) {
        obj.__proto__ = proto;
        obj[__protoShadowKey] = proto;
        try { $obj_set_prop_flags(obj, __protoShadowKey, 5); } catch (_e_proto_flags) {}
        return obj;
    };
var __js_instanceof = function(obj, ctor) {
        if (obj === null || obj === undefined) return false;
        var objType = typeof obj;
        if (objType !== "object" && objType !== "function") return false;
        if (ctor === null || ctor === undefined) return false;
        var ctorProto = ctor.prototype;
        if (ctorProto === null || ctorProto === undefined) return false;
        var cur = Object.getPrototypeOf(obj);
        while (cur !== null && cur !== undefined) {
            if (cur === ctorProto) return true;
            cur = Object.getPrototypeOf(cur);
        }
        return false;
    };
globalThis.__js_instanceof = __js_instanceof;
Object.getOwnPropertyDescriptor = function(obj, key) {
        var handler = $proxy_get_handler(obj);
        if (handler !== undefined) {
            if (typeof handler.getOwnPropertyDescriptor === "function") {
                return handler.getOwnPropertyDescriptor($proxy_get_target(obj), key);
            }
            obj = $proxy_get_target(obj);
        }
        var flags = $obj_get_prop_flags(obj, key);
        if (flags === -1) return undefined;
        if ((flags & 8) !== 0 || (flags & 16) !== 0) {
            var desc = {
                enumerable: (flags & 2) !== 0,
                configurable: (flags & 4) !== 0
            };
            if ((flags & 8) !== 0) desc.get = $obj_get_by_name(obj, "__get_" + key);
            if ((flags & 16) !== 0) desc.set = $obj_get_by_name(obj, "__set_" + key);
            return desc;
        }
        var value = $obj_get_by_name(obj, key);
        return {
            value: value,
            writable: (flags & 1) !== 0,
            enumerable: (flags & 2) !== 0,
            configurable: (flags & 4) !== 0
        };
    };
Object.getOwnPropertySymbols = function(obj) {
        if (obj === null || obj === undefined) return [];
        var handler = $proxy_get_handler(obj);
        if (handler !== undefined) {
            if (typeof handler.ownKeys === "function") {
                var allKeys = handler.ownKeys($proxy_get_target(obj));
                var syms = [];
                for (var si = 0; si < allKeys.length; si++) {
                    if (typeof allKeys[si] === "symbol") syms.push(allKeys[si]);
                }
                return syms;
            }
        }
        var keyStrs = $obj_symbol_keys(obj);
        var result = [];
        for (var ki = 0; ki < keyStrs.length; ki++) {
            var sym = __symbolKeyMap[keyStrs[ki]];
            if (sym !== undefined) result.push(sym);
        }
        return result;
    };
Object.getOwnPropertyNames = function(obj) {
        var handler = $proxy_get_handler(obj);
        if (handler !== undefined) {
            if (typeof handler.ownKeys === "function") {
                return handler.ownKeys($proxy_get_target(obj));
            }
            obj = $proxy_get_target(obj);
        }
        return $obj_keys(obj);
    };
Object.create = function(proto, props) {
        var obj = $obj_create(proto);
        if (props !== undefined) {
            Object.defineProperties(obj, props);
        }
        return obj;
    };
Object.freeze = function(obj) {
        if (obj === null || obj === undefined || typeof obj !== "object") return obj;
        var keys = $obj_keys_enum(obj);
        for (var fi2 = 0; fi2 < keys.length; fi2++) {
            var curFlags = $obj_get_prop_flags(obj, keys[fi2]);
            var enumBit = (curFlags === 7 || curFlags === -1) ? 2 : (curFlags & 2);
            var accessorBits = (curFlags === 7 || curFlags === -1) ? 0 : (curFlags & 24);
            $obj_set_prop_flags(obj, keys[fi2], 0 + enumBit + accessorBits);
        }
        $obj_prevent_extensions(obj);
        return obj;
    };
Object.seal = function(obj) {
        if (obj === null || obj === undefined || typeof obj !== "object") return obj;
        var keys = $obj_keys_enum(obj);
        for (var si2 = 0; si2 < keys.length; si2++) {
            var curFlags2 = $obj_get_prop_flags(obj, keys[si2]);
            var writBit = (curFlags2 === 7 || curFlags2 === -1) ? 1 : (curFlags2 & 1);
            var enumBit2 = (curFlags2 === 7 || curFlags2 === -1) ? 2 : (curFlags2 & 2);
            var accessorBits2 = (curFlags2 === 7 || curFlags2 === -1) ? 0 : (curFlags2 & 24);
            $obj_set_prop_flags(obj, keys[si2], writBit + enumBit2 + accessorBits2);
        }
        $obj_prevent_extensions(obj);
        return obj;
    };
Object.isFrozen = function(obj) {
        if (obj === null || obj === undefined || typeof obj !== "object") return true;
        var keys = $obj_keys_enum(obj);
        for (var fi3 = 0; fi3 < keys.length; fi3++) {
            var f = $obj_get_prop_flags(obj, keys[fi3]);
            if (f === 7 || f === -1) return false;
            if ((f & 1) !== 0 || (f & 4) !== 0) return false;
        }
        return !Object.isExtensible(obj);
    };
Object.isSealed = function(obj) {
        if (obj === null || obj === undefined || typeof obj !== "object") return true;
        var keys = $obj_keys_enum(obj);
        for (var si3 = 0; si3 < keys.length; si3++) {
            var f2 = $obj_get_prop_flags(obj, keys[si3]);
            if (f2 === 7 || f2 === -1) return false;
            if ((f2 & 4) !== 0) return false;
        }
        return !Object.isExtensible(obj);
    };
Object.fromEntries = function(iterable) {
        var obj = {};
        var iterFn = iterable[Symbol.iterator];
        if (iterFn) {
            var iter = iterFn.call(iterable);
            while (true) {
                var r = iter.next();
                if (r.done) break;
                obj[r.value[0]] = r.value[1];
            }
        } else {
            for (var fi = 0; fi < iterable.length; fi++) {
                obj[iterable[fi][0]] = iterable[fi][1];
            }
        }
        return obj;
    };
Object.is = function(a, b) {
        // Use isNaN because engine has NaN===NaN bug
        if (typeof a === "number" && typeof b === "number") {
            if (isNaN(a) && isNaN(b)) return true;
            if (isNaN(a) || isNaN(b)) return false;
            if (a === 0 && b === 0) return 1/a === 1/b;
        }
        return a === b;
    };
Object.preventExtensions = function(obj) {
        if (obj === null || obj === undefined || typeof obj !== "object") return obj;
        $obj_prevent_extensions(obj);
        return obj;
    };
Object.isExtensible = function(obj) {
        if (obj === null || obj === undefined || typeof obj !== "object") return false;
        return $obj_is_extensible(obj) === 1;
    };
Object.hasOwn = function(obj, key) {
        return $obj_get_prop_flags(obj, key) !== -1;
    };
Object.defineProperties = function(obj, props) {
        var keys = $obj_keys(props);
        for (var di = 0; di < keys.length; di++) {
            Object.defineProperty(obj, keys[di], props[keys[di]]);
        }
        return obj;
    };
// Normalize the Object.defineProperty slot metadata on the built-in Object function
// after the full Object static surface has been installed. Earlier Object.* writes
// can replace the companion shape and clobber a premature repair.
var __definePropertyAlias = Object.defineProperty;
$obj_set_prop_flags(Object, "defineProperty", 7);
Object.defineProperty = __definePropertyAlias;
Object.prototype = __ObjectProto;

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
    },
    toString: function() {
        var fn = $this_arg();
        var n = $bc_func_get_name(fn);
        if (n === undefined) n = "";
        return "function " + n + "() { [native code] }";
    }
};
__FunctionProto.__proto__ = __ObjectProto;

var __RegExpProto = {};
__RegExpProto.toString = function() {
    var re = $this_arg();
    return "/" + $regex_get_source(re) + "/" + re.flags;
};
__RegExpProto.test = function(str) {
    var re = $this_arg();
    return $regex_test(re, str);
};
__RegExpProto.exec = function(str) {
    var re = $this_arg();
    var fromPos = 0;
    if ($regex_is_global(re)) fromPos = $regex_get_last_index(re);
    var result = $regex_exec_from(re, str, fromPos);
    if (result !== null) {
        result.index = fromPos + $str_search_re(str.substring(fromPos), re);
        result.input = str;
        if ($regex_is_global(re)) {
            $regex_set_last_index(re, result.index + result[0].length);
        }
    } else {
        if ($regex_is_global(re)) $regex_set_last_index(re, 0);
    }
    return result;
};

var RegExp = function RegExp(pattern, flags) {
    if (flags === undefined) flags = "";
    return $regex_compile(pattern, flags);
};

var JSON = {
    stringify: function(x, replacer, space) {
        if (replacer === undefined && space === undefined && (x === null || (typeof x !== "object" && typeof x !== "function"))) return $json_stringify(x);
        var indent = "";
        if (typeof space === "number") {
            for (var si = 0; si < space; si++) indent = indent + " ";
        } else if (typeof space === "string") {
            indent = space;
        }
        var allowedKeys = null;
        if (Array.isArray(replacer)) {
            allowedKeys = {};
            for (var ri = 0; ri < replacer.length; ri++) allowedKeys[replacer[ri]] = true;
        }
        var seen = [];
        function ser(key, val, depth) {
            if (val !== null && typeof val === "object" && typeof val.toJSON === "function") val = val.toJSON(key);
            if (typeof replacer === "function") val = replacer(key, val);
            if (val === undefined || typeof val === "function") return undefined;
            if (val === null) return "null";
            if (typeof val === "boolean") return val ? "true" : "false";
            if (typeof val === "number") return "" + val;
            if (typeof val === "string") return '"' + val.replace(/\\/g, "\\\\").replace(/"/g, '\\"').replace(/\n/g, "\\n").replace(/\r/g, "\\r").replace(/\t/g, "\\t") + '"';
            if (Array.isArray(val)) {
                for (var ci = 0; ci < seen.length; ci++) { if (seen[ci] === val) throw new TypeError("Converting circular structure to JSON"); }
                seen.push(val);
                if (val.length === 0) { seen.pop(); return "[]"; }
                var parts = [];
                for (var i = 0; i < val.length; i++) {
                    var item = ser("" + i, val[i], depth + 1);
                    parts.push(item === undefined ? "null" : item);
                }
                seen.pop();
                if (indent) {
                    var pad = ""; for (var pi = 0; pi < depth + 1; pi++) pad = pad + indent;
                    var pad0 = ""; for (var pj = 0; pj < depth; pj++) pad0 = pad0 + indent;
                    return "[\n" + pad + parts.join(",\n" + pad) + "\n" + pad0 + "]";
                }
                return "[" + parts.join(",") + "]";
            }
            if (typeof val === "object") {
                for (var cj = 0; cj < seen.length; cj++) { if (seen[cj] === val) throw new TypeError("Converting circular structure to JSON"); }
                seen.push(val);
                var keys = allowedKeys !== null ? replacer : Object.keys(val);
                if (keys.length === 0) return "{}";
                var entries = [];
                for (var ki = 0; ki < keys.length; ki++) {
                    if (!(keys[ki] in val)) continue;
                    var v = ser(keys[ki], val[keys[ki]], depth + 1);
                    if (v !== undefined) {
                        entries.push('"' + keys[ki] + '":' + (indent ? " " : "") + v);
                    }
                }
                seen.pop();
                if (entries.length === 0) return "{}";
                if (indent) {
                    var pad2 = ""; for (var pk = 0; pk < depth + 1; pk++) pad2 = pad2 + indent;
                    var pad3 = ""; for (var pl = 0; pl < depth; pl++) pad3 = pad3 + indent;
                    return "{\n" + pad2 + entries.join(",\n" + pad2) + "\n" + pad3 + "}";
                }
                return "{" + entries.join(",") + "}";
            }
            return undefined;
        }
        return ser("", x, 0);
    },
    parse: function(s, reviver) {
        var pos = 0;
        var len = s.length;

        function skipWs() {
            while (pos < len) {
                var c = s.charCodeAt(pos);
                if (c === 32 || c === 9 || c === 10 || c === 13) { pos = pos + 1; }
                else { return; }
            }
        }

        function parseValue() {
            skipWs();
            if (pos >= len) throw new SyntaxError("Unexpected end of JSON input");
            var c = s.charCodeAt(pos);
            if (c === 123) return parseObject();
            if (c === 91) return parseArray();
            if (c === 34) return parseString();
            if (c === 116 && s.substring(pos, pos + 4) === "true") { pos = pos + 4; return true; }
            if (c === 102 && s.substring(pos, pos + 5) === "false") { pos = pos + 5; return false; }
            if (c === 110 && s.substring(pos, pos + 4) === "null") { pos = pos + 4; return null; }
            if (c === 45 || (c >= 48 && c <= 57)) return parseNumber();
            throw new SyntaxError("Unexpected token " + s.charAt(pos) + " in JSON");
        }

        function parseString() {
            pos = pos + 1;
            var result = "";
            while (pos < len) {
                var c = s.charCodeAt(pos);
                if (c === 34) { pos = pos + 1; return result; }
                if (c === 92) {
                    pos = pos + 1;
                    var esc = s.charCodeAt(pos);
                    if (esc === 110) { result = result + "\n"; }
                    else if (esc === 116) { result = result + "\t"; }
                    else if (esc === 114) { result = result + "\r"; }
                    else if (esc === 92) { result = result + "\\"; }
                    else if (esc === 34) { result = result + "\""; }
                    else if (esc === 47) { result = result + "/"; }
                    else if (esc === 117) {
                        var hex = s.substring(pos + 1, pos + 5);
                        result = result + String.fromCharCode(parseInt(hex, 16));
                        pos = pos + 4;
                    }
                    else { result = result + s.charAt(pos); }
                    pos = pos + 1;
                } else {
                    result = result + s.charAt(pos);
                    pos = pos + 1;
                }
            }
            return result;
        }

        function parseNumber() {
            var start = pos;
            var neg = false;
            if (s.charCodeAt(pos) === 45) { neg = true; pos = pos + 1; }
            var intPart = 0;
            while (pos < len && s.charCodeAt(pos) >= 48 && s.charCodeAt(pos) <= 57) {
                intPart = intPart * 10 + (s.charCodeAt(pos) - 48);
                pos = pos + 1;
            }
            if (pos < len && s.charCodeAt(pos) === 46) {
                pos = pos + 1;
                var mantissa = intPart;
                var divisor = 1;
                while (pos < len && s.charCodeAt(pos) >= 48 && s.charCodeAt(pos) <= 57) {
                    mantissa = mantissa * 10 + (s.charCodeAt(pos) - 48);
                    divisor = divisor * 10;
                    pos = pos + 1;
                }
                var result = mantissa / divisor;
                if (neg) result = 0 - result;
                return result;
            }
            if (neg) intPart = 0 - intPart;
            return intPart;
        }

        function parseArray() {
            pos = pos + 1;
            skipWs();
            var arr = [];
            if (pos < len && s.charCodeAt(pos) === 93) { pos = pos + 1; return arr; }
            while (pos < len) {
                var val = parseValue();
                arr.push(val);
                skipWs();
                if (pos < len && s.charCodeAt(pos) === 44) { pos = pos + 1; }
                else { break; }
            }
            skipWs();
            if (pos < len && s.charCodeAt(pos) === 93) { pos = pos + 1; }
            return arr;
        }

        function parseObject() {
            pos = pos + 1;
            skipWs();
            var obj = {};
            if (pos < len && s.charCodeAt(pos) === 125) { pos = pos + 1; return obj; }
            while (pos < len) {
                skipWs();
                var key = parseString();
                skipWs();
                if (pos < len && s.charCodeAt(pos) === 58) { pos = pos + 1; }
                var val = parseValue();
                obj[key] = val;
                skipWs();
                if (pos < len && s.charCodeAt(pos) === 44) { pos = pos + 1; }
                else { break; }
            }
            skipWs();
            if (pos < len && s.charCodeAt(pos) === 125) { pos = pos + 1; }
            return obj;
        }

        var result = parseValue();
        if (typeof reviver === "function") {
            function walk(holder, key) {
                var val = holder[key];
                if (val !== null && typeof val === "object") {
                    if (Array.isArray(val)) {
                        for (var wi = 0; wi < val.length; wi++) {
                            var newVal = walk(val, "" + wi);
                            if (newVal === undefined) { delete val[wi]; }
                            else { val[wi] = newVal; }
                        }
                    } else {
                        var wks = Object.keys(val);
                        for (var wj = 0; wj < wks.length; wj++) {
                            var nv = walk(val, wks[wj]);
                            if (nv === undefined) { delete val[wks[wj]]; }
                            else { val[wks[wj]] = nv; }
                        }
                    }
                }
                return reviver(key, val);
            }
            var wrapper = {"": result};
            result = walk(wrapper, "");
        }
        return result;
    }
};

var console = {
    log: function(...args) {
        for (var i = 0; i < args.length; i++) {
            if (i > 0) { $console_log_space(0); }
            var v = args[i];
            if (typeof v === "number") {
                $console_log_val("" + v);
            }
            else { $console_log_val(v); }
        }
        $console_log_newline(0);
    },
    warn: function(...args) {
        for (var i = 0; i < args.length; i++) {
            if (i > 0) { $console_log_space(0); }
            var v = args[i];
            if (typeof v === "number") {
                $console_log_val("" + v);
            }
            else { $console_log_val(v); }
        }
        $console_log_newline(0);
    },
    error: function(...args) {
        for (var i = 0; i < args.length; i++) {
            if (i > 0) { $console_log_space(0); }
            var v = args[i];
            if (typeof v === "number") {
                $console_log_val("" + v);
            }
            else { $console_log_val(v); }
        }
        $console_log_newline(0);
    }
};

var __DateProto = {};
__DateProto.getTime = function() { return $this_arg().__ts; };
__DateProto.valueOf = function() { return $this_arg().__ts; };
__DateProto.getFullYear = function() {
    var t = $this_arg().__ts;
    var d = 0; var y = 1970; var m = 0;
    var daysInMonth = [31,28,31,30,31,30,31,31,30,31,30,31];
    if (t < 0) return 1970;
    var days = Math.floor(t / 86400000);
    while (true) {
        var isLeap = (y % 4 === 0 && y % 100 !== 0) || (y % 400 === 0);
        var diy = isLeap ? 366 : 365;
        if (days < diy) return y;
        days = days - diy;
        y = y + 1;
    }
};
__DateProto.getMonth = function() {
    var t = $this_arg().__ts;
    if (t < 0) return 0;
    var days = Math.floor(t / 86400000);
    var y = 1970;
    while (true) {
        var isLeap = (y % 4 === 0 && y % 100 !== 0) || (y % 400 === 0);
        var diy = isLeap ? 366 : 365;
        if (days < diy) {
            var daysInMonth = [31, isLeap ? 29 : 28, 31, 30, 31, 30, 31, 31, 30, 31, 30, 31];
            for (var mi = 0; mi < 12; mi++) {
                if (days < daysInMonth[mi]) return mi;
                days = days - daysInMonth[mi];
            }
            return 11;
        }
        days = days - diy;
        y = y + 1;
    }
};
__DateProto.getDate = function() {
    var t = $this_arg().__ts;
    if (t < 0) return 1;
    var days = Math.floor(t / 86400000);
    var y = 1970;
    while (true) {
        var isLeap = (y % 4 === 0 && y % 100 !== 0) || (y % 400 === 0);
        var diy = isLeap ? 366 : 365;
        if (days < diy) {
            var daysInMonth = [31, isLeap ? 29 : 28, 31, 30, 31, 30, 31, 31, 30, 31, 30, 31];
            for (var mi = 0; mi < 12; mi++) {
                if (days < daysInMonth[mi]) return days + 1;
                days = days - daysInMonth[mi];
            }
            return days + 1;
        }
        days = days - diy;
        y = y + 1;
    }
};
__DateProto.getHours = function() { return Math.floor($this_arg().__ts / 3600000) % 24; };
__DateProto.getMinutes = function() { return Math.floor($this_arg().__ts / 60000) % 60; };
__DateProto.getSeconds = function() { return Math.floor($this_arg().__ts / 1000) % 60; };
__DateProto.getMilliseconds = function() { return $this_arg().__ts % 1000; };
__DateProto.toISOString = function() {
    var d = $this_arg();
    var y = d.getFullYear();
    var m = d.getMonth() + 1;
    var day = d.getDate();
    var h = d.getHours();
    var min = d.getMinutes();
    var s = d.getSeconds();
    var pad = function(n) { return n < 10 ? "0" + n : "" + n; };
    return y + "-" + pad(m) + "-" + pad(day) + "T" + pad(h) + ":" + pad(min) + ":" + pad(s) + ".000Z";
};
__DateProto.toString = function() { return $this_arg().toISOString(); };
__DateProto.toJSON = function() { return $this_arg().toISOString(); };
var Date = function Date(a, b, c, d, e, f, g) {
    var obj = {};
    obj.__proto__ = __DateProto;
    if (a === undefined) {
        obj.__ts = $date_now(0);
    } else if (typeof a === "string") {
        obj.__ts = $date_now(0);
    } else if (b !== undefined) {
        // new Date(year, month, day, hours, min, sec, ms)
        var year = a;
        var month = b;
        var dy = c !== undefined ? c : 1;
        var hr = d !== undefined ? d : 0;
        var mn = e !== undefined ? e : 0;
        var sc = f !== undefined ? f : 0;
        var ms = g !== undefined ? g : 0;
        // Simplified: compute from parts
        var days = 0;
        for (var yi = 1970; yi < year; yi++) {
            var isLeap = (yi % 4 === 0 && yi % 100 !== 0) || (yi % 400 === 0);
            days = days + (isLeap ? 366 : 365);
        }
        var isLeapY = (year % 4 === 0 && year % 100 !== 0) || (year % 400 === 0);
        var dim = [31, isLeapY ? 29 : 28, 31, 30, 31, 30, 31, 31, 30, 31, 30, 31];
        for (var mi = 0; mi < month; mi++) days = days + dim[mi];
        days = days + dy - 1;
        obj.__ts = days * 86400000 + hr * 3600000 + mn * 60000 + sc * 1000 + ms;
    } else {
        obj.__ts = a;
    }
    return obj;
};
Date.now = function() { return $date_now(0); };
Date.parse = function(s) { return $date_now(0); };
Date.UTC = function(y, m, d, h, mn, s, ms) { return new Date(y, m, d || 1, h || 0, mn || 0, s || 0, ms || 0).getTime(); };
Date.prototype = __DateProto;

// Symbol bootstrap is defined earlier so iterator helpers can use it.

// __forOf: materialize any iterable into an array for for-of loops
var __forOf = function(iterable) {
    if (Array.isArray(iterable)) return iterable;
    if (iterable != null && typeof iterable[Symbol.iterator] === "function") {
        var result = [];
        var iter = iterable[Symbol.iterator]();
        var step = iter.next();
        while (!step.done) {
            result.push(step.value);
            step = iter.next();
        }
        return result;
    }
    return iterable;
};
g.__forOf = __forOf;

var isNaN = function(x) { if (x === undefined) return true; if (typeof x === "number") return $number_isNaN(x); return $number_isNaN($to_number(x)); };
var isFinite = function(x) { return $number_isFinite(x); };
var parseInt = function(s, radix) { return radix === undefined ? $parseInt(s) : $parseInt_radix(s, radix); };
var parseFloat = function(s) {
    if (typeof s === "number") return s;
    if (typeof s !== "string") return 0/0;
    var i = 0;
    var len = s.length;
    while (i < len && (s.charAt(i) === " " || s.charAt(i) === "\t")) i++;
    if (i >= len) return 0/0;
    var neg = false;
    if (s.charAt(i) === "-") { neg = true; i++; }
    else if (s.charAt(i) === "+") { i++; }
    var mantissa = 0;
    var divisor = 1;
    var valid = false;
    var hasDot = false;
    while (i < len) {
        var c = s.charCodeAt(i);
        if (c >= 48 && c <= 57) {
            mantissa = mantissa * 10 + (c - 48);
            if (hasDot) divisor = divisor * 10;
            valid = true;
            i++;
        } else if (c === 46 && !hasDot) {
            hasDot = true;
            i++;
        } else {
            break;
        }
    }
    if (!valid) return 0/0;
    var result;
    if (hasDot) {
        result = mantissa / divisor;
    } else {
        result = mantissa;
    }
    if (i < len && (s.charAt(i) === "e" || s.charAt(i) === "E")) {
        i++;
        var expNeg = false;
        if (i < len && s.charAt(i) === "-") { expNeg = true; i++; }
        else if (i < len && s.charAt(i) === "+") { i++; }
        var exp = 0;
        var expValid = false;
        while (i < len) {
            var ec = s.charCodeAt(i);
            if (ec >= 48 && ec <= 57) { exp = exp * 10 + (ec - 48); expValid = true; i++; }
            else break;
        }
        if (expValid) {
            var mul = 1;
            for (var ei = 0; ei < exp; ei++) mul = mul * 10;
            if (expNeg) result = result / mul;
            else result = result * mul;
        }
    }
    if (neg) result = 0 - result;
    return result;
};
Number.parseFloat = parseFloat;

var _PromProto = {};
var __asyncNewPromise = function(value) {
    var p = {__state: 0, __value: value, __children: undefined, __onFulfilled: undefined, __onRejected: undefined};
    p.__proto__ = _PromProto;
    return p;
};

// Resolve/reject a promise. Function declarations so JsToHL puts them in the
// same TLetRec — they are mutually recursive (_promRes calls _promRej and vice versa).
function _promRes(p, value) {
    if (p.__state !== 1) return;
    // Thenable check: if value is a pending promise, chain it
    if (value !== null && value !== undefined && typeof value === 'object' && value.__state !== undefined) {
        if (value.__state === 0) {
            // Already resolved thenable — resolve with its value
            _promRes(p, value.__value);
            return;
        }
        if (value.__state === 2) {
            _promRej(p, value.__value);
            return;
        }
        // Pending thenable — register p as a child of value
        if (value.__children === undefined) value.__children = [];
        p.__onFulfilled = undefined;
        p.__onRejected = undefined;
        value.__children.push(p);
        return;
    }
    p.__state = 0;
    p.__value = value;
    // Propagate to children
    var children = p.__children;
    if (children !== undefined) {
        for (var ci = 0; ci < children.length; ci++) {
            var ch = children[ci];
            var onF = ch.__onFulfilled;
            if (typeof onF === 'function') {
                try { _promRes(ch, onF(value)); } catch(e) { _promRej(ch, e); }
            } else {
                _promRes(ch, value);
            }
        }
    }
}

function _promRej(p, reason) {
    if (p.__state !== 1) return;
    p.__state = 2;
    p.__value = reason;
    var children = p.__children;
    if (children !== undefined) {
        for (var ci = 0; ci < children.length; ci++) {
            var ch = children[ci];
            var onR = ch.__onRejected;
            if (typeof onR === 'function') {
                try { _promRes(ch, onR(reason)); } catch(e) { _promRej(ch, e); }
            } else {
                _promRej(ch, reason);
            }
        }
    }
}

_PromProto.then = function(onFulfilled, onRejected) {
    var self = $this_arg();
    var child = {__state: 1, __value: undefined, __children: undefined, __onFulfilled: onFulfilled, __onRejected: onRejected};
    child.__proto__ = _PromProto;
    var state = self.__state;
    if (state === 0) {
        $microtask_enqueue(function() {
            var val = self.__value;
            if (typeof onFulfilled === 'function') {
                try { _promRes(child, onFulfilled(val)); } catch(e) { _promRej(child, e); }
            } else {
                _promRes(child, val);
            }
        });
    }
    if (state === 2) {
        $microtask_enqueue(function() {
            var reason = self.__value;
            if (typeof onRejected === 'function') {
                try { _promRes(child, onRejected(reason)); } catch(e) { _promRej(child, e); }
            } else {
                _promRej(child, reason);
            }
        });
    }
    if (state === 1) {
        if (self.__children === undefined) self.__children = [];
        self.__children.push(child);
    }
    return child;
};

_PromProto.catch = function(onRejected) {
    return $this_arg().then(undefined, onRejected);
};

_PromProto.finally = function(onFinally) {
    var self = $this_arg();
    return self.then(
        function(v) { if (typeof onFinally === 'function') onFinally(); return v; },
        function(r) { if (typeof onFinally === 'function') onFinally(); throw r; }
    );
};

// Promise executors are allowed to retain resolve/reject and call them later,
// so they must close over the specific promise rather than a shared temp.
var _pendingPromise = undefined;
var _makePromResolveCb = function(p) { return function(v) { _promRes(p, v); }; };
var _makePromRejectCb = function(p) { return function(r) { _promRej(p, r); }; };

var Promise = function Promise(executor) {
    var p = {__state: 1, __value: undefined, __children: undefined, __onFulfilled: undefined, __onRejected: undefined};
    p.__proto__ = _PromProto;
    if (typeof executor === 'function') {
        executor(_makePromResolveCb(p), _makePromRejectCb(p));
    }
    return p;
};
Promise.resolve = function(value) {
    var p = {__state: 0, __value: value, __children: undefined, __onFulfilled: undefined, __onRejected: undefined};
    p.__proto__ = _PromProto;
    return p;
};
Promise.reject = function(reason) {
    var p = {__state: 2, __value: reason, __children: undefined, __onFulfilled: undefined, __onRejected: undefined};
    p.__proto__ = _PromProto;
    return p;
};
Promise.all = function(promises) {
    var results = [];
    var count = promises.length;
    var resolved = 0;
    var child = {__state: 1, __value: undefined, __children: undefined, __onFulfilled: undefined, __onRejected: undefined};
    child.__proto__ = _PromProto;
    if (count === 0) { _promRes(child, results); return child; }
    for (var i = 0; i < count; i++) {
        var p = promises[i];
        if (p !== null && p !== undefined && typeof p === 'object' && p.__state !== undefined) {
            if (p.__state === 0) {
                results.push(p.__value);
                resolved = resolved + 1;
            } else if (p.__state === 2) {
                _promRej(child, p.__value);
                return child;
            } else {
                // Pending — register child (simplified: just push placeholder)
                results.push(undefined);
                if (p.__children === undefined) p.__children = [];
                p.__children.push(child);
            }
        } else {
            results.push(p);
            resolved = resolved + 1;
        }
    }
    if (resolved === count) _promRes(child, results);
    return child;
};
Promise.race = function(promises) {
    var child = {__state: 1, __value: undefined, __children: undefined, __onFulfilled: undefined, __onRejected: undefined};
    child.__proto__ = _PromProto;
    for (var i = 0; i < promises.length; i++) {
        var p = promises[i];
        if (p !== null && p !== undefined && typeof p === 'object' && p.__state !== undefined) {
            if (p.__state === 0) {
                _promRes(child, p.__value);
                return child;
            }
            if (p.__state === 2) {
                _promRej(child, p.__value);
                return child;
            }
            if (p.__children === undefined) p.__children = [];
            p.__children.push(child);
        } else {
            _promRes(child, p);
            return child;
        }
    }
    return child;
};
Promise.allSettled = function(promises) {
    var results = [];
    var count = promises.length;
    if (count === 0) return Promise.resolve(results);
    for (var i = 0; i < count; i++) {
        var p = promises[i];
        if (p !== null && p !== undefined && typeof p === 'object' && p.__state !== undefined) {
            if (p.__state === 0) {
                results.push({status: "fulfilled", value: p.__value});
            } else if (p.__state === 2) {
                results.push({status: "rejected", reason: p.__value});
            } else {
                results.push({status: "pending"});
            }
        } else {
            results.push({status: "fulfilled", value: p});
        }
    }
    return Promise.resolve(results);
};
Promise.any = function(promises) {
    var count = promises.length;
    if (count === 0) return Promise.reject(new TypeError("All promises were rejected"));
    for (var i = 0; i < count; i++) {
        var p = promises[i];
        if (p !== null && p !== undefined && typeof p === 'object' && p.__state !== undefined) {
            if (p.__state === 0) return Promise.resolve(p.__value);
        } else {
            return Promise.resolve(p);
        }
    }
    return Promise.reject(new TypeError("All promises were rejected"));
};
Promise.prototype = _PromProto;

// Synchronous await helper: extracts resolved value from a promise,
// or returns the value directly if not a promise.
// True async suspension requires CPS-based continuation; this handles
// the common case of awaiting already-resolved promises.
var __awaitSync = function(v) {
    if (v !== null && v !== undefined && typeof v === 'object' && v.__state !== undefined) {
        if (v.__state === 0) return v.__value;
        if (v.__state === 2) throw v.__value;
        return undefined;
    }
    return v;
};

// for...of helper: materialize any iterable into an array
// Fast path: arrays pass through; otherwise use Symbol.iterator protocol
function __forOf(iterable) {
    if (iterable === null || iterable === undefined) throw new TypeError("Cannot iterate over " + iterable);
    if (Array.isArray(iterable)) return iterable;
    if (typeof iterable === "string") {
        var chars = [];
        for (var si = 0; si < iterable.length; si++) chars.push(iterable[si]);
        return chars;
    }
    var iterFn = iterable[Symbol.iterator];
    if (typeof iterFn === "function") {
        var iter = iterFn.call(iterable);
        var result = [];
        var next = iter.next();
        while (!next.done) {
            result.push(next.value);
            next = iter.next();
        }
        return result;
    }
    // Array-like fallback (arguments, NodeList, etc.)
    if (typeof iterable.length === "number") {
        var arr = [];
        for (var ai = 0; ai < iterable.length; ai++) arr.push(iterable[ai]);
        return arr;
    }
    throw new TypeError("object is not iterable");
}

var Function = function Function() {
    var args = [];
    for (var i = 0; i < arguments.length; i++) {
        args.push(arguments[i] !== undefined ? "" + arguments[i] : "");
    }
    if (args.length === 0) args.push("");
    return $dyn_compile(args);
};

// AsyncFunction: used by Alpine.js (discovered via Object.getPrototypeOf(async function(){}).constructor)
var __AsyncFunctionProto = Object.create(Function.prototype);
var AsyncFunction = function() {
    var args = [];
    for (var i = 0; i < arguments.length; i++) {
        args.push(arguments[i] !== undefined ? "" + arguments[i] : "");
    }
    if (args.length === 0) args.push("");
    var body = args[args.length - 1];
    var params = [];
    for (var j = 0; j < args.length - 1; j++) params.push(args[j]);
    var src = "(async function(" + params.join(",") + ") { " + body + " })";
    return $dyn_compile([src]);
};
AsyncFunction.prototype = __AsyncFunctionProto;
__AsyncFunctionProto.constructor = AsyncFunction;
// Patch Object.getPrototypeOf so async function closures report AsyncFunction.prototype
var __origGetPrototypeOf = Object.getPrototypeOf;
Object.getPrototypeOf = function(obj) {
    var p = __origGetPrototypeOf(obj);
    if (p === undefined && typeof obj === "function") return __FunctionProto;
    return p;
};

function Error(msg) {
    var self = (this instanceof Error) ? this : Object.create(Error.prototype);
    self.name = "Error";
    self.message = msg !== undefined ? msg : "";
    self.stack = "";
    return self;
}
function TypeError(msg) {
    var self = (this instanceof TypeError) ? this : Object.create(TypeError.prototype);
    self.name = "TypeError";
    self.message = msg !== undefined ? msg : "";
    self.stack = "";
    return self;
}
TypeError.prototype = Object.create(Error.prototype);
TypeError.prototype.constructor = TypeError;
function RangeError(msg) {
    var self = (this instanceof RangeError) ? this : Object.create(RangeError.prototype);
    self.name = "RangeError";
    self.message = msg !== undefined ? msg : "";
    self.stack = "";
    return self;
}
RangeError.prototype = Object.create(Error.prototype);
RangeError.prototype.constructor = RangeError;
function SyntaxError(msg) {
    var self = (this instanceof SyntaxError) ? this : Object.create(SyntaxError.prototype);
    self.name = "SyntaxError";
    self.message = msg !== undefined ? msg : "";
    self.stack = "";
    return self;
}
SyntaxError.prototype = Object.create(Error.prototype);
SyntaxError.prototype.constructor = SyntaxError;
function ReferenceError(msg) {
    var self = (this instanceof ReferenceError) ? this : Object.create(ReferenceError.prototype);
    self.name = "ReferenceError";
    self.message = msg !== undefined ? msg : "";
    self.stack = "";
    return self;
}
ReferenceError.prototype = Object.create(Error.prototype);
ReferenceError.prototype.constructor = ReferenceError;
function URIError(msg) {
    var self = (this instanceof URIError) ? this : Object.create(URIError.prototype);
    self.name = "URIError";
    self.message = msg !== undefined ? msg : "";
    self.stack = "";
    return self;
}
URIError.prototype = Object.create(Error.prototype);
URIError.prototype.constructor = URIError;
var EvalError = function(msg) {
    var self = (this instanceof EvalError) ? this : Object.create(EvalError.prototype);
    self.name = "EvalError";
    self.message = msg !== undefined ? msg : "";
    self.stack = "";
    return self;
};
EvalError.prototype = Object.create(Error.prototype);
EvalError.prototype.constructor = EvalError;
Error.prototype.toString = function() {
    var name = this.name !== undefined ? this.name : "Error";
    var msg = this.message !== undefined ? this.message : "";
    if (name === "") return msg;
    if (msg === "") return name;
    return name + ": " + msg;
};

// Map constructor (simple array-backed implementation)
var Map = function Map(entries) {
    this.__keys = [];
    this.__vals = [];
    this.size = 0;
    if (entries !== undefined && entries !== null) {
        for (var mi = 0; mi < entries.length; mi++) {
            this.set(entries[mi][0], entries[mi][1]);
        }
    }
};
Map.prototype = {};
Map.prototype.set = function(key, value) {
    var i = 0;
    while (i < this.__keys.length) {
        var k = this.__keys[i];
        if (k === key || (k !== k && key !== key)) {
            this.__vals[i] = value;
            return this;
        }
        i = i + 1;
    }
    this.__keys.push(key);
    this.__vals.push(value);
    this.size = this.__keys.length;
    return this;
};
Map.prototype.get = function(key) {
    var i = 0;
    while (i < this.__keys.length) {
        var k = this.__keys[i];
        if (k === key || (k !== k && key !== key)) return this.__vals[i];
        i = i + 1;
    }
    return undefined;
};
Map.prototype.has = function(key) {
    var i = 0;
    while (i < this.__keys.length) {
        var k = this.__keys[i];
        if (k === key || (k !== k && key !== key)) return true;
        i = i + 1;
    }
    return false;
};
Map.prototype.delete = function(key) {
    var i = 0;
    while (i < this.__keys.length) {
        var k = this.__keys[i];
        if (k === key || (k !== k && key !== key)) {
            this.__keys.splice(i, 1);
            this.__vals.splice(i, 1);
            this.size = this.__keys.length;
            return true;
        }
        i = i + 1;
    }
    return false;
};
Map.prototype.forEach = function(fn) {
    var i = 0;
    while (i < this.__keys.length) {
        fn(this.__vals[i], this.__keys[i], this);
        i = i + 1;
    }
};
Map.prototype.entries = function() {
    var keys = this.__keys;
    var vals = this.__vals;
    var idx = 0;
    var iter = { next: function() {
        if (idx < keys.length) {
            var pair = [keys[idx], vals[idx]];
            idx = idx + 1;
            return {value: pair, done: false};
        }
        return {value: undefined, done: true};
    }};
    iter[Symbol.iterator] = function() { return iter; };
    return iter;
};
Map.prototype[Symbol.iterator] = function() { return this.entries(); };
Map.prototype.keys = function() {
    var keys = this.__keys;
    var idx = 0;
    var iter = { next: function() {
        if (idx < keys.length) { var v = keys[idx]; idx = idx + 1; return {value: v, done: false}; }
        return {value: undefined, done: true};
    }};
    iter[Symbol.iterator] = function() { return iter; };
    return iter;
};
Map.prototype.values = function() {
    var vals = this.__vals;
    var idx = 0;
    var iter = { next: function() {
        if (idx < vals.length) { var v = vals[idx]; idx = idx + 1; return {value: v, done: false}; }
        return {value: undefined, done: true};
    }};
    iter[Symbol.iterator] = function() { return iter; };
    return iter;
};
Map.prototype.clear = function() {
    this.__keys = [];
    this.__vals = [];
    this.size = 0;
};

// Set constructor (simple array-backed implementation)
var Set = function Set(items) {
    this.__items = [];
    this.size = 0;
    if (items !== undefined && items !== null) {
        for (var si = 0; si < items.length; si++) {
            this.add(items[si]);
        }
    }
};
Set.prototype = {};
Set.prototype.add = function(value) {
    var i = 0;
    while (i < this.__items.length) {
        var item = this.__items[i];
        if (item === value || (item !== item && value !== value)) return this;
        i = i + 1;
    }
    this.__items.push(value);
    this.size = this.__items.length;
    return this;
};
Set.prototype.has = function(value) {
    var i = 0;
    while (i < this.__items.length) {
        var item = this.__items[i];
        if (item === value || (item !== item && value !== value)) return true;
        i = i + 1;
    }
    return false;
};
Set.prototype.delete = function(value) {
    var i = 0;
    while (i < this.__items.length) {
        var item = this.__items[i];
        if (item === value || (item !== item && value !== value)) {
            this.__items.splice(i, 1);
            this.size = this.__items.length;
            return true;
        }
        i = i + 1;
    }
    return false;
};
Set.prototype.forEach = function(fn) {
    var i = 0;
    while (i < this.__items.length) {
        fn(this.__items[i], this.__items[i], this);
        i = i + 1;
    }
};
Set.prototype.values = function() {
    var items = this.__items;
    var idx = 0;
    var iter = { next: function() {
        if (idx < items.length) { var v = items[idx]; idx = idx + 1; return {value: v, done: false}; }
        return {value: undefined, done: true};
    }};
    iter[Symbol.iterator] = function() { return iter; };
    return iter;
};
Set.prototype.keys = function() { return this.values(); };
Set.prototype.entries = function() {
    var items = this.__items;
    var idx = 0;
    var iter = { next: function() {
        if (idx < items.length) { var v = items[idx]; idx = idx + 1; return {value: [v, v], done: false}; }
        return {value: undefined, done: true};
    }};
    iter[Symbol.iterator] = function() { return iter; };
    return iter;
};
Set.prototype[Symbol.iterator] = function() { return this.values(); };
Set.prototype.clear = function() {
    this.__items = [];
    this.size = 0;
};

// WeakMap (non-weak, array-backed — sufficient for correctness tests)
var WeakMap = function WeakMap(entries) {
    this.__keys = [];
    this.__vals = [];
    if (entries) {
        for (var i = 0; i < entries.length; i++) {
            this.set(entries[i][0], entries[i][1]);
        }
    }
};
WeakMap.prototype = {};
WeakMap.prototype.set = function(key, value) {
    var i = 0;
    while (i < this.__keys.length) {
        if (this.__keys[i] === key) { this.__vals[i] = value; return this; }
        i = i + 1;
    }
    this.__keys.push(key);
    this.__vals.push(value);
    return this;
};
WeakMap.prototype.get = function(key) {
    var i = 0;
    while (i < this.__keys.length) {
        if (this.__keys[i] === key) return this.__vals[i];
        i = i + 1;
    }
    return undefined;
};
WeakMap.prototype.has = function(key) {
    var i = 0;
    while (i < this.__keys.length) {
        if (this.__keys[i] === key) return true;
        i = i + 1;
    }
    return false;
};
WeakMap.prototype.delete = function(key) {
    var i = 0;
    while (i < this.__keys.length) {
        if (this.__keys[i] === key) {
            this.__keys.splice(i, 1);
            this.__vals.splice(i, 1);
            return true;
        }
        i = i + 1;
    }
    return false;
};

// WeakSet (non-weak, array-backed)
var WeakSet = function WeakSet(entries) {
    this.__items = [];
    if (entries) {
        for (var i = 0; i < entries.length; i++) {
            this.add(entries[i]);
        }
    }
};
WeakSet.prototype = {};
WeakSet.prototype.add = function(value) {
    var i = 0;
    while (i < this.__items.length) {
        if (this.__items[i] === value) return this;
        i = i + 1;
    }
    this.__items.push(value);
    return this;
};
WeakSet.prototype.has = function(value) {
    var i = 0;
    while (i < this.__items.length) {
        if (this.__items[i] === value) return true;
        i = i + 1;
    }
    return false;
};
WeakSet.prototype.delete = function(value) {
    var i = 0;
    while (i < this.__items.length) {
        if (this.__items[i] === value) {
            this.__items.splice(i, 1);
            return true;
        }
        i = i + 1;
    }
    return false;
};

var __compiledCount = function() { return $lazy_compiled_count(); };
var __TypeErrorNullObj = new TypeError("Cannot read properties of null");
var __TypeErrorUndefinedObj = new TypeError("Cannot read properties of undefined");
var queueMicrotask = function(cb) {
    if (typeof cb === 'function') $microtask_enqueue(cb);
};

// NaN and Infinity
g.NaN = 0/0;
g.Infinity = 1/0;

// Public globals on globalThis
g.Array = Array; g.Math = Math; g.Number = Number; g.Boolean = Boolean;
g.String = String; g.Object = Object; g.Symbol = Symbol; g.JSON = JSON;
g.console = console; g.Date = Date; g.Promise = Promise; g.Function = Function;
g.Map = Map; g.Set = Set; g.RegExp = RegExp;
g.WeakMap = WeakMap; g.WeakSet = WeakSet;
g.Error = Error; g.TypeError = TypeError; g.RangeError = RangeError;
g.SyntaxError = SyntaxError; g.ReferenceError = ReferenceError;
g.URIError = URIError; g.EvalError = EvalError;
g.isNaN = isNaN; g.isFinite = isFinite;
g.parseInt = parseInt; g.parseFloat = parseFloat;
g.queueMicrotask = queueMicrotask;
g.__compiledCount = __compiledCount;

// Promise internals on globalThis (needed by bridge/runtime)
g._PromProto = _PromProto; g._promRes = _promRes; g._promRej = _promRej;
g._pendingPromise = _pendingPromise; g._promResolveCb = _promResolveCb;
g._promRejectCb = _promRejectCb;
g.__awaitSync = __awaitSync;

// ============================
// Proxy
// ============================
var Proxy = function(target, handler) {
    if (target === undefined || target === null) throw new TypeError("Cannot create proxy with a non-object as target");
    if (handler === undefined || handler === null) throw new TypeError("Cannot create proxy with a non-object as handler");
    var getTrap = typeof handler.get === "function" ? handler.get : function(t, p) { return t[p]; };
    var setTrap = typeof handler.set === "function" ? handler.set : function(t, p, v) { t[p] = v; return true; };
    var hasTrap = typeof handler.has === "function" ? handler.has : function(t, p) { return p in t; };
    var proxy = $proxy_create(target, handler, getTrap, setTrap, hasTrap);
    if (typeof handler.deleteProperty === "function") {
        $proxy_set_delete_trap(proxy, handler.deleteProperty);
    }
    return proxy;
};
g.Proxy = Proxy;

// ============================
// Reflect
// ============================
var Reflect = {
    get: function(target, prop, receiver) {
        if (receiver === undefined) receiver = target;
        return target[prop];
    },
    set: function(target, prop, value, receiver) {
        target[prop] = value;
        return true;
    },
    has: function(target, prop) {
        return prop in target;
    },
    deleteProperty: function(target, prop) {
        delete target[prop];
        return true;
    },
    ownKeys: function(target) {
        return Object.getOwnPropertyNames(target);
    },
    apply: function(target, thisArg, args) {
        return $fn_apply(target, thisArg, args);
    },
    construct: function(target, args, newTarget) {
        if (newTarget === undefined) newTarget = target;
        var obj = Object.create(newTarget.prototype || Object.prototype);
        var result = $fn_apply(target, obj, args);
        if (typeof result === "object" && result !== null) return result;
        return obj;
    },
    getPrototypeOf: function(target) {
        return target.__proto__;
    },
    defineProperty: function(target, prop, desc) {
        Object.defineProperty(target, prop, desc);
        return true;
    },
    getOwnPropertyDescriptor: function(target, prop) {
        return Object.getOwnPropertyDescriptor(target, prop);
    },
    isExtensible: function(target) { return Object.isExtensible(target); },
    preventExtensions: function(target) { Object.preventExtensions(target); return true; }
};
g.Reflect = Reflect;

// URI encoding/decoding (pure JS fallback for --run mode; bridge prelude overrides with native impl)
var __hexChars = "0123456789ABCDEF";
function __byteToHex(b) {
    return "%" + __hexChars.charAt((b >> 4) & 15) + __hexChars.charAt(b & 15);
}
function __hexVal(c) {
    if (c >= 48 && c <= 57) return c - 48;
    if (c >= 65 && c <= 70) return c - 55;
    if (c >= 97 && c <= 102) return c - 87;
    return -1;
}
var encodeURIComponent = function(str) {
    str = "" + str;
    var result = "";
    for (var i = 0; i < str.length; i++) {
        var c = str.charCodeAt(i);
        if ((c >= 65 && c <= 90) || (c >= 97 && c <= 122) || (c >= 48 && c <= 57) ||
            c === 45 || c === 95 || c === 46 || c === 33 || c === 126 || c === 42 || c === 39 || c === 40 || c === 41) {
            result = result + str.charAt(i);
        } else if (c < 128) {
            result = result + __byteToHex(c);
        } else if (c < 2048) {
            result = result + __byteToHex(192 | (c >> 6)) + __byteToHex(128 | (c & 63));
        } else {
            result = result + __byteToHex(224 | (c >> 12)) + __byteToHex(128 | ((c >> 6) & 63)) + __byteToHex(128 | (c & 63));
        }
    }
    return result;
};
var decodeURIComponent = function(str) {
    str = "" + str;
    var result = "";
    var i = 0;
    while (i < str.length) {
        if (str.charAt(i) === "%" && i + 2 < str.length) {
            var h1 = __hexVal(str.charCodeAt(i+1));
            var h2 = __hexVal(str.charCodeAt(i+2));
            if (h1 >= 0 && h2 >= 0) {
                var b = h1 * 16 + h2;
                if (b < 128) {
                    result = result + $str_fromCharCode(b);
                    i = i + 3;
                } else if ((b & 224) === 192 && i + 5 < str.length) {
                    var b2 = __hexVal(str.charCodeAt(i+4)) * 16 + __hexVal(str.charCodeAt(i+5));
                    result = result + $str_fromCharCode(((b & 31) << 6) | (b2 & 63));
                    i = i + 6;
                } else if ((b & 240) === 224 && i + 8 < str.length) {
                    var b2 = __hexVal(str.charCodeAt(i+4)) * 16 + __hexVal(str.charCodeAt(i+5));
                    var b3 = __hexVal(str.charCodeAt(i+7)) * 16 + __hexVal(str.charCodeAt(i+8));
                    result = result + $str_fromCharCode(((b & 15) << 12) | ((b2 & 63) << 6) | (b3 & 63));
                    i = i + 9;
                } else {
                    result = result + $str_fromCharCode(b);
                    i = i + 3;
                }
            } else {
                result = result + "%";
                i = i + 1;
            }
        } else {
            result = result + str.charAt(i);
            i = i + 1;
        }
    }
    return result;
};
var __uriReserved = ";/?:@&=+$,#";
var encodeURI = function(str) {
    str = "" + str;
    var result = "";
    for (var i = 0; i < str.length; i++) {
        var ch = str.charAt(i);
        if (__uriReserved.indexOf(ch) >= 0) {
            result = result + ch;
        } else {
            result = result + encodeURIComponent(ch);
        }
    }
    return result;
};
var decodeURI = decodeURIComponent;
g.encodeURIComponent = encodeURIComponent; g.decodeURIComponent = decodeURIComponent;
g.encodeURI = encodeURI; g.decodeURI = decodeURI;

// Prototype internals on globalThis (needed by bridge prelude)
g.__ArrayProto = __ArrayProto; g.__StringProto = __StringProto;
g.__NumberProto = __NumberProto; g.__BooleanProto = __BooleanProto;
g.__ObjectProto = __ObjectProto; g.__FunctionProto = __FunctionProto;
g.__RegExpProto = __RegExpProto;
g.__forin_keys = __forin_keys;

// TypeError objects on globalThis (needed by bridge)
g.__TypeErrorNullObj = __TypeErrorNullObj;
g.__TypeErrorUndefinedObj = __TypeErrorUndefinedObj;

// Connect prototype chains: all built-in prototypes inherit from Object.prototype
__ArrayProto.__proto__ = __ObjectProto;
__StringProto.__proto__ = __ObjectProto;
__FunctionProto.__proto__ = __ObjectProto;
__NumberProto.__proto__ = __ObjectProto;
__BooleanProto.__proto__ = __ObjectProto;
__RegExpProto.__proto__ = __ObjectProto;
__DateProto.__proto__ = __ObjectProto;

// Set constructor properties on built-in prototypes
__ObjectProto.constructor = Object;
__ArrayProto.constructor = Array;
__FunctionProto.constructor = Function;
__NumberProto.constructor = Number;
__BooleanProto.constructor = Boolean;
__StringProto.constructor = String;
__RegExpProto.constructor = RegExp;
__DateProto.constructor = Date;

// Set __proto__ of built-in constructors to Function.prototype
// (so that e.g. Object instanceof Object works via Object → Function.prototype → Object.prototype)
Object.__proto__ = __FunctionProto;
Array.__proto__ = __FunctionProto;
Function.__proto__ = __FunctionProto;
Number.__proto__ = __FunctionProto;
Boolean.__proto__ = __FunctionProto;
String.__proto__ = __FunctionProto;
RegExp.__proto__ = __FunctionProto;
Date.__proto__ = __FunctionProto;

// Mark all built-in prototype methods as non-enumerable (writable+configurable = 5)
function __markNonEnum(proto) {
    var ks = $obj_keys_enum(proto);
    for (var i = 0; i < ks.length; i++) {
        $obj_set_prop_flags(proto, ks[i], 5);
    }
}
__markNonEnum(__ObjectProto);
__markNonEnum(__ArrayProto);
__markNonEnum(__StringProto);
__markNonEnum(__NumberProto);
__markNonEnum(__BooleanProto);
__markNonEnum(__FunctionProto);
Object.defineProperty(__FunctionProto, "name", { get: function() {
    var fn = $this_arg();
    var n = $bc_func_get_name(fn);
    return n !== undefined ? n : "";
}});
__markNonEnum(__RegExpProto);
Object.defineProperty(__RegExpProto, "source", { get: function() {
    return $regex_get_source($this_arg());
}});
Object.defineProperty(__RegExpProto, "flags", { get: function() {
    var bits = $regex_get_flags_bits($this_arg());
    var f = "";
    if (bits & 1) f = f + "g";
    if (bits & 2) f = f + "i";
    if (bits & 4) f = f + "m";
    if (bits & 8) f = f + "s";
    return f;
}});
Object.defineProperty(__RegExpProto, "global", { get: function() {
    return ($regex_get_flags_bits($this_arg()) & 1) !== 0;
}});
Object.defineProperty(__RegExpProto, "ignoreCase", { get: function() {
    return ($regex_get_flags_bits($this_arg()) & 2) !== 0;
}});
Object.defineProperty(__RegExpProto, "multiline", { get: function() {
    return ($regex_get_flags_bits($this_arg()) & 4) !== 0;
}});
Object.defineProperty(__RegExpProto, "lastIndex", {
    get: function() { return $regex_get_last_index($this_arg()); },
    set: function(v) { $regex_set_last_index($this_arg(), v); }
});
__markNonEnum(__DateProto);

// String iterator for for...of
__StringProto[Symbol.iterator] = function() {
    var s = "" + $this_arg();
    var i = 0;
    var len = s.length;
    return {
        next: function() {
            if (i >= len) return { value: undefined, done: true };
            var ch = s.charAt(i);
            i = i + 1;
            return { value: ch, done: false };
        }
    };
};

// Array iterator for for...of
__ArrayProto[Symbol.iterator] = function() {
    var arr = $this_arg();
    var i = 0;
    var len = arr.length;
    var iter = {
        next: function() {
            if (i >= len) return { value: undefined, done: true };
            var v = arr[i];
            i = i + 1;
            return { value: v, done: false };
        }
    };
    iter[Symbol.iterator] = function() { return iter; };
    return iter;
};

// Store prototypes and prebuilt objects in runtime context
$context_set("string_proto", __StringProto);
$context_set("number_proto", __NumberProto);
$context_set("boolean_proto", __BooleanProto);
$context_set("function_proto", __FunctionProto);
$context_set("array_proto", __ArrayProto);
$context_set("object_proto", __ObjectProto);
$context_set("regexp_proto", __RegExpProto);
$context_set("type_error_null", __TypeErrorNullObj);
$context_set("type_error_undefined", __TypeErrorUndefinedObj);

// Wire constructor.prototype links
Function.prototype = __FunctionProto;
__FunctionProto.constructor = Function;
RegExp.prototype = __RegExpProto;

// Dynamic import: import(specifier) → Promise resolving to module namespace
var __dynamicImport = function(specifier) {
    return Promise.resolve($dynamic_import(specifier));
};
g.__dynamicImport = __dynamicImport;

// Per-module URL cache — shared across dynamic import calls.
// compileModuleGraph emits code that checks/populates this cache.
var __esmCache = {};
g.__esmCache = __esmCache;

// MessageChannel polyfill
g.MessageChannel = function() {
    var port1 = { onmessage: null };
    var port2 = { onmessage: null };
    port1.postMessage = function(data) {
        if (port2.onmessage) setTimeout(function() { port2.onmessage({ data: data }); }, 0);
    };
    port2.postMessage = function(data) {
        if (port1.onmessage) setTimeout(function() { port1.onmessage({ data: data }); }, 0);
    };
    port1.close = function() {};
    port2.close = function() {};
    this.port1 = port1;
    this.port2 = port2;
};

// performance polyfill (React scheduler uses performance.now())
if (typeof g.performance === "undefined") {
    g.performance = { now: function() { return Date.now(); } };
}

// requestAnimationFrame/requestIdleCallback polyfills (overridden by bridge in browser mode)
if (typeof g.requestAnimationFrame === "undefined") {
    var __rafId = 1;
    g.requestAnimationFrame = function(cb) { var id = __rafId; __rafId = __rafId + 1; setTimeout(function() { cb(Date.now()); }, 16); return id; };
    g.cancelAnimationFrame = function(id) {};
}
if (typeof g.requestIdleCallback === "undefined") {
    g.requestIdleCallback = function(cb) { return setTimeout(function() { cb({ didTimeout: false, timeRemaining: function() { return 50; } }); }, 0); };
    g.cancelIdleCallback = function(id) { clearTimeout(id); };
}

// globalThis aliases
g.globalThis = g; g.self = g; g.global = g;
g.undefined = undefined;
})(this)
"""

/// Load and compile the prelude
/// The prelude IIFE sets globals on globalThis directly and uses $context_set
/// to store prototypes in the runtime context. After execution, load() populates
/// the globalStore for compiler const-folding.
let load (jit: Js.Asm.Jit.JitCompiler) : unit =
    // Compile with builtin access ($ syntax → EBuiltinCall rewrite)
    let func = compilePrelude jit preludeSource

    // Run prelude — the IIFE sets everything up on globalThis and context
    let _result = runWithHeap func

    // Sync alloc pointer after prelude execution (JIT may have bumped it)
    let heap = Js.Runtime.Heap.get()
    heap.SyncWithJitAllocPtr(Js.Runtime.Context.readCtx(int Js.Runtime.Context.ContextOffsets.AllocPtr))

    // Populate globalStore from globalThis for compiler const-folding
    let mutable registered = 0

    // Read all public globals from globalThis into globalStore
    let globalNames =
        ["Array"; "Math"; "Number"; "Boolean"; "String"; "Object"; "Symbol"; "JSON";
         "console"; "Date"; "Promise"; "Function"; "Map"; "Set"; "RegExp";
         "WeakMap"; "WeakSet"; "Error"; "TypeError"; "RangeError"; "SyntaxError";
         "ReferenceError"; "URIError"; "EvalError";
         "isNaN"; "isFinite"; "parseInt"; "parseFloat";
         "queueMicrotask"; "__compiledCount";
         "_PromProto"; "_promRes"; "_promRej"; "__awaitSync";
         "_pendingPromise"; "_promResolveCb"; "_promRejectCb";
         "__js_instanceof";
         "__ArrayProto"; "__StringProto"; "__NumberProto"; "__BooleanProto";
         "__ObjectProto"; "__FunctionProto"; "__RegExpProto";
         "__TypeErrorNullObj"; "__TypeErrorUndefinedObj"]
    for name in globalNames do
        let value = Js.Runtime.NetRuntime.getGlobalProperty name
        if int32 value <> Js.Value.Tagged.jsUndefined then
            Js.Runtime.NetRuntime.setGlobal name value
            registered <- registered + 1

    // Set globalThis/self/global in globalStore (already on globalThis from IIFE)
    let globalThisOff = Js.Runtime.NetRuntime.getGlobalThis()
    Js.Runtime.NetRuntime.setGlobal "globalThis" globalThisOff
    Js.Runtime.NetRuntime.setGlobal "self" globalThisOff
    Js.Runtime.NetRuntime.setGlobal "global" globalThisOff

    // NaN and Infinity are set by the prelude IIFE on globalThis
    // Read them back into globalStore
    let nanVal = Js.Runtime.NetRuntime.getGlobalProperty "NaN"
    if int32 nanVal <> Js.Value.Tagged.jsUndefined then
        Js.Runtime.NetRuntime.setGlobal "NaN" nanVal
    let infVal = Js.Runtime.NetRuntime.getGlobalProperty "Infinity"
    if int32 infVal <> Js.Value.Tagged.jsUndefined then
        Js.Runtime.NetRuntime.setGlobal "Infinity" infVal

    printfn "  Prelude loaded (%d globals)" registered
