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
var __ArrayProto = {};
__ArrayProto.push = function(...items) {
    var self = $this_arg();
    for (var pi = 0; pi < items.length; pi++) {
        $method_arr_push(self, items[pi]);
    }
    return self.length;
};
__ArrayProto.pop = function() { return $method_arr_pop($this_arg()); };
__ArrayProto.shift = function() { return $method_arr_shift($this_arg()); };
__ArrayProto.unshift = function(value) { return $method_arr_unshift($this_arg(), value); };
__ArrayProto.slice = function(start, end) {
    var self = $this_arg();
    if (start === undefined) start = 0;
    if (end === undefined) end = self.length;
    return $method_arr_slice(self, start, end);
};
__ArrayProto.splice = function(start, deleteCount) {
    var self = $this_arg();
    if (deleteCount === undefined) deleteCount = self.length - start;
    return $method_arr_splice(self, start, deleteCount);
};
__ArrayProto.join = function(sep) {
    var self = $this_arg();
    if (sep === undefined) sep = ",";
    return $method_arr_join(self, sep);
};
__ArrayProto.reverse = function() { return $method_arr_reverse($this_arg()); };
__ArrayProto.sort = function(compareFn) {
    var self = $this_arg();
    if (compareFn) {
        var len = self.length;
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
    return $method_arr_sort_numeric(self);
};
__ArrayProto.indexOf = function(elem) { return $method_arr_indexOf($this_arg(), elem); };
__ArrayProto.lastIndexOf = function(elem) {
    var self = $this_arg();
    for (var i = self.length - 1; i >= 0; i--) { if (self[i] === elem) return i; }
    return -1;
};
__ArrayProto.includes = function(elem) { return $method_arr_includes($this_arg(), elem); };
__ArrayProto.concat = function(other) { return $method_arr_concat($this_arg(), other); };
__ArrayProto.forEach = function(fn) {
    var self = $this_arg();
    for (var fi = 0; fi < self.length; fi++) { fn(self[fi], fi, self); }
};
__ArrayProto.map = function(fn) {
    var self = $this_arg();
    var res = [];
    for (var mi = 0; mi < self.length; mi++) { res.push(fn(self[mi], mi, self)); }
    return res;
};
__ArrayProto.filter = function(fn) {
    var self = $this_arg();
    var res = [];
    for (var fi2 = 0; fi2 < self.length; fi2++) {
        if (fn(self[fi2], fi2, self)) { res.push(self[fi2]); }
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
__ArrayProto.find = function(fn) {
    var self = $this_arg();
    for (var fi3 = 0; fi3 < self.length; fi3++) {
        if (fn(self[fi3], fi3, self)) return self[fi3];
    }
    return undefined;
};
__ArrayProto.findIndex = function(fn) {
    var self = $this_arg();
    for (var fi4 = 0; fi4 < self.length; fi4++) {
        if (fn(self[fi4], fi4, self)) return fi4;
    }
    return -1;
};
__ArrayProto.every = function(fn) {
    var self = $this_arg();
    for (var ei = 0; ei < self.length; ei++) {
        if (!fn(self[ei], ei, self)) return false;
    }
    return true;
};
__ArrayProto.some = function(fn) {
    var self = $this_arg();
    for (var si2 = 0; si2 < self.length; si2++) {
        if (fn(self[si2], si2, self)) return true;
    }
    return false;
};
__ArrayProto.fill = function(value) { return $method_arr_fill($this_arg(), value); };
__ArrayProto.at = function(idx) {
    var self = $this_arg();
    if (idx < 0) idx = self.length + idx;
    return self[idx];
};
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
__ArrayProto.keys = function() {
    var self = $this_arg();
    var r = [];
    for (var ki = 0; ki < self.length; ki++) { r.push(ki); }
    return r;
};
__ArrayProto.values = function() {
    var self = $this_arg();
    var r = [];
    for (var vi = 0; vi < self.length; vi++) { r.push(self[vi]); }
    return r;
};
__ArrayProto.entries = function() {
    var self = $this_arg();
    var r = [];
    for (var ei = 0; ei < self.length; ei++) { r.push([ei, self[ei]]); }
    return r;
};
__ArrayProto.flat = function() {
    var self = $this_arg();
    var result = [];
    for (var fi = 0; fi < self.length; fi++) {
        var item = self[fi];
        if ($arr_is_array(item)) {
            for (var fj = 0; fj < item.length; fj++) { result.push(item[fj]); }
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

var Array = {
    __call__: function(n) {
        if (arguments.length === 0) return [];
        if (arguments.length === 1) return $arr_alloc(n);
        var r = [];
        for (var i = 0; i < arguments.length; i++) { r.push(arguments[i]); }
        return r;
    },
    isArray: function(x) { return $arr_is_array(x); },
    from: function(arr, mapFn) {
        var result = [];
        var iterFn = arr[Symbol.iterator];
        if (iterFn) {
            var iter = iterFn.call(arr);
            var idx = 0;
            while (true) {
                var r = iter.next();
                if (r.done) break;
                result.push(mapFn ? mapFn(r.value, idx) : r.value);
                idx = idx + 1;
            }
        } else {
            for (var j = 0; j < arr.length; j++) {
                result.push(mapFn ? mapFn(arr[j], j) : arr[j]);
            }
        }
        return result;
    },
    of: function(...args) { return args; },
    prototype: __ArrayProto
};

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
        var result = args[0];
        for (var i = 1; i < args.length; i++) {
            if (args[i] > result) result = args[i];
        }
        return result;
    },
    min: function(...args) {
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
    hypot: function(a, b) { return $math_hypot(a, b); }
};

var __NumberProto = {
    toString: function(radix) {
        if (radix === undefined || radix === 10) return $to_string($this_arg());
        return $num_toString_radix($this_arg(), radix);
    },
    valueOf: function() { return $this_arg(); },
    toFixed: function(n) { if (n === undefined) n = 0; return $num_toFixed($this_arg(), n); }
};

var __BooleanProto = {
    toString: function() { var self = $this_arg(); if (self) return "true"; return "false"; },
    valueOf: function() { return $this_arg(); }
};

var Number = function(x) { if (x === undefined) return 0; return $to_number(x); };
Number.isNaN = function(x) { return $number_isNaN(x); };
Number.isFinite = function(x) { return $number_isFinite(x); };
Number.isInteger = function(x) { return $number_isInteger(x); };
Number.parseInt = function(s, radix) { return radix === undefined ? $parseInt(s) : $parseInt_radix(s, radix); };
Number.parseFloat = function(s) { return $to_number(s); };
Number.MAX_SAFE_INTEGER = 9007199254740991;
Number.MIN_SAFE_INTEGER = -9007199254740991;
Number.EPSILON = 0;
Number.NaN = 0;
Number.POSITIVE_INFINITY = 0;
Number.NEGATIVE_INFINITY = 0;
Number.prototype = __NumberProto;

var Boolean = function(x) { if (x) return true; return false; };
Boolean.prototype = __BooleanProto;

var __StringProto = {};
__StringProto.replace = function(search, replacement) {
    var self = $this_arg();
    if ($is_regex(search)) {
        if (typeof replacement === 'function') {
            var isGlobal = $regex_is_global(search);
            var result = "";
            var remaining = self;
            for (;;) {
                var m = remaining.match(search);
                if (m === null || m === undefined) { result = result + remaining; break; }
                var matched = m[0];
                var pos = remaining.indexOf(matched);
                var mlen = matched.length;
                if (mlen === 0) mlen = 1;
                result = result + remaining.substring(0, pos) + replacement(matched);
                remaining = remaining.substring(pos + mlen);
                if (!isGlobal) { result = result + remaining; break; }
            }
            return result;
        }
        return $str_replace_re(self, search, replacement);
    }
    if (typeof replacement === 'function') {
        var pos = self.indexOf(search);
        if (pos === -1) return self;
        return self.substring(0, pos) + replacement(search) + self.substring(pos + search.length);
    }
    return $method_str_replace(self, search, replacement);
};
__StringProto.split = function(sep) { return $method_str_split($this_arg(), sep); };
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
__StringProto.substr = function(start, length) {
    var self = $this_arg();
    if (length === undefined) length = self.length - start;
    return $method_str_substr(self, start, length);
};
__StringProto.startsWith = function(prefix) { return $method_str_startsWith($this_arg(), prefix); };
__StringProto.endsWith = function(suffix) { return $method_str_endsWith($this_arg(), suffix); };
__StringProto.includes = function(search) { return $method_str_includes($this_arg(), search); };
__StringProto.repeat = function(count) { return $method_str_repeat($this_arg(), count); };
__StringProto.padStart = function(targetLen, fillStr) {
    if (fillStr === undefined) fillStr = " ";
    return $method_str_padStart($this_arg(), targetLen, fillStr);
};
__StringProto.padEnd = function(targetLen, fillStr) {
    if (fillStr === undefined) fillStr = " ";
    return $method_str_padEnd($this_arg(), targetLen, fillStr);
};
__StringProto.match = function(re) { return $str_match_re($this_arg(), re); };
__StringProto.search = function(re) { return $str_search_re($this_arg(), re); };
__StringProto.at = function(idx) {
    var self = $this_arg();
    if (idx < 0) idx = self.length + idx;
    return self.charAt(idx);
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

var String = function(x) { if (x === undefined) return ""; return $to_string(x); };
String.fromCharCode = function(code) { return $str_fromCharCode(code); };
String.fromCodePoint = function(code) { return $str_fromCharCode(code); };
String.prototype = __StringProto;

var __ObjectProto = {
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
};

var Object = {
    __call__: function(x) { if (x === null || x === undefined) return {}; return x; },
    keys: function(obj) { return $obj_keys_enum(obj); },
    values: function(obj) {
        var ks = $obj_keys_enum(obj);
        var vs = [];
        for (var vi = 0; vi < ks.length; vi++) { vs.push(obj[ks[vi]]); }
        return vs;
    },
    entries: function(obj) {
        var ks = $obj_keys_enum(obj);
        var es = [];
        for (var ei = 0; ei < ks.length; ei++) { es.push([ks[ei], obj[ks[ei]]]); }
        return es;
    },
    assign: function(target, source) {
        if (source !== undefined && source !== null) {
            var keys = $obj_keys_enum(source);
            for (var i = 0; i < keys.length; i++) {
                target[keys[i]] = source[keys[i]];
            }
        }
        return target;
    },
    defineProperty: function(obj, key, desc) {
        var getter = desc.get;
        var setter = desc.set;
        if (getter !== undefined || setter !== undefined) {
            // Accessor descriptor
            var flags = 0;
            var e = desc.enumerable;
            var c = desc.configurable;
            if (e === undefined || e) flags = flags + 2;
            if (c === undefined || c) flags = flags + 4;
            if (getter !== undefined) {
                $obj_set_prop(obj, key, getter);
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
        var value = desc.value;
        $obj_set_prop(obj, key, value);
        var w = desc.writable;
        var e2 = desc.enumerable;
        var c2 = desc.configurable;
        var flags2 = 0;
        if (w === undefined || w) flags2 = flags2 + 1;
        if (e2 === undefined || e2) flags2 = flags2 + 2;
        if (c2 === undefined || c2) flags2 = flags2 + 4;
        $obj_set_prop_flags(obj, key, flags2);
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
    create: function(proto) { var obj = {}; obj.__proto__ = proto; return obj; },
    freeze: function(obj) { return obj; },
    seal: function(obj) { return obj; },
    isFrozen: function(obj) { return false; },
    isSealed: function(obj) { return false; },
    prototype: __ObjectProto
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

var __RegExpProto = {};
__RegExpProto.test = function(str) {
    var re = $this_arg();
    return $regex_test(re, str);
};
__RegExpProto.exec = function(str) {
    var re = $this_arg();
    var result = $str_match_re(str, re);
    return result;
};

var RegExp = function(pattern, flags) {
    if (flags === undefined) flags = "";
    return $regex_compile(pattern, flags);
};

var JSON = {
    stringify: function(x) { return $json_stringify(x); },
    parse: function(s) {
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
            if (pos >= len) return undefined;
            var c = s.charCodeAt(pos);
            if (c === 123) return parseObject();
            if (c === 91) return parseArray();
            if (c === 34) return parseString();
            if (c === 116) { pos = pos + 4; return true; }
            if (c === 102) { pos = pos + 5; return false; }
            if (c === 110) { pos = pos + 4; return null; }
            return parseNumber();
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

        return parseValue();
    }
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
    if (neg) result = 0 - result;
    return result;
};

var _PromProto = {};

// Resolve a promise. Uses __children array (child promise objects) instead of closures.
var _promRes = function(p, value) {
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
            if (ch.__finally) {
                var onF = ch.__onFulfilled;
                if (typeof onF === 'function') onF();
                _promRes(ch, value);
            } else {
                var onF = ch.__onFulfilled;
                if (typeof onF === 'function') {
                    _promRes(ch, onF(value));
                } else {
                    _promRes(ch, value);
                }
            }
        }
    }
};

var _promRej = function(p, reason) {
    if (p.__state !== 1) return;
    p.__state = 2;
    p.__value = reason;
    var children = p.__children;
    if (children !== undefined) {
        for (var ci = 0; ci < children.length; ci++) {
            var ch = children[ci];
            if (ch.__finally) {
                var onR = ch.__onRejected;
                if (typeof onR === 'function') onR();
                _promRej(ch, reason);
            } else {
                var onR = ch.__onRejected;
                if (typeof onR === 'function') {
                    _promRes(ch, onR(reason));
                } else {
                    _promRej(ch, reason);
                }
            }
        }
    }
};

_PromProto.then = function(onFulfilled, onRejected) {
    var self = $this_arg();
    var child = {__state: 1, __value: undefined, __children: undefined, __onFulfilled: onFulfilled, __onRejected: onRejected};
    child.__proto__ = _PromProto;
    var state = self.__state;
    if (state === 0) {
        var val = self.__value;
        if (typeof onFulfilled === 'function') {
            _promRes(child, onFulfilled(val));
        } else {
            _promRes(child, val);
        }
    }
    if (state === 2) {
        var reason = self.__value;
        if (typeof onRejected === 'function') {
            _promRes(child, onRejected(reason));
        } else {
            _promRej(child, reason);
        }
    }
    if (state === 1) {
        // Pending — register child promise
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
    // Simplified finally — just call onFinally and pass through
    // Avoids inner closures which break prelude method return values
    if (self.__state === 0) {
        if (typeof onFinally === 'function') onFinally();
        return Promise.resolve(self.__value);
    }
    if (self.__state === 2) {
        if (typeof onFinally === 'function') onFinally();
        return Promise.reject(self.__value);
    }
    // Pending — chain via .then with data-based approach
    var child = {__state: 1, __value: undefined, __children: undefined, __onFulfilled: onFinally, __onRejected: onFinally, __finally: true};
    child.__proto__ = _PromProto;
    if (self.__children === undefined) self.__children = [];
    self.__children.push(child);
    return child;
};

// Global temp for Promise constructor — avoids inner closures
var _pendingPromise = undefined;
var _promResolveCb = function(v) { _promRes(_pendingPromise, v); };
var _promRejectCb = function(r) { _promRej(_pendingPromise, r); };

var Promise = function(executor) {
    var p = {__state: 1, __value: undefined, __children: undefined, __onFulfilled: undefined, __onRejected: undefined};
    p.__proto__ = _PromProto;
    if (typeof executor === 'function') {
        var saved = _pendingPromise;
        _pendingPromise = p;
        executor(_promResolveCb, _promRejectCb);
        _pendingPromise = saved;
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
Promise.prototype = _PromProto;

var Function = function(a, b, c, d) {
    var args = [];
    if (typeof a !== "undefined") args.push(a);
    if (typeof b !== "undefined") args.push(b);
    if (typeof c !== "undefined") args.push(c);
    if (typeof d !== "undefined") args.push(d);
    return $dyn_compile(args);
};

var Error = function(msg) { this.name = "Error"; this.message = msg !== undefined ? msg : ""; };
var TypeError = function(msg) { this.name = "TypeError"; this.message = msg !== undefined ? msg : ""; };
var RangeError = function(msg) { this.name = "RangeError"; this.message = msg !== undefined ? msg : ""; };
var SyntaxError = function(msg) { this.name = "SyntaxError"; this.message = msg !== undefined ? msg : ""; };
var ReferenceError = function(msg) { this.name = "ReferenceError"; this.message = msg !== undefined ? msg : ""; };
var URIError = function(msg) { this.name = "URIError"; this.message = msg !== undefined ? msg : ""; };
var EvalError = function(msg) { this.name = "EvalError"; this.message = msg !== undefined ? msg : ""; };

// Map constructor (simple array-backed implementation)
var Map = function(entries) {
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
        if (this.__keys[i] === key) {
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
        if (this.__keys[i] === key) return this.__vals[i];
        i = i + 1;
    }
    return undefined;
};
Map.prototype.has = function(key) {
    var i = 0;
    while (i < this.__keys.length) {
        if (this.__keys[i] === key) return true;
        i = i + 1;
    }
    return false;
};
Map.prototype.delete = function(key) {
    var i = 0;
    while (i < this.__keys.length) {
        if (this.__keys[i] === key) {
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
    return { next: function() {
        if (idx < keys.length) {
            var pair = [keys[idx], vals[idx]];
            idx = idx + 1;
            return {value: pair, done: false};
        }
        return {value: undefined, done: true};
    }};
};
Map.prototype[Symbol.iterator] = function() { return this.entries(); };
Map.prototype.clear = function() {
    this.__keys = [];
    this.__vals = [];
    this.size = 0;
};

// Set constructor (simple array-backed implementation)
var Set = function(items) {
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
        if (this.__items[i] === value) return this;
        i = i + 1;
    }
    this.__items.push(value);
    this.size = this.__items.length;
    return this;
};
Set.prototype.has = function(value) {
    var i = 0;
    while (i < this.__items.length) {
        if (this.__items[i] === value) return true;
        i = i + 1;
    }
    return false;
};
Set.prototype.delete = function(value) {
    var i = 0;
    while (i < this.__items.length) {
        if (this.__items[i] === value) {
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
Set.prototype.clear = function() {
    this.__items = [];
    this.size = 0;
};

// WeakMap (non-weak, array-backed — sufficient for correctness tests)
var WeakMap = function() {
    this.__keys = [];
    this.__vals = [];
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
var WeakSet = function() {
    this.__items = [];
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

var __globals = {
    Array: Array,
    Math: Math,
    Number: Number,
    Boolean: Boolean,
    String: String,
    Object: Object,
    Symbol: Symbol,
    JSON: JSON,
    console: console,
    Date: Date,
    Promise: Promise,
    Function: Function,
    Map: Map,
    Set: Set,
    RegExp: RegExp,
    WeakMap: WeakMap,
    WeakSet: WeakSet,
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
    __StringProto: __StringProto,
    __NumberProto: __NumberProto,
    __BooleanProto: __BooleanProto,
    __ArrayProto: __ArrayProto,
    __ObjectProto: __ObjectProto,
    __RegExpProto: __RegExpProto,
    __PromiseProto: _PromProto,
    _PromProto: _PromProto,
    _promRes: _promRes,
    _promRej: _promRej,
    _pendingPromise: _pendingPromise,
    _promResolveCb: _promResolveCb,
    _promRejectCb: _promRejectCb,
    __compiledCount: __compiledCount,
    __TypeErrorNullObj: __TypeErrorNullObj,
    __TypeErrorUndefinedObj: __TypeErrorUndefinedObj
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
        let globalNames = Js.Compile.JsToHL.getGlobalNames()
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

        // Store prototype addresses in RuntimeContext for IC slow path primitive dispatch
        let fnProtoValue = getGlobalProp "__FunctionProto"
        if int32 fnProtoValue <> Js.Value.Tagged.jsUndefined && (fnProtoValue &&& 7L) = 0L then
            Js.Runtime.Context.writeCtx64 (int Js.Runtime.Context.ContextOffsets.FunctionProtoAddr) fnProtoValue
            printfn "  Function.prototype stored at offset %d" fnProtoValue

        let strProtoValue = getGlobalProp "__StringProto"
        if int32 strProtoValue <> Js.Value.Tagged.jsUndefined && (strProtoValue &&& 7L) = 0L then
            Js.Runtime.Context.writeCtx64 (int Js.Runtime.Context.ContextOffsets.StringProtoAddr) strProtoValue

        let numProtoValue = getGlobalProp "__NumberProto"
        if int32 numProtoValue <> Js.Value.Tagged.jsUndefined && (numProtoValue &&& 7L) = 0L then
            Js.Runtime.Context.writeCtx64 (int Js.Runtime.Context.ContextOffsets.NumberProtoAddr) numProtoValue

        let boolProtoValue = getGlobalProp "__BooleanProto"
        if int32 boolProtoValue <> Js.Value.Tagged.jsUndefined && (boolProtoValue &&& 7L) = 0L then
            Js.Runtime.Context.writeCtx64 (int Js.Runtime.Context.ContextOffsets.BooleanProtoAddr) boolProtoValue

        let arrProtoValue = getGlobalProp "__ArrayProto"
        if int32 arrProtoValue <> Js.Value.Tagged.jsUndefined && (arrProtoValue &&& 7L) = 0L then
            Js.Runtime.Context.writeCtx64 (int Js.Runtime.Context.ContextOffsets.ArrayProtoAddr) arrProtoValue

        let objProtoValue = getGlobalProp "__ObjectProto"
        if int32 objProtoValue <> Js.Value.Tagged.jsUndefined && (objProtoValue &&& 7L) = 0L then
            Js.Runtime.Context.writeCtx64 (int Js.Runtime.Context.ContextOffsets.ObjectProtoAddr) objProtoValue

        let regexpProtoValue = getGlobalProp "__RegExpProto"
        if int32 regexpProtoValue <> Js.Value.Tagged.jsUndefined && (regexpProtoValue &&& 7L) = 0L then
            Js.Runtime.Context.writeCtx64 (int Js.Runtime.Context.ContextOffsets.RegExpProtoAddr) regexpProtoValue

        // Prebuilt TypeError objects used by native throw trampoline.
        let typeErrorNullValue = getGlobalProp "__TypeErrorNullObj"
        if int32 typeErrorNullValue <> Js.Value.Tagged.jsUndefined && (typeErrorNullValue &&& 7L) = 0L then
            Js.Runtime.Context.writeCtx64 (int Js.Runtime.Context.ContextOffsets.TypeErrorNullValue) typeErrorNullValue

        let typeErrorUndefValue = getGlobalProp "__TypeErrorUndefinedObj"
        if int32 typeErrorUndefValue <> Js.Value.Tagged.jsUndefined && (typeErrorUndefValue &&& 7L) = 0L then
            Js.Runtime.Context.writeCtx64 (int Js.Runtime.Context.ContextOffsets.TypeErrorUndefinedValue) typeErrorUndefValue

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
/// Delegates to JsToHL.isPreludeGlobal — single source of truth
let isGlobal = Js.Compile.JsToHL.isPreludeGlobal

/// Get the full list of global names defined by the prelude
/// Delegates to JsToHL.getGlobalNames — single source of truth
let getGlobalNames = Js.Compile.JsToHL.getGlobalNames
