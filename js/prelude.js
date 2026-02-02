// JavaScript Prelude
// Loaded at startup with access to __intrinsic.* functions
// User code CANNOT access __intrinsic

// ============================================================================
// Promise - implemented via privileged intrinsics
// ============================================================================
// Promise is NOT implemented in JS because:
// 1. resolve/reject could be stored and called multiple times
// 2. This would violate OneShot continuation linearity
// 3. Users could modify Promise.prototype
//
// Promise intrinsics (defined in QuoteLang.fs):
// - __promise_create() -> creates pending promise
// - __promise_get_state(p) -> 0=resolved, 1=pending, 2=rejected
// - __promise_get_value(p) -> get resolved/rejected value
// - __promise_resolve(p, v) -> resolve (returns 1 if ok, 0 if already settled)
// - __promise_reject(p, e) -> reject (returns 1 if ok, 0 if already settled)
// - __promise_set_continuation(p, k) -> save continuation for await
// - __promise_get_continuation(p) -> get saved continuation
//
// The 'await' keyword compiles to CpsAwait which uses these intrinsics.

// Array.prototype.push - add element to end
Array.prototype.push = function(value) {
    var newLength = __intrinsic.arrayPush(this, value);
    return newLength;
};

// Array.prototype.map - transform elements
Array.prototype.map = function(callback) {
    var len = this.length;
    var result = __intrinsic.allocArray(len);

    for (var i = 0; i < len; i = i + 1) {
        if (__intrinsic.hasProperty(this, i)) {
            result[i] = callback(this[i], i, this);
        }
    }

    return result;
};

// Array.prototype.filter - select elements
Array.prototype.filter = function(callback) {
    var len = this.length;
    var result = __intrinsic.allocArray(0);

    for (var i = 0; i < len; i = i + 1) {
        if (__intrinsic.hasProperty(this, i)) {
            if (callback(this[i], i, this)) {
                __intrinsic.arrayPush(result, this[i]);
            }
        }
    }

    return result;
};
