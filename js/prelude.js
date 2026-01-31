// JavaScript Prelude
// Loaded at startup with access to __intrinsic.* functions
// User code CANNOT access __intrinsic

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
