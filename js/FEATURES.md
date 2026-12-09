# JavaScript Feature Tracker

508 tests across 30 levels, all passing.

## Page JS tiers

Page scripts start on BaselineV4. An `await` in the source never selects CPS at startup: an async function executes its synchronous prefix on baseline and suspends/resumes on baseline activations. This is independent of hot-code promotion.

Two opt-in controls promote eligible ordinary functions from canonical JsIR through the HL/CPS compiler:

- `JS_HOT_CALL=N`: after `N` prior entries, compile and publish an optimized callable entry. Even `N=1` leaves the first invocation on baseline.
- `JS_HOT_BACKEDGE=N`: after `N` taken backedges at a supported loop site, enter an optimized continuation with the current receiver and locals. It does not restart the function or rerun the loop initializer.

`N` must be a positive integer. Both are disabled by default. `JS_TIER_TRACE=1` distinguishes publication (`[tier-up]`), execution witnessed in optimized code (`[tier-enter]` in the page/CLI test paths), and ineligible sites (`[tier-skip]`). Functions with unsupported bindings or control state remain on baseline. In particular, this does not promote async/generator frames, captured environments, or loops inside active exception handlers.

`scripts/check_b4_tiering.py <Js.dll>` checks each trigger independently, including a single invocation with observable writes across a backedge. `node tools/js-tier-fetch-gate.mjs <App.dll>` checks that real requests start before their async responses settle while a synchronous function in the same page enters CPS. Run both under `tools/heavy.sh`.

## Implemented

### Literals & Types
- [x] Number literals (integer, decimal, negative, NaN, Infinity)
- [x] BigInt primitives (decimal/hex/octal/binary literals and strings). Integer limbs live in untraced heap storage. The Wasm i64 boundary takes `ToBigInt` modulo $2^{64}$ and returns a signed primitive, without a floating-point intermediate.
- [x] String literals (single/double quotes)
- [x] Template literals (`hello ${name}` with toString for all types)
- [x] Boolean literals (true, false)
- [x] null, undefined
- [x] Regex literals (/pattern/flags)

### Variables
- [x] var, let, const
- [x] Multi-variable declarations (var a = 1, b = 2)

### Operators
- [x] Arithmetic (+, -, *, /, %, **)
- [x] Comparison (<, >, <=, >=, ==, !=, ===, !==)
- [x] Logical (&&, ||, !)
- [x] Nullish coalescing (??)
- [x] Bitwise (&, |, ^, ~, <<, >>, >>>)
- [x] Unary (-, !, typeof, void, delete, ++, --)
- [x] Ternary (? :)
- [x] Comma operator
- [x] in operator
- [x] instanceof operator
- [x] Assignment (=)
- [x] Compound assignment (+=, -=, *=, /=, %=, **=, &=, |=, ^=, <<=, >>=, >>>=)
- [x] Logical assignment (&&=, ||=, ??=)
- [x] Optional chaining (?.)

### Control Flow
- [x] if/else
- [x] while, do-while
- [x] for (C-style), for-in, for-of
- [x] switch/case/default
- [x] break, continue (with optional labels)
- [x] Labeled statements

### Functions
- [x] Function declarations and expressions
- [x] Arrow functions
- [x] Default parameters
- [x] Rest parameters (...args)
- [x] Closures (mutable captures use box indirection)
- [x] Recursion
- [x] Higher-order functions
- [x] IIFE
- [x] arguments object

### Async/Await
- [x] async function declarations and expressions
- [x] await expressions

### Generators
- [x] function* declarations and expressions
- [x] yield, yield* (delegation)
- [x] Generator protocol (.next(), .return(), .throw())
- [x] Iterator result objects ({value, done})
- [x] for-of with generators
- [x] next(val) input passing

### Classes
- [x] class declarations (constructor, methods)
- [x] extends / super
- [x] static methods
- [x] Getters and setters (in classes and object literals)

### Objects
- [x] Object literals (property access, assignment, shorthand, method shorthand)
- [x] Computed property names ({ [expr]: val })
- [x] Constructor pattern (new, this)
- [x] delete operator
- [x] Object.keys / Object.values / Object.entries
- [x] Object.assign

### Arrays
- [x] Literals, indexing, .length
- [x] Spread in array literals ([...arr, x])
- [x] Spread in function calls f(...args)
- [x] Mutating: push, pop, shift, unshift, reverse, fill, splice, sort
- [x] Accessing: indexOf, includes, at, slice, join, concat, flat
- [x] Higher-order: forEach, map, filter, reduce, reduceRight, find, findIndex, findLast, findLastIndex, some, every
- [x] Array.isArray(), Array.from()

### Strings
- [x] Concatenation with + (auto-coercion for number, bool, null, undefined)
- [x] .length, equality (===, ==)
- [x] charAt, charCodeAt, substring, substr, slice, indexOf, lastIndexOf
- [x] includes, split, replace, replaceAll, toUpperCase, toLowerCase
- [x] trim, trimStart, trimEnd, startsWith, endsWith, repeat, padStart, padEnd
- [x] at, concat, match (with regex), search (with regex), replace (with regex)
- [x] String.fromCharCode()

### Destructuring
- [x] Array destructuring (with defaults, rest, nesting)
- [x] Object destructuring (with defaults, rename, nesting)
- [x] Destructuring assignment ([a, b] = [b, a])
- [x] Parameter destructuring

### Regular Expressions
- [x] Regex literals and RegExp constructor
- [x] .test(), .exec() with capture groups
- [x] String.match (non-global and /g), String.replace (with regex), String.search
- [x] Character classes, quantifiers, alternation, anchors, flags (i, g)
- [x] Non-capturing groups, word boundaries

### Collections
- [x] Map (new, set, get, has, size)
- [x] Set (new, add, has, size)

### Error Handling
- [x] try/catch/finally, throw
- [x] Error types (Error, TypeError, RangeError, SyntaxError, ReferenceError, URIError, EvalError)
- [x] .message and .name properties

### Modules
- [x] import (named, default, namespace, side-effect)
- [x] export (declaration, named, default, re-export, export *)
- [x] Module graph compilation (topological sort)
- [x] Browser `import()` with module namespaces and per-document evaluation

### Built-in Objects
- [x] Math: abs, max, min, floor, ceil, round, trunc, sign, pow, sqrt, cbrt, log, log2, log10, exp, sin, cos, tan, atan2, hypot, random, PI, E, LN2, LN10, LOG2E, LOG10E, SQRT2, SQRT1_2
- [x] Number: isNaN, isFinite, isInteger, parseInt, parseFloat, MAX_SAFE_INTEGER, MIN_SAFE_INTEGER, EPSILON, NaN, POSITIVE_INFINITY, NEGATIVE_INFINITY
- [x] JSON.stringify, JSON.parse (simplified)
- [x] Date: Full constructor (0-arg/string/ms/parts), prototype methods, Date.now/parse/UTC
- [x] console.log, console.warn, console.error
- [x] parseInt(), isNaN(), isFinite()
- [x] Symbol: Symbol(), Symbol.for/keyFor, well-known symbols (iterator, toPrimitive, etc.)
- [x] Proxy: new Proxy(target, handler) with get/set/has traps
- [x] Reflect: get, set, has, deleteProperty, ownKeys, apply, construct, defineProperty
- [x] encodeURIComponent, decodeURIComponent, encodeURI, decodeURI
- [x] TextEncoder, TextDecoder (UTF-8)
- [x] URLSearchParams (parsing, get/set/append/delete/forEach/toString)
- [x] fetch() with POST/PUT/headers support
- [x] WebSocket (open, send, close, events)
- [x] FormData, Blob, File
- [x] WebAssembly.instantiate, Module, Instance, validate

### Async & Timers
- [x] Promise: constructor, resolve/reject, all/race/allSettled/any, then/catch/finally
- [x] Microtask queue with automatic drain
- [x] async/await (compiler support)
- [x] setTimeout, setInterval, clearTimeout, clearInterval
- [x] requestAnimationFrame, cancelAnimationFrame

### Collections (Extended)
- [x] WeakMap (set, get, has, delete — array-backed, non-weak)
- [x] WeakSet (add, has, delete — array-backed, non-weak)

## Future
- [ ] True weak reference semantics for WeakMap/WeakSet (GC integration)
- [ ] WeakRef / FinalizationRegistry
- [ ] SharedArrayBuffer / Atomics
