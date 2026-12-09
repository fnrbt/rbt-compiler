/// Layout of the activation object of a suspended function (docs/SUSPENSION-DESIGN.md).
///
/// One module shared by the two sides that touch an activation: BaselineV4, which
/// reads and writes slots from emitted code, and the runtime driver
/// (CoroutineRuntime, BuiltinRegistry `coro_save_frame`). An activation is a
/// fixed-length JS array that is never reachable from page code: it lives in a
/// hidden slot of the generator object and in the frame it saves.
module Js.QuoteLang.CoroutineLayout

/// Function object over the resume FuncTable index of the suspended function.
let resumeFn = 0L
/// `this` of the activation; passed as `this` of every resume call.
let thisVal = 1L
/// Smi: `k >= 0` suspended at site k (0 = suspendedStart), `stateExecuting`, `stateCompleted`.
let state = 2L
/// Smi: why the activation is suspended (`kindStart`, `kindYield`).
let suspendKind = 3L
/// Saved frame, a fresh array per suspend: `[evalCount, eval..., env, localRoot...]`.
let frame = 4L
/// Smi: how the next resume is delivered (`modeNext`, `modeThrow`, `modeReturn`).
let resumeMode = 5L
/// Payload of the next resume: the sent value, the exception, or the return value.
let resumeValue = 6L
/// Driver slot. Generators keep the callee here between creation and start (the
/// generator object's prototype comes from it); later stages use it for the promise
/// and the delegate iterator.
let driver = 7L
let slotCount = 8L

let stateExecuting = -1L
let stateCompleted = -2L

let kindStart = 0L
let kindYield = 1L
/// Suspended inside a `yield*`: the value the activation suspended with is the inner
/// iterator's result object and is handed to the caller as it is (not re-wrapped).
let kindYieldDelegate = 2L
/// Suspended at an `await` of an async function (stage S4): the value the activation
/// suspended with is the awaited operand; the driver subscribes the activation to it.
let kindAwait = 3L

let modeNext = 0L
let modeThrow = 1L
let modeReturn = 2L

/// Runtime-context heap slots (JsHeap.RuntimeContextSlot numbering) holding the
/// intrinsics. They are roots of the collector and are not reachable from page code.
module ContextSlot =
    let generatorPrototype = 19L
    let generatorFunctionPrototype = 20L
    /// coroCreate(thisVal, callee, resumeFn) -> activation
    let coroCreate = 21L
    /// coroStart(activation) -> generator object
    let coroStart = 22L
    /// coroInitFunction(fn) -> fn, called once on every generator function object
    let coroInitFunction = 23L
    let typeErrorPrototype = 24L
    /// Transient roots of the builtins that forward to the iteration protocol
    /// (`array_spread_append`, `iter_take`, `js_array_from`): their heap arguments,
    /// across the one allocation that builds the argument array. Never occupied
    /// while page code runs.
    let protocolArg0 = 25L
    let protocolArg1 = 26L
    let protocolArg2 = 38L
    /// Lazy iteration protocol (ForOfRuntime), stage S3. All are functions taking
    /// `this` = undefined; emitted code calls them by slot.
    /// forofOpen(iterable) -> the array itself (indexed fast path) or an iterator record
    let forofOpen = 29L
    /// forofNext(record, index) -> the next value, or the `forofDone` sentinel
    let forofNext = 30L
    /// forofClose(record, isThrowCompletion) -> undefined; calls the iterator's `return`
    let forofClose = 31L
    /// The sentinel `forofNext` returns when the iterator is exhausted. An object that
    /// is never handed to page code, so no iterator can produce it.
    let forofDone = 32L
    /// delegateBegin(iterable) -> delegate record of a `yield*`
    let delegateBegin = 33L
    /// delegateStep(record, activation) -> inner result (status in the record)
    let delegateStep = 34L
    /// spreadAppend(target, source) -> target; the body of `array_spread_append`
    let spreadAppend = 35L
    /// iterTake(source, count) -> array-like to index; the body of `iter_take`
    let iterTake = 36L
    /// arrayFrom(source, mapper, thisArg) -> array; `Array.from` for everything that
    /// is not a plain array copy
    let arrayFrom = 37L
    /// Async functions on activations (stage S4). %PromisePrototype% and %Promise%:
    /// the intrinsics, whatever the page has done to the global `Promise` binding.
    let promisePrototype = 39L
    let promiseConstructor = 40L
    /// asyncStart(activation) -> result promise; runs the body to its first await
    let asyncStart = 41L
    /// asyncStep(activation, mode, value) -> undefined; called by a promise reaction job
    let asyncStep = 42L
    /// promiseNew() -> pending promise with the intrinsic prototype
    let promiseNew = 43L
    /// promiseSettle(promise, isReject, value) -> undefined; the spec's resolve
    /// function (thenables adopted through a job) or reject
    let promiseSettle = 44L
    /// promiseAwait(value, activation) -> undefined; PromiseResolve(%Promise%, value)
    /// then a reaction that calls asyncStep(activation, Next | Throw, settled value)
    let promiseAwait = 45L

/// Hidden slot of a generator object holding its activation.
let hiddenActivation = 136L
let hiddenAsyncActivation = 173L

/// The queue (in the activation's driver slot) and its linked requests.
module AsyncGenerator =
    let head = 0L
    let tail = 1L
    let processing = 2L
    let queueSlots = 3L
    let mode = 0L
    let value = 1L
    let promise = 2L
    let next = 3L
    let requestSlots = 4L

/// Iterator record of the lazy iteration protocol: an ordinary object (so emitted
/// code can tell it from an array by its heap tag) with three hidden slots.
let hiddenIterIterator = 137L
let hiddenIterNext = 138L
/// `true` while there is nothing to close: while `next()` runs, after exhaustion,
/// after `next()` threw, after a close.
let hiddenIterDone = 139L

/// Delegate record of a `yield*`: a fixed-length JS array in a rooted frame temp.
module Delegate =
    let iterator = 0L
    let nextMethod = 1L
    // The async driver keeps its request mode across Await(innerResult).
    let asyncMode = 1L
    let asyncCloseForMissingThrow = 3L
    /// Smi written by `delegateStep`, read by emitted code.
    let status = 2L
    /// false until the first step, which always delivers `next(undefined)`.
    let started = 3L
    let slotCount = 4L
    /// The inner iterator produced a result that is not done: suspend with it.
    let statusYield = 0L
    /// The inner iterator finished: the returned value is the value of `yield*`.
    let statusDone = 1L
    /// A `return` request finished the inner iterator: return the value from here.
    let statusReturn = 2L
