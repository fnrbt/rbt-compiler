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
    /// Roots of the eager spread consumer (`array_spread_append`) across the iterator's
    /// `next()` calls: the array being built, and the source / its iterator.
    let spreadTarget = 25L
    let spreadSource = 26L

/// Hidden slot of a generator object holding its activation.
let hiddenActivation = 136L
