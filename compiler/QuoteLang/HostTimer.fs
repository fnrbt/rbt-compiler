/// Opaque QuoteLang API for host timer/event-loop primitives.
///
/// The host retains only scalar wakeup hints; IDs, deadlines, kinds and
/// selection stay in the traced per-world browser timer state.
/// Callbacks, arguments and JS-visible objects stay in the JIT heap.
module Js.QuoteLang.HostTimer

module HostBuffer = Js.QuoteLang.HostBuffer

let nowMs () : int64 = failwith "QuoteLang marker"
let eventLoopBudgetMs () : int64 = failwith "QuoteLang marker"
let waitMs (_milliseconds: int64) : int64 = failwith "QuoteLang marker"
let publishTimerHints (_count: int64) (_minAnyDeadlineMs: int64) (_minBrowserTaskDeadlineMs: int64) : int64 = failwith "QuoteLang marker"
let asyncReady () : int64 = failwith "QuoteLang marker"
let callbackDebugEnabled () : int64 = failwith "QuoteLang marker"
let callbackRegisterName (_timerId: int64) (_name: HostBuffer.Chain) : int64 = failwith "QuoteLang marker"
let callbackRegisterValue (_timerId: int64) (_callback: Js.QuoteLang.JsHeap.Value) : int64 = failwith "QuoteLang marker"
let callbackEnter (_timerId: int64) (_kind: int64) : int64 = failwith "QuoteLang marker"
let callbackLeave (_timerId: int64) : int64 = failwith "QuoteLang marker"
let microtaskCheckpoint () : int64 = failwith "QuoteLang marker"
let enqueueMicrotask (_callback: Js.QuoteLang.JsHeap.Value) : Js.QuoteLang.JsHeap.Value = failwith "QuoteLang marker"
let runForCallback () : Js.QuoteLang.JsHeap.Value = failwith "QuoteLang marker"
let setRunForCallback (_callback: Js.QuoteLang.JsHeap.Value) : Js.QuoteLang.JsHeap.Value = failwith "QuoteLang marker"

// VM turn primitives transport scalar event state only; dispatch stays in JIT code.
let vmSweepAsync () : int64 = failwith "QuoteLang marker"
let vmNextEvent () : int64 = failwith "QuoteLang marker"
let vmFinishEvent () : int64 = failwith "QuoteLang marker"
let vmYieldActive () : int64 = failwith "QuoteLang marker"
let vmHasNavigation () : int64 = failwith "QuoteLang marker"
let microtaskHead () : Js.QuoteLang.JsHeap.Value = failwith "QuoteLang marker"
let microtaskTail () : Js.QuoteLang.JsHeap.Value = failwith "QuoteLang marker"
let setMicrotaskHead (_value: Js.QuoteLang.JsHeap.Value) : unit = failwith "QuoteLang marker"
let setMicrotaskTail (_value: Js.QuoteLang.JsHeap.Value) : unit = failwith "QuoteLang marker"
let microtaskEmpty () : Js.QuoteLang.JsHeap.Value = failwith "QuoteLang marker"
