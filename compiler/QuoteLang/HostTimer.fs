/// Opaque QuoteLang API for host timer/event-loop primitives.
///
/// The host side only exposes primitive time and wait operations. Timer state,
/// callbacks, arguments, and JS-visible objects stay in the JIT heap.
module Js.QuoteLang.HostTimer

module HostBuffer = Js.QuoteLang.HostBuffer

let nowMs () : int64 = failwith "QuoteLang marker"
let eventLoopBudgetMs () : int64 = failwith "QuoteLang marker"
let waitMs (_milliseconds: int64) : int64 = failwith "QuoteLang marker"
let armTimer (_timerId: int64) (_deadlineMs: int64) (_kind: int64) : int64 = failwith "QuoteLang marker"
let clearTimer (_timerId: int64) : int64 = failwith "QuoteLang marker"
let takeDueTimer (_preferredKind: int64) : int64 = failwith "QuoteLang marker"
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
