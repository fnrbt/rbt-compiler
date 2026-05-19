/// Opaque QuoteLang API for the current JS-call argument list.
///
/// This exposes the JIT call-frame arguments to runtime code without exposing
/// tagged-value representation or heap layout to managed code. The marker
/// functions are lowered to JIT-side frame reads.
module Js.QuoteLang.JsArgs

module JsHeap = Js.QuoteLang.JsHeap

[<Struct>]
type Args = private Args of int64

let current () : Args = failwith "QuoteLang marker"
let count (_args: Args) : int64 = failwith "QuoteLang marker"
let at (_args: Args) (_index: int64) : JsHeap.Value = failwith "QuoteLang marker"
