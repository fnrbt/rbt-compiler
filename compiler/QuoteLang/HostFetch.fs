/// Opaque QuoteLang API for emitting host fetch requests.
///
/// QuoteLang sends a versioned abstract HTTP message as primitive code units.
/// Managed code parses that message in the network layer and never receives or
/// returns JIT heap values.
module Js.QuoteLang.HostFetch

[<Struct>]
type RequestId = private RequestId of int64

let requestId (_id: int64) : RequestId = failwith "QuoteLang marker"
let id (_request: RequestId) : int64 = failwith "QuoteLang marker"

let beginMessage (_request: RequestId) : int64 = failwith "QuoteLang marker"
let writeMessageCodeUnit (_request: RequestId) (_codeUnit: int64) : int64 = failwith "QuoteLang marker"
let commitMessage (_request: RequestId) : int64 = failwith "QuoteLang marker"

let beginBody (_request: RequestId) : int64 = failwith "QuoteLang marker"
let writeBodyCodeUnit (_request: RequestId) (_codeUnit: int64) : int64 = failwith "QuoteLang marker"
let commitBody (_request: RequestId) : int64 = failwith "QuoteLang marker"

let responseFactory () : Js.QuoteLang.JsHeap.Value = failwith "QuoteLang marker"
let setResponseFactory (_factory: Js.QuoteLang.JsHeap.Value) : Js.QuoteLang.JsHeap.Value = failwith "QuoteLang marker"

let completeHandler () : Js.QuoteLang.JsHeap.Value = failwith "QuoteLang marker"
let setCompleteHandler (_handler: Js.QuoteLang.JsHeap.Value) : Js.QuoteLang.JsHeap.Value = failwith "QuoteLang marker"
