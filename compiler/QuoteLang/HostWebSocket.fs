/// Opaque QuoteLang API for WebSocket host IPC.
///
/// QuoteLang owns the JS-visible WebSocket object graph. Managed code only sees
/// primitive connection ids, opcodes, and immutable buffer-chain handles.
module Js.QuoteLang.HostWebSocket

[<Struct>]
type SocketId = private SocketId of int64

let socketId (_id: int64) : SocketId = failwith "QuoteLang marker"
let id (_socket: SocketId) : int64 = failwith "QuoteLang marker"

let connectChains (_socket: SocketId) (_url: Js.QuoteLang.HostBuffer.Chain) (_protocols: Js.QuoteLang.HostBuffer.Chain) : int64 = failwith "QuoteLang marker"

let sendChain (_socket: SocketId) (_opcode: int64) (_chain: Js.QuoteLang.HostBuffer.Chain) : int64 = failwith "QuoteLang marker"
let close (_socket: SocketId) (_code: int64) : int64 = failwith "QuoteLang marker"

let dispatchHandler () : Js.QuoteLang.JsHeap.Value = failwith "QuoteLang marker"
let setDispatchHandler (_handler: Js.QuoteLang.JsHeap.Value) : Js.QuoteLang.JsHeap.Value = failwith "QuoteLang marker"
