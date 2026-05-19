/// Opaque QuoteLang API for WebSocket host IPC.
///
/// QuoteLang owns the JS-visible WebSocket object graph. Managed code only sees
/// primitive connection ids, opcodes, code units/bytes, and immutable buffer
/// chain handles returned through the ring event path.
module Js.QuoteLang.HostWebSocket

[<Struct>]
type SocketId = private SocketId of int64

let socketId (_id: int64) : SocketId = failwith "QuoteLang marker"
let id (_socket: SocketId) : int64 = failwith "QuoteLang marker"

let beginConnect (_socket: SocketId) : int64 = failwith "QuoteLang marker"
let writeUrlCodeUnit (_socket: SocketId) (_codeUnit: int64) : int64 = failwith "QuoteLang marker"
let writeProtocolCodeUnit (_socket: SocketId) (_codeUnit: int64) : int64 = failwith "QuoteLang marker"
let connect (_socket: SocketId) : int64 = failwith "QuoteLang marker"

let beginSend (_socket: SocketId) (_opcode: int64) : int64 = failwith "QuoteLang marker"
let writeSendCodeUnit (_socket: SocketId) (_codeUnit: int64) : int64 = failwith "QuoteLang marker"
let writeSendByte (_socket: SocketId) (_value: int64) : int64 = failwith "QuoteLang marker"
let commitSend (_socket: SocketId) : int64 = failwith "QuoteLang marker"
let close (_socket: SocketId) (_code: int64) : int64 = failwith "QuoteLang marker"

let dispatchHandler () : Js.QuoteLang.JsHeap.Value = failwith "QuoteLang marker"
let setDispatchHandler (_handler: Js.QuoteLang.JsHeap.Value) : Js.QuoteLang.JsHeap.Value = failwith "QuoteLang marker"
