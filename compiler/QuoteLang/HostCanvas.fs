/// Opaque QuoteLang API for canvas host drawing.
///
/// QuoteLang owns the JS-visible CanvasRenderingContext2D object. Managed code
/// only receives primitive context handles, op/style codes, immutable
/// buffer-chain handles, and explicit IEEE754 float64 bit patterns.
module Js.QuoteLang.HostCanvas

[<Struct>]
type ContextHandle = private ContextHandle of int64

let contextHandle (_id: int64) : ContextHandle = failwith "QuoteLang marker"
let id (_handle: ContextHandle) : int64 = failwith "QuoteLang marker"

let getContext2D (_node: HostDom.NodeHandle) : ContextHandle = failwith "QuoteLang marker"
let setArgF64 (_ctx: ContextHandle) (_index: int64) (_bits: int64) : int64 = failwith "QuoteLang marker"
let command (_ctx: ContextHandle) (_op: int64) : int64 = failwith "QuoteLang marker"
let setStyleText (_ctx: ContextHandle) (_style: int64) (_text: HostBuffer.Chain) : int64 = failwith "QuoteLang marker"
let setStyleF64 (_ctx: ContextHandle) (_style: int64) (_bits: int64) : int64 = failwith "QuoteLang marker"
