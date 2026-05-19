/// Opaque QuoteLang API for the current host-to-JIT ring event payload.
///
/// Managed owns the ring buffer and exposes only primitive field reads from the
/// current payload. QuoteLang/JIT owns JS-visible event materialization and
/// callback dispatch.
module Js.QuoteLang.HostEvent

let currentType () : int64 = failwith "QuoteLang marker"
let i32 (_offset: int64) : int64 = failwith "QuoteLang marker"
let u16 (_offset: int64) : int64 = failwith "QuoteLang marker"
let u8 (_offset: int64) : int64 = failwith "QuoteLang marker"
let f32i (_offset: int64) : int64 = failwith "QuoteLang marker"
let defaultPrevented (_value: int64) : int64 = failwith "QuoteLang marker"
