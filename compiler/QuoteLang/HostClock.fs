/// Opaque QuoteLang API for primitive host clock reads.
///
/// The host side exposes only a monotonic integer millisecond counter. JS-visible
/// objects and semantics stay in QuoteLang/JIT code.
module Js.QuoteLang.HostClock

let nowMs () : int64 = failwith "QuoteLang marker"
