/// Opaque QuoteLang API for host wall-clock time.
///
/// The host returns only a primitive Unix millisecond counter. Date objects,
/// storage, parsing, and JS-visible methods stay in QuoteLang/JIT code.
module Js.QuoteLang.HostDate

let nowUnixMs () : int64 = failwith "QuoteLang marker"
