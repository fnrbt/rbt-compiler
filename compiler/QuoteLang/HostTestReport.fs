/// Opaque QuoteLang API for browser test-report callbacks.
///
/// The host receives only primitive ids, pass/fail bits, and optional text as
/// code units. JS strings and heap values stay inside compiled QuoteLang.
module Js.QuoteLang.HostTestReport

let beginReport (_id: int64) : int64 = failwith "QuoteLang marker"
let writeCodeUnit (_id: int64) (_codeUnit: int64) : int64 = failwith "QuoteLang marker"
let commitReport (_id: int64) (_passed: int64) : int64 = failwith "QuoteLang marker"

/// Core runtime result-string channel. The host receives only primitive ids and
/// UTF-16 code units; JS value inspection and string coercion stay in QuoteLang.
let beginProgramResult (_id: int64) : int64 = failwith "QuoteLang marker"
let writeProgramResultCodeUnit (_id: int64) (_codeUnit: int64) : int64 = failwith "QuoteLang marker"
let commitProgramResult (_id: int64) (_passed: int64) : int64 = failwith "QuoteLang marker"
