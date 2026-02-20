/// Marker methods for float intrinsics.
/// These are compiled away by QuoteLang — the bodies are never called.
module Js.QuoteLang.Float

/// sqrt(bits) → bits (IEEE 754 double)
let sqrt (bits: int64) : int64 = 0L
/// sin(bits) → bits
let sin (bits: int64) : int64 = 0L
/// cos(bits) → bits
let cos (bits: int64) : int64 = 0L
/// tan(bits) → bits
let tan (bits: int64) : int64 = 0L
/// log(bits) → bits
let log (bits: int64) : int64 = 0L
/// log2(bits) → bits
let log2 (bits: int64) : int64 = 0L
/// log10(bits) → bits
let log10 (bits: int64) : int64 = 0L
/// exp(bits) → bits
let exp (bits: int64) : int64 = 0L
/// cbrt(bits) → bits
let cbrt (bits: int64) : int64 = 0L
/// pow(bits1, bits2) → bits
let pow (bits1: int64) (bits2: int64) : int64 = 0L
/// atan2(bits1, bits2) → bits
let atan2 (bits1: int64) (bits2: int64) : int64 = 0L
/// hypot(bits1, bits2) → bits
let hypot (bits1: int64) (bits2: int64) : int64 = 0L
/// int → double bits
let fromInt (n: int64) : int64 = 0L
/// double + double → double (bits)
let add (a: int64) (b: int64) : int64 = 0L
/// double - double → double (bits)
let sub (a: int64) (b: int64) : int64 = 0L
/// double * double → double (bits)
let mul (a: int64) (b: int64) : int64 = 0L
/// double / double → double (bits)
let div (a: int64) (b: int64) : int64 = 0L
/// truncate double to int64
let toInt (bits: int64) : int64 = 0L
/// compare: -1 if a < b, 0 if equal, 1 if a > b
let cmp (a: int64) (b: int64) : int64 = 0L
