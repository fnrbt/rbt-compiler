/// Number -> String, the one formatting core of the engine.
///
/// `format` is a managed helper reached from JIT code through a fixed native cell
/// (Js.QuoteLang.JsHeap.numFormatCellAddress). It takes the IEEE754 bits of a number,
/// a mode (JsHeap.NumFormatMode) and the mode's integer argument, writes the UTF-16
/// text into a fixed native buffer (JsHeap.numFormatTextAddress) and returns its
/// length. It never touches the JS heap: the caller allocates the string after the
/// helper returned and copies the text out of the buffer.
///
/// Digits: .NET's shortest round-trip formatting supplies only the decimal digits and
/// the exponent; the layout follows ECMAScript Number::toString. toFixed, toPrecision
/// and toExponential round the exact binary value (BigInteger). toString(radix) follows
/// V8's algorithm (the specification leaves the digits implementation-defined).
module Js.Runtime.NumberFormat

#nowarn "9"

open System
open System.Globalization
open System.Numerics
open Microsoft.FSharp.NativeInterop

let private blockBytes = 131072
let private block =
    Js.Asm.Memory.StableAlloc.allocFixed Js.QuoteLang.JsHeap.numFormatCellAddress blockBytes
let private text : nativeptr<uint16> =
    NativePtr.ofNativeInt (nativeint Js.QuoteLang.JsHeap.numFormatTextAddress)

/// Address of the block: cell 0 = the helper's JIT entry, cell 1 = `num_format`.
let cellAddress : nativeint = block

let inline private put (pos: int) (c: char) = NativePtr.set text pos (uint16 c)

let private putString (pos: int) (s: string) =
    for i in 0 .. s.Length - 1 do
        put (pos + i) s.[i]
    pos + s.Length

let private putRepeat (pos: int) (c: char) (count: int) =
    for i in 0 .. count - 1 do
        put (pos + i) c
    pos + (max count 0)

let private scratch : char[] = Array.zeroCreate 48
let private digits : char[] = Array.zeroCreate 32

/// Shortest round-trip decimal digits of a positive finite double. Fills `digits`
/// with k digits (no leading or trailing zero) and returns struct (k, n) where the
/// value is 0.d1..dk x 10^n.
let private shortestDigits (value: float) : struct (int * int) =
    let mutable written = 0
    if not (value.TryFormat(Span<char>(scratch), &written, "R".AsSpan(), CultureInfo.InvariantCulture)) then
        failwith "NumberFormat: round-trip formatting did not fit"
    let mutable k = 0
    let mutable seen = 0
    let mutable leadingZeros = 0
    let mutable intDigits = -1
    let mutable exp10 = 0
    let mutable i = 0
    while i < written do
        let c = scratch.[i]
        if c = 'E' || c = 'e' then
            let mutable j = i + 1
            let mutable negative = false
            if j < written && (scratch.[j] = '-' || scratch.[j] = '+') then
                negative <- scratch.[j] = '-'
                j <- j + 1
            let mutable e = 0
            while j < written do
                e <- e * 10 + int scratch.[j] - int '0'
                j <- j + 1
            exp10 <- if negative then -e else e
            i <- written
        else
            if c = '.' then
                intDigits <- seen
            else
                seen <- seen + 1
                if k = 0 && c = '0' then
                    leadingZeros <- leadingZeros + 1
                else
                    digits.[k] <- c
                    k <- k + 1
            i <- i + 1
    if intDigits < 0 then intDigits <- seen
    while k > 1 && digits.[k - 1] = '0' do
        k <- k - 1
    struct (k, intDigits + exp10 - leadingZeros)

let private putExponent (pos: int) (e: int) =
    let mutable p = pos
    put p 'e'
    put (p + 1) (if e < 0 then '-' else '+')
    p <- p + 2
    putString p ((abs e).ToString(CultureInfo.InvariantCulture))

/// Number::toString of a positive finite value, written at `pos`.
let private putShortest (pos: int) (value: float) =
    let struct (k, n) = shortestDigits value
    let mutable p = pos
    if k <= n && n <= 21 then
        for i in 0 .. k - 1 do put (p + i) digits.[i]
        putRepeat (p + k) '0' (n - k)
    elif 0 < n && n <= 21 then
        for i in 0 .. n - 1 do put (p + i) digits.[i]
        put (p + n) '.'
        for i in n .. k - 1 do put (p + 1 + i) digits.[i]
        p + k + 1
    elif -6 < n && n <= 0 then
        put p '0'
        put (p + 1) '.'
        p <- putRepeat (p + 2) '0' (-n)
        for i in 0 .. k - 1 do put (p + i) digits.[i]
        p + k
    else
        put p digits.[0]
        p <- p + 1
        if k > 1 then
            put p '.'
            for i in 1 .. k - 1 do put (p + i) digits.[i]
            p <- p + k
        putExponent p (n - 1)

/// The exact value of a non-negative finite double as numerator / denominator.
let private exactFraction (value: float) : struct (BigInteger * BigInteger) =
    let bits = BitConverter.DoubleToInt64Bits value
    let biased = int ((bits >>> 52) &&& 0x7FFL)
    let fraction = bits &&& 0xFFFFFFFFFFFFFL
    let mantissa, exponent =
        if biased = 0 then fraction, -1074 else (fraction ||| (1L <<< 52)), biased - 1075
    if exponent >= 0 then struct (BigInteger mantissa <<< exponent, BigInteger.One)
    else struct (BigInteger mantissa, BigInteger.One <<< (-exponent))

/// numerator / denominator rounded to the nearest integer, a tie towards the larger.
let private roundHalfUp (numerator: BigInteger) (denominator: BigInteger) =
    BigInteger.Divide(numerator * BigInteger(2) + denominator, denominator * BigInteger(2))

let private pow10 (n: int) = BigInteger.Pow(BigInteger(10), n)

/// toFixed digits of a non-negative value below 1e21.
let private putFixed (pos: int) (value: float) (fractionDigits: int) =
    let struct (numerator, denominator) = exactFraction value
    let n = roundHalfUp (numerator * pow10 fractionDigits) denominator
    let s = n.ToString(CultureInfo.InvariantCulture)
    if fractionDigits = 0 then
        putString pos s
    else
        let s = if s.Length <= fractionDigits then String('0', fractionDigits + 1 - s.Length) + s else s
        let intLength = s.Length - fractionDigits
        let mutable p = pos
        for i in 0 .. intLength - 1 do put (p + i) s.[i]
        put (p + intLength) '.'
        for i in intLength .. s.Length - 1 do put (p + 1 + i) s.[i]
        p + s.Length + 1

/// The `precision` significant digits of a positive value, correctly rounded from its
/// exact value (a tie towards the larger), and the decimal exponent e of the first.
let private exactDigits (value: float) (precision: int) : struct (string * int) =
    let struct (numerator, denominator) = exactFraction value
    let compute (e: int) =
        let shift = e - precision + 1
        if shift >= 0 then roundHalfUp numerator (denominator * pow10 shift)
        else roundHalfUp (numerator * pow10 (-shift)) denominator
    let low = pow10 (precision - 1)
    let high = pow10 precision
    // Start one below the estimate and move up: an exponent that is too high can round
    // a value just under a power of ten up to it and lose a digit of precision.
    let mutable e = int (Math.Floor(Math.Log10 value)) - 1
    let mutable n = compute e
    while n < low do
        e <- e - 1
        n <- compute e
    while n >= high do
        e <- e + 1
        n <- compute e
    struct (n.ToString(CultureInfo.InvariantCulture), e)

let private putExponential (pos: int) (digitText: string) (e: int) =
    let mutable p = pos
    put p digitText.[0]
    p <- p + 1
    if digitText.Length > 1 then
        put p '.'
        for i in 1 .. digitText.Length - 1 do put (p + i) digitText.[i]
        p <- p + digitText.Length
    putExponent p e

let private putPrecision (pos: int) (value: float) (precision: int) =
    let struct (digitText, e) =
        if value = 0.0 then struct (String('0', precision), 0) else exactDigits value precision
    if e < -6 || e >= precision then
        putExponential pos digitText e
    elif e = precision - 1 then
        putString pos digitText
    elif e >= 0 then
        let mutable p = pos
        for i in 0 .. e do put (p + i) digitText.[i]
        put (p + e + 1) '.'
        for i in e + 1 .. precision - 1 do put (p + 1 + i) digitText.[i]
        p + precision + 1
    else
        put pos '0'
        put (pos + 1) '.'
        let p = putRepeat (pos + 2) '0' (-(e + 1))
        putString p digitText

let private radixChars = "0123456789abcdefghijklmnopqrstuvwxyz"
let private radixBuffer : char[] = Array.zeroCreate 2200

let private nextDouble (value: float) =
    if Double.IsPositiveInfinity value then value
    else BitConverter.Int64BitsToDouble(BitConverter.DoubleToInt64Bits value + 1L)

/// toString(radix) of a positive finite value: V8's DoubleToRadixCString.
let private putRadix (pos: int) (value: float) (radix: int) =
    let buffer = radixBuffer
    let middle = buffer.Length / 2
    let mutable integerCursor = middle
    let mutable fractionCursor = middle
    let mutable integer = Math.Floor value
    let mutable fraction = value - integer
    // Fraction digits are produced only up to the precision of the input.
    let mutable delta = 0.5 * (nextDouble value - value)
    delta <- Math.Max(Double.Epsilon, delta)
    let radixF = float radix
    if fraction >= delta then
        buffer.[fractionCursor] <- '.'
        fractionCursor <- fractionCursor + 1
        let mutable go = true
        while go do
            fraction <- fraction * radixF
            delta <- delta * radixF
            let digit = int fraction
            buffer.[fractionCursor] <- radixChars.[digit]
            fractionCursor <- fractionCursor + 1
            fraction <- fraction - float digit
            // Round to even.
            if (fraction > 0.5 || (fraction = 0.5 && (digit &&& 1) <> 0)) && fraction + delta > 1.0 then
                // Propagate the carry through the digits already written.
                let mutable carrying = true
                while carrying do
                    fractionCursor <- fractionCursor - 1
                    if fractionCursor = middle then
                        integer <- integer + 1.0
                        carrying <- false
                    else
                        let c = buffer.[fractionCursor]
                        let d = if c > '9' then int c - int 'a' + 10 else int c - int '0'
                        if d + 1 < radix then
                            buffer.[fractionCursor] <- radixChars.[d + 1]
                            fractionCursor <- fractionCursor + 1
                            carrying <- false
                go <- false
            else
                go <- fraction >= delta
    // Integer digits. While the quotient still has more than 53 bits the digit is
    // beyond the precision of the value and is written as zero (as V8 does: checked
    // against Node over random values of every magnitude and radix).
    while integer / radixF >= 9007199254740992.0 do
        integer <- integer / radixF
        integerCursor <- integerCursor - 1
        buffer.[integerCursor] <- '0'
    let mutable more = true
    while more do
        let remainder = integer % radixF
        integerCursor <- integerCursor - 1
        buffer.[integerCursor] <- radixChars.[int remainder]
        integer <- (integer - remainder) / radixF
        more <- integer > 0.0
    let mutable p = pos
    for i in integerCursor .. fractionCursor - 1 do
        put p buffer.[i]
        p <- p + 1
    p

/// Format the number with these IEEE754 bits into the text buffer; returns the length
/// in UTF-16 code units. `mode` is a JsHeap.NumFormatMode, `argument` its argument
/// (already validated by the caller: radix 2..36, digits 0..100, precision 1..100).
let format (bits: int64) (mode: int64) (argument: int64) : int64 =
    let value = BitConverter.Int64BitsToDouble bits
    if Double.IsNaN value then
        int64 (putString 0 "NaN")
    elif Double.IsInfinity value then
        int64 (putString 0 (if value < 0.0 then "-Infinity" else "Infinity"))
    else
        let negative = value < 0.0
        let magnitude = Math.Abs value
        let mutable p = 0
        if negative then
            put 0 '-'
            p <- 1
        let arg = int argument
        let length =
            match mode with
            | Js.QuoteLang.JsHeap.NumFormatMode.radix ->
                if magnitude = 0.0 then putString p "0" else putRadix p magnitude arg
            | Js.QuoteLang.JsHeap.NumFormatMode.fixed_ when magnitude < 1e21 ->
                putFixed p magnitude arg
            | Js.QuoteLang.JsHeap.NumFormatMode.precision ->
                putPrecision p magnitude arg
            | Js.QuoteLang.JsHeap.NumFormatMode.exponential ->
                if magnitude = 0.0 then putExponential p (String('0', arg + 1)) 0
                else
                    let struct (digitText, e) = exactDigits magnitude (arg + 1)
                    putExponential p digitText e
            | Js.QuoteLang.JsHeap.NumFormatMode.exponentialShortest ->
                if magnitude = 0.0 then putExponential p "0" 0
                else
                    let struct (k, n) = shortestDigits magnitude
                    putExponential p (String(digits, 0, k)) (n - 1)
            | _ ->
                if magnitude = 0.0 then putString 0 "0" else putShortest p magnitude
        int64 length

/// Number::toString as a managed string (for managed callers such as the parser, which
/// need the canonical property key of a numeric literal).
let toJsString (value: float) : string =
    let length = int (format (BitConverter.DoubleToInt64Bits value) Js.QuoteLang.JsHeap.NumFormatMode.shortest 0L)
    String.init length (fun i -> string (char (NativePtr.get text i)))
