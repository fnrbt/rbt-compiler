/// Strict RFC 8259 JSON parser, serializer, UTF-8 codec, and value accessors.
module Rbt.Stdlib.Json

open System
open System.Text

type JsonValue =
    | Null
    | Bool of bool
    | Number of float
    | String of string
    | Array of JsonValue list
    | Object of (string * JsonValue) list

let private maxNestingDepth = 128

// ---------------------------------------------------------------------------
// Minimal unsigned arbitrary-precision integer (little-endian base 2^32)
// used for exact IEEE-754 double parsing and shortest round-trip formatting.
// ---------------------------------------------------------------------------

let private buZero : uint32[] = [||]

let private buTrim (a: uint32[]) (len: int) : uint32[] =
    let mutable n = len
    while n > 0 && a.[n - 1] = 0u do
        n <- n - 1
    if n = 0 then buZero
    elif n = a.Length then a
    else
        let r = Array.zeroCreate<uint32> n
        for i = 0 to n - 1 do
            r.[i] <- a.[i]
        r

let private buOfUInt64 (v: uint64) : uint32[] =
    if v = 0UL then buZero
    elif v <= 0xFFFFFFFFUL then [| uint32 v |]
    else [| uint32 v; uint32 (v >>> 32) |]

let private buBitLength (a: uint32[]) : int =
    if a.Length = 0 then 0
    else
        let top = a.[a.Length - 1]
        let mutable bits = 0
        let mutable t = top
        while t <> 0u do
            bits <- bits + 1
            t <- t >>> 1
        (a.Length - 1) * 32 + bits

let private buCmp (a: uint32[]) (b: uint32[]) : int =
    if a.Length < b.Length then -1
    elif a.Length > b.Length then 1
    else
        let mutable i = a.Length - 1
        let mutable res = 0
        while i >= 0 && res = 0 do
            if a.[i] < b.[i] then res <- -1
            elif a.[i] > b.[i] then res <- 1
            i <- i - 1
        res

let private buAdd (a: uint32[]) (b: uint32[]) : uint32[] =
    let maxLen = if a.Length > b.Length then a.Length else b.Length
    if maxLen = 0 then buZero
    else
        let r = Array.zeroCreate<uint32> (maxLen + 1)
        let mutable carry = 0UL
        for i = 0 to maxLen - 1 do
            let av = if i < a.Length then uint64 a.[i] else 0UL
            let bv = if i < b.Length then uint64 b.[i] else 0UL
            let sum = av + bv + carry
            r.[i] <- uint32 sum
            carry <- sum >>> 32
        r.[maxLen] <- uint32 carry
        buTrim r (maxLen + 1)

let private buSub (a: uint32[]) (b: uint32[]) : uint32[] =
    let r = Array.zeroCreate<uint32> a.Length
    let mutable borrow = 0L
    for i = 0 to a.Length - 1 do
        let av = int64 (uint64 a.[i])
        let bv = if i < b.Length then int64 (uint64 b.[i]) else 0L
        let diff = av - bv - borrow
        if diff < 0L then
            r.[i] <- uint32 (diff + 0x100000000L)
            borrow <- 1L
        else
            r.[i] <- uint32 diff
            borrow <- 0L
    buTrim r a.Length

let private buMulAddSmall (a: uint32[]) (m: uint32) (add: uint32) : uint32[] =
    if a.Length = 0 || m = 0u then
        if add = 0u then buZero else [| add |]
    else
        let r = Array.zeroCreate<uint32> (a.Length + 1)
        let mu = uint64 m
        let mutable carry = uint64 add
        for i = 0 to a.Length - 1 do
            let p = uint64 a.[i] * mu + carry
            r.[i] <- uint32 p
            carry <- p >>> 32
        r.[a.Length] <- uint32 carry
        buTrim r (a.Length + 1)

let private buMulSmall (a: uint32[]) (m: uint32) : uint32[] =
    if m = 1u then a else buMulAddSmall a m 0u

let private buShiftLeft (a: uint32[]) (bits: int) : uint32[] =
    if a.Length = 0 || bits = 0 then a
    else
        let wordShift = bits / 32
        let bitShift = bits % 32
        let newLen = a.Length + wordShift + (if bitShift = 0 then 0 else 1)
        let r = Array.zeroCreate<uint32> newLen
        if bitShift = 0 then
            for i = 0 to a.Length - 1 do
                r.[i + wordShift] <- a.[i]
        else
            let rShift = 32 - bitShift
            let mutable carry = 0u
            for i = 0 to a.Length - 1 do
                let v = a.[i]
                r.[i + wordShift] <- (v <<< bitShift) ||| carry
                carry <- v >>> rShift
            r.[a.Length + wordShift] <- carry
        buTrim r newLen

let private pow5Table : uint32[] =
    [|
        1u
        5u
        25u
        125u
        625u
        3125u
        15625u
        78125u
        390625u
        1953125u
        9765625u
        48828125u
        244140625u
        1220703125u
    |]

let private buMulPow5 (a: uint32[]) (exp: int) : uint32[] =
    if a.Length = 0 || exp <= 0 then a
    else
        let mutable cur = a
        let mutable rem = exp
        while rem >= 13 do
            cur <- buMulSmall cur pow5Table.[13]
            rem <- rem - 13
        if rem > 0 then
            cur <- buMulSmall cur pow5Table.[rem]
        cur

let private buMulPow10 (a: uint32[]) (exp: int) : uint32[] =
    if a.Length = 0 || exp <= 0 then a
    else buShiftLeft (buMulPow5 a exp) exp

// Compare 2 * a against b without mutating either operand.
let private buCmpTwice (a: uint32[]) (b: uint32[]) : int =
    buCmp (buShiftLeft a 1) b

// ---------------------------------------------------------------------------
// Exact IEEE-754 double parsing (equivalent to strtod, ties-to-even).
// ---------------------------------------------------------------------------

let private pow10Float : float[] =
    [|
        1.0; 1e1; 1e2; 1e3; 1e4; 1e5; 1e6; 1e7; 1e8; 1e9; 1e10; 1e11; 1e12; 1e13; 1e14
        1e15; 1e16; 1e17; 1e18; 1e19; 1e20; 1e21; 1e22
    |]

let private makeDouble (neg: bool) (rawExp: int) (rawFrac: uint64) : float =
    let signBit = if neg then (1L <<< 63) else 0L
    let bits = signBit ||| (int64 rawExp <<< 52) ||| int64 rawFrac
    BitConverter.Int64BitsToDouble bits

// Build exact significand from decimal digit buffer [0..digitLen-1].
let private buOfDigits (digits: byte[]) (digitLen: int) : uint32[] =
    let mutable acc = buZero
    let mutable i = 0
    while i < digitLen do
        let mutable chunk = 0u
        let mutable mult = 1u
        let mutable k = 0
        while k < 9 && i < digitLen do
            chunk <- chunk * 10u + uint32 digits.[i]
            mult <- mult * 10u
            i <- i + 1
            k <- k + 1
        acc <- buMulAddSmall acc mult chunk
    acc

// Round exact positive value (num / den) * 2^exp2 to nearest-even IEEE-754 double.
// Caller ensures digits are non-zero and sciExp is in [-326, 309].
let private parseDecimalExact (neg: bool) (digits: byte[]) (digitLen: int) (exp10: int) : float =
    let sciExp = exp10 + digitLen - 1
    if sciExp > 309 then
        makeDouble neg 0x7FF 0UL
    elif sciExp < -326 then
        makeDouble neg 0 0UL
    elif digitLen <= 15 && exp10 >= -22 && exp10 <= 22 then
        let mutable sigVal = 0UL
        for i = 0 to digitLen - 1 do
            sigVal <- sigVal * 10UL + uint64 digits.[i]
        let f = float sigVal
        let mag =
            if exp10 >= 0 then f * pow10Float.[exp10]
            else f / pow10Float.[-exp10]
        if neg then -mag else mag
    else
        let sigBu = buOfDigits digits digitLen
        let mutable num = if exp10 > 0 then buMulPow5 sigBu exp10 else sigBu
        let mutable den = if exp10 < 0 then buMulPow5 (buOfUInt64 1UL) (-exp10) else buOfUInt64 1UL
        let p2 = exp10

        // Find binary exponent e such that 1 <= (num / den) * 2^(p2 - e) < 2.
        let mutable e = p2 + (buBitLength num - buBitLength den)
        let mutable shift = p2 - e
        let numScaled = if shift > 0 then buShiftLeft num shift else num
        let denScaled = if shift < 0 then buShiftLeft den (-shift) else den
        if buCmp numScaled denScaled < 0 then
            e <- e - 1
        else
            let denTwice = buShiftLeft denScaled 1
            if buCmp numScaled denTwice >= 0 then
                e <- e + 1

        // Decide exponent for the 53-bit (or subnormal) integer significand q
        // such that value ≈ q * 2^qExp.
        let qExp =
            if e < -1022 then -1074
            else e - 52

        // Prepare num / den so that real value / 2^qExp = num / den.
        let totalShift = p2 - qExp
        if totalShift > 0 then
            num <- buShiftLeft num totalShift
        elif totalShift < 0 then
            den <- buShiftLeft den (-totalShift)

        // Integer division num / den using bit-by-bit restoring division.
        // q is guaranteed <= 2^54.
        let mutable q = 0UL
        let mutable rem = num
        let maxBit =
            let bl = buBitLength num - buBitLength den
            if bl < 0 then 0 else bl + 1
        for b = maxBit downto 0 do
            let dShifted = buShiftLeft den b
            if buCmp rem dShifted >= 0 then
                rem <- buSub rem dShifted
                q <- q ||| (1UL <<< b)

        // Round-to-nearest, ties-to-even.
        let cmp = buCmpTwice rem den
        if cmp > 0 || (cmp = 0 && (q &&& 1UL) = 1UL) then
            q <- q + 1UL

        // Convert (q, qExp) to IEEE-754 double fields.
        if e < -1022 then
            if q >= (1UL <<< 52) then
                // Rounded up from largest subnormal to smallest normal (2^-1022).
                makeDouble neg 1 0UL
            else
                makeDouble neg 0 q
        else
            let mutable rawExp = qExp + 1075
            let mutable mant = q
            if mant >= (1UL <<< 53) then
                mant <- mant >>> 1
                rawExp <- rawExp + 1
            if rawExp >= 0x7FF then
                makeDouble neg 0x7FF 0UL
            else
                makeDouble neg rawExp (mant &&& 0x000FFFFFFFFFFFFFUL)

// ---------------------------------------------------------------------------
// Exact shortest round-trip IEEE-754 double formatting (Burger & Dybvig / Dragon4).
// ---------------------------------------------------------------------------

let private formatIntToBuf (sb: StringBuilder) (v: int) =
    if v = 0 then
        ignore (sb.Append('0'))
    else
        let tmp = Array.zeroCreate<char> 12
        let mutable n = v
        let mutable idx = 0
        while n > 0 do
            tmp.[idx] <- char (int '0' + (n % 10))
            n <- n / 10
            idx <- idx + 1
        for i = idx - 1 downto 0 do
            ignore (sb.Append(tmp.[i]))

let private estimateLog10 (mant: uint64) (exp2: int) : int =
    // Compute floor(log10(mant * 2^exp2)) safely; Dragon4 fixes any ±1 error.
    let mutable m = mant
    let mutable topBit = -1
    while m <> 0UL do
        topBit <- topBit + 1
        m <- m >>> 1
    let log2Approx = float (exp2 + topBit) + 0.5
    let est = log2Approx * 0.30102999566398119521
    if est >= 0.0 then int est
    else
        let i = int est
        if float i = est then i else i - 1

let private divSingleDigit (num: uint32[]) (den: uint32[]) : int * uint32[] =
    let mutable q = 0
    let mutable r = num
    while buCmp r den >= 0 do
        r <- buSub r den
        q <- q + 1
    q, r

let private writeFloat (sb: StringBuilder) (value: float) =
    let bits = BitConverter.DoubleToInt64Bits value
    let neg = bits < 0L
    let rawExp = int ((bits >>> 52) &&& 0x7FFL)
    let rawFrac = bits &&& 0x000FFFFFFFFFFFFFL
    if rawExp = 0x7FF then
        ignore (sb.Append("null"))
    elif rawExp = 0 && rawFrac = 0L then
        if neg then ignore (sb.Append("-0")) else ignore (sb.Append('0'))
    else
        let mant, exp2, lowGapDouble =
            if rawExp = 0 then
                uint64 rawFrac, -1074, false
            else
                (uint64 rawFrac ||| (1UL <<< 52)), rawExp - 1075, (rawFrac = 0L && rawExp > 1)

        let even = (mant &&& 1UL) = 0UL

        // Set up exact positive integers r, s, mPlus, mMinus such that:
        //   value = r / s, upper bound = (r + mPlus) / s, lower bound = (r - mMinus) / s
        let mutable r = buZero
        let mutable s = buZero
        let mutable mPlus = buZero
        let mutable mMinus = buZero
        let mantBu = buOfUInt64 mant
        let oneBu = buOfUInt64 1UL
        if exp2 >= 0 then
            if lowGapDouble then
                r <- buShiftLeft mantBu (exp2 + 2)
                s <- buShiftLeft oneBu 2
                mPlus <- buShiftLeft oneBu (exp2 + 1)
                mMinus <- buShiftLeft oneBu exp2
            else
                r <- buShiftLeft mantBu (exp2 + 1)
                s <- buShiftLeft oneBu 1
                mPlus <- buShiftLeft oneBu exp2
                mMinus <- mPlus
        else
            if lowGapDouble then
                r <- buShiftLeft mantBu 2
                s <- buShiftLeft oneBu (2 - exp2)
                mPlus <- buShiftLeft oneBu 1
                mMinus <- oneBu
            else
                r <- buShiftLeft mantBu 1
                s <- buShiftLeft oneBu (1 - exp2)
                mPlus <- oneBu
                mMinus <- oneBu

        // Initial decimal exponent estimate k ≈ floor(log10(value)) + 1.
        let mutable k = estimateLog10 mant exp2 + 1
        if k > 0 then
            s <- buMulPow10 s k
        elif k < 0 then
            let p = -k
            r <- buMulPow10 r p
            mPlus <- buMulPow10 mPlus p
            mMinus <- buMulPow10 mMinus p

        let isHigh rVal mPlusVal sVal =
            let cmp = buCmp (buAdd rVal mPlusVal) sVal
            if even then cmp >= 0 else cmp > 0

        // Fixup so r / s < 1 and 10 * (r + mPlus) >= s.
        while not (isHigh (buMulSmall r 10u) (buMulSmall mPlus 10u) s) do
            r <- buMulSmall r 10u
            mPlus <- buMulSmall mPlus 10u
            mMinus <- buMulSmall mMinus 10u
            k <- k - 1

        while isHigh r mPlus s do
            s <- buMulSmall s 10u
            k <- k + 1

        // Generate shortest decimal digit sequence.
        let digits = ResizeArray<char>(20)
        let mutable doneFlag = false
        while not doneFlag do
            r <- buMulSmall r 10u
            mPlus <- buMulSmall mPlus 10u
            mMinus <- buMulSmall mMinus 10u
            let d, rem = divSingleDigit r s
            r <- rem
            let cmpLow = buCmp r mMinus
            let tc1 = if even then cmpLow <= 0 else cmpLow < 0
            let cmpHigh = buCmp (buAdd r mPlus) s
            let tc2 = if even then cmpHigh >= 0 else cmpHigh > 0
            if not tc1 && not tc2 then
                digits.Add(char (int '0' + d))
            elif tc1 && not tc2 then
                digits.Add(char (int '0' + d))
                doneFlag <- true
            elif not tc1 && tc2 then
                digits.Add(char (int '0' + d + 1))
                doneFlag <- true
            else
                if buCmpTwice r s < 0 then
                    digits.Add(char (int '0' + d))
                else
                    digits.Add(char (int '0' + d + 1))
                doneFlag <- true

        if neg then ignore (sb.Append('-'))
        let len = digits.Count
        let exp = k - 1
        if len <= k && k <= 21 then
            for i = 0 to len - 1 do ignore (sb.Append(digits.[i]))
            for _ = len to k - 1 do ignore (sb.Append('0'))
        elif 0 < k && k <= 21 then
            for i = 0 to k - 1 do ignore (sb.Append(digits.[i]))
            ignore (sb.Append('.'))
            for i = k to len - 1 do ignore (sb.Append(digits.[i]))
        elif -6 < k && k <= 0 then
            ignore (sb.Append("0."))
            for _ = 1 to -k do ignore (sb.Append('0'))
            for i = 0 to len - 1 do ignore (sb.Append(digits.[i]))
        else
            ignore (sb.Append(digits.[0]))
            if len > 1 then
                ignore (sb.Append('.'))
                for i = 1 to len - 1 do ignore (sb.Append(digits.[i]))
            ignore (sb.Append('e'))
            if exp >= 0 then
                ignore (sb.Append('+'))
                formatIntToBuf sb exp
            else
                ignore (sb.Append('-'))
                formatIntToBuf sb (-exp)

// ---------------------------------------------------------------------------
// Strict UTF-8 decoder (RFC 3629) rejecting BOM, overlongs, surrogates, > U+10FFFF.
// ---------------------------------------------------------------------------

let private isCont (b: int) = (b &&& 0xC0) = 0x80

let private decodeUtf8Strict (bytes: byte[]) : Result<string, string> =
    if isNull bytes then
        Error "UTF-8 input is null."
    elif bytes.Length >= 3 && bytes.[0] = 0xEFuy && bytes.[1] = 0xBBuy && bytes.[2] = 0xBFuy then
        Error "UTF-8 byte order mark is not allowed in JSON."
    else
        let len = bytes.Length
        let sb = StringBuilder(len)
        let mutable i = 0
        let mutable err : string option = None
        while i < len && err.IsNone do
            let b0 = int bytes.[i]
            if b0 <= 0x7F then
                ignore (sb.Append(char b0))
                i <- i + 1
            elif b0 >= 0xC2 && b0 <= 0xDF then
                if i + 1 >= len then
                    err <- Some "Truncated 2-byte UTF-8 sequence."
                else
                    let b1 = int bytes.[i + 1]
                    if not (isCont b1) then
                        err <- Some "Invalid continuation byte in 2-byte UTF-8 sequence."
                    else
                        let cp = ((b0 &&& 0x1F) <<< 6) ||| (b1 &&& 0x3F)
                        ignore (sb.Append(char cp))
                        i <- i + 2
            elif b0 >= 0xE0 && b0 <= 0xEF then
                if i + 2 >= len then
                    err <- Some "Truncated 3-byte UTF-8 sequence."
                else
                    let b1 = int bytes.[i + 1]
                    let b2 = int bytes.[i + 2]
                    if not (isCont b1) || not (isCont b2) then
                        err <- Some "Invalid continuation byte in 3-byte UTF-8 sequence."
                    elif b0 = 0xE0 && b1 < 0xA0 then
                        err <- Some "Overlong 3-byte UTF-8 sequence."
                    elif b0 = 0xED && b1 > 0x9F then
                        err <- Some "UTF-8 encoded surrogate code point is invalid."
                    else
                        let cp = ((b0 &&& 0x0F) <<< 12) ||| ((b1 &&& 0x3F) <<< 6) ||| (b2 &&& 0x3F)
                        ignore (sb.Append(char cp))
                        i <- i + 3
            elif b0 >= 0xF0 && b0 <= 0xF4 then
                if i + 3 >= len then
                    err <- Some "Truncated 4-byte UTF-8 sequence."
                else
                    let b1 = int bytes.[i + 1]
                    let b2 = int bytes.[i + 2]
                    let b3 = int bytes.[i + 3]
                    if not (isCont b1) || not (isCont b2) || not (isCont b3) then
                        err <- Some "Invalid continuation byte in 4-byte UTF-8 sequence."
                    elif b0 = 0xF0 && b1 < 0x90 then
                        err <- Some "Overlong 4-byte UTF-8 sequence."
                    elif b0 = 0xF4 && b1 > 0x8F then
                        err <- Some "UTF-8 code point exceeds U+10FFFF."
                    else
                        let cp =
                            ((b0 &&& 0x07) <<< 18) |||
                            ((b1 &&& 0x3F) <<< 12) |||
                            ((b2 &&& 0x3F) <<< 6) |||
                            (b3 &&& 0x3F)
                        let u = cp - 0x10000
                        ignore (sb.Append(char (0xD800 + (u >>> 10))))
                        ignore (sb.Append(char (0xDC00 + (u &&& 0x3FF))))
                        i <- i + 4
            else
                err <- Some "Invalid UTF-8 byte sequence."
        match err with
        | Some msg -> Error msg
        | None -> Ok (sb.ToString())

// ---------------------------------------------------------------------------
// UTF-8 encoder (RFC 3629), handling UTF-16 surrogate pairs.
// ---------------------------------------------------------------------------

let private encodeUtf8 (text: string) : byte[] =
    let buf = ResizeArray<byte>(text.Length)
    let len = text.Length
    let mutable i = 0
    while i < len do
        let c = int text.[i]
        if c <= 0x7F then
            buf.Add(byte c)
            i <- i + 1
        elif c <= 0x7FF then
            buf.Add(byte (0xC0 ||| (c >>> 6)))
            buf.Add(byte (0x80 ||| (c &&& 0x3F)))
            i <- i + 1
        elif c >= 0xD800 && c <= 0xDBFF then
            if i + 1 < len then
                let lo = int text.[i + 1]
                if lo >= 0xDC00 && lo <= 0xDFFF then
                    let cp = 0x10000 + (((c - 0xD800) <<< 10) ||| (lo - 0xDC00))
                    buf.Add(byte (0xF0 ||| (cp >>> 18)))
                    buf.Add(byte (0x80 ||| ((cp >>> 12) &&& 0x3F)))
                    buf.Add(byte (0x80 ||| ((cp >>> 6) &&& 0x3F)))
                    buf.Add(byte (0x80 ||| (cp &&& 0x3F)))
                    i <- i + 2
                else
                    buf.Add(0xEFuy); buf.Add(0xBFuy); buf.Add(0xBDuy)
                    i <- i + 1
            else
                buf.Add(0xEFuy); buf.Add(0xBFuy); buf.Add(0xBDuy)
                i <- i + 1
        elif c >= 0xDC00 && c <= 0xDFFF then
            buf.Add(0xEFuy); buf.Add(0xBFuy); buf.Add(0xBDuy)
            i <- i + 1
        else
            buf.Add(byte (0xE0 ||| (c >>> 12)))
            buf.Add(byte (0x80 ||| ((c >>> 6) &&& 0x3F)))
            buf.Add(byte (0x80 ||| (c &&& 0x3F)))
            i <- i + 1
    buf.ToArray()

// ---------------------------------------------------------------------------
// Strict RFC 8259 parser.
// ---------------------------------------------------------------------------

let private isJsonWs (c: char) =
    c = ' ' || c = '\t' || c = '\n' || c = '\r'

let private isAsciiDigit (c: char) =
    c >= '0' && c <= '9'

let private hexValue (c: char) : int =
    if c >= '0' && c <= '9' then int c - int '0'
    elif c >= 'a' && c <= 'f' then int c - int 'a' + 10
    elif c >= 'A' && c <= 'F' then int c - int 'A' + 10
    else -1

type private ParserState =
    { Input: string
      Length: int
      mutable Pos: int }

let private skipWs (p: ParserState) =
    while p.Pos < p.Length && isJsonWs p.Input.[p.Pos] do
        p.Pos <- p.Pos + 1

let private parseHex4 (p: ParserState) : int =
    if p.Pos + 4 > p.Length then -1
    else
        let h0 = hexValue p.Input.[p.Pos]
        let h1 = hexValue p.Input.[p.Pos + 1]
        let h2 = hexValue p.Input.[p.Pos + 2]
        let h3 = hexValue p.Input.[p.Pos + 3]
        if h0 < 0 || h1 < 0 || h2 < 0 || h3 < 0 then -1
        else
            p.Pos <- p.Pos + 4
            (h0 <<< 12) ||| (h1 <<< 8) ||| (h2 <<< 4) ||| h3

let private parseStringRaw (p: ParserState) : Result<string, string> =
    if p.Pos >= p.Length || p.Input.[p.Pos] <> '"' then
        Error "Expected '\"' to start string."
    else
        p.Pos <- p.Pos + 1
        let sb = StringBuilder()
        let mutable finished = false
        let mutable err : string option = None
        while p.Pos < p.Length && not finished && err.IsNone do
            let c = p.Input.[p.Pos]
            let code = int c
            if c = '"' then
                p.Pos <- p.Pos + 1
                finished <- true
            elif code < 0x20 then
                err <- Some "Unescaped control character in JSON string."
            elif c = '\\' then
                p.Pos <- p.Pos + 1
                if p.Pos >= p.Length then
                    err <- Some "Unterminated escape sequence in JSON string."
                else
                    let esc = p.Input.[p.Pos]
                    p.Pos <- p.Pos + 1
                    match esc with
                    | '"' -> ignore (sb.Append('"'))
                    | '\\' -> ignore (sb.Append('\\'))
                    | '/' -> ignore (sb.Append('/'))
                    | 'b' -> ignore (sb.Append('\b'))
                    | 'f' -> ignore (sb.Append('\f'))
                    | 'n' -> ignore (sb.Append('\n'))
                    | 'r' -> ignore (sb.Append('\r'))
                    | 't' -> ignore (sb.Append('\t'))
                    | 'u' ->
                        let hi = parseHex4 p
                        if hi < 0 then
                            err <- Some "Invalid \\uXXXX escape sequence."
                        elif hi >= 0xDC00 && hi <= 0xDFFF then
                            err <- Some "Unexpected lone low surrogate in \\uXXXX escape."
                        elif hi >= 0xD800 && hi <= 0xDBFF then
                            if p.Pos + 2 > p.Length || p.Input.[p.Pos] <> '\\' || p.Input.[p.Pos + 1] <> 'u' then
                                err <- Some "Expected low surrogate escape after high surrogate."
                            else
                                p.Pos <- p.Pos + 2
                                let lo = parseHex4 p
                                if lo < 0xDC00 || lo > 0xDFFF then
                                    err <- Some "Invalid low surrogate in surrogate pair escape."
                                else
                                    ignore (sb.Append(char hi))
                                    ignore (sb.Append(char lo))
                        else
                            ignore (sb.Append(char hi))
                    | _ ->
                        err <- Some "Invalid escape character in JSON string."
            elif code >= 0xD800 && code <= 0xDBFF then
                if p.Pos + 1 >= p.Length then
                    err <- Some "Unpaired high surrogate in JSON string."
                else
                    let lo = int p.Input.[p.Pos + 1]
                    if lo < 0xDC00 || lo > 0xDFFF then
                        err <- Some "Unpaired high surrogate in JSON string."
                    else
                        ignore (sb.Append(c))
                        ignore (sb.Append(p.Input.[p.Pos + 1]))
                        p.Pos <- p.Pos + 2
            elif code >= 0xDC00 && code <= 0xDFFF then
                err <- Some "Unpaired low surrogate in JSON string."
            else
                ignore (sb.Append(c))
                p.Pos <- p.Pos + 1
        match err with
        | Some msg -> Error msg
        | None ->
            if finished then Ok (sb.ToString())
            else Error "Unterminated JSON string."

let private parseNumber (p: ParserState) : Result<JsonValue, string> =
    let s = p.Input
    let len = p.Length
    let mutable neg = false
    if p.Pos < len && s.[p.Pos] = '-' then
        neg <- true
        p.Pos <- p.Pos + 1

    if p.Pos >= len || not (isAsciiDigit s.[p.Pos]) then
        Error "Invalid JSON number."
    else
        let maxSig = 770
        let digits = Array.zeroCreate<byte> (maxSig + 1)
        let mutable sigLen = 0
        let mutable seenNonZero = false
        let mutable droppedDigits = 0
        let mutable droppedNonZero = false

        let pushDigit (ch: char) (inFrac: bool) (fracCount: int ref) =
            let d = int ch - int '0'
            if inFrac then fracCount.Value <- fracCount.Value + 1
            if not seenNonZero then
                if d <> 0 then
                    seenNonZero <- true
                    digits.[0] <- byte d
                    sigLen <- 1
            elif sigLen < maxSig then
                digits.[sigLen] <- byte d
                sigLen <- sigLen + 1
            else
                droppedDigits <- droppedDigits + 1
                if d <> 0 then droppedNonZero <- true

        let fracCount = ref 0
        let first = s.[p.Pos]
        if first = '0' then
            p.Pos <- p.Pos + 1
            if p.Pos < len && isAsciiDigit s.[p.Pos] then
                Error "Leading zero is not allowed in JSON number."
            else
                // Valid integer part '0'.
                () |> ignore
                let mutable valid = true
                let mutable errMsg = ""
                if p.Pos < len && s.[p.Pos] = '.' then
                    p.Pos <- p.Pos + 1
                    if p.Pos >= len || not (isAsciiDigit s.[p.Pos]) then
                        valid <- false
                        errMsg <- "Expected digit after decimal point in JSON number."
                    else
                        while p.Pos < len && isAsciiDigit s.[p.Pos] do
                            pushDigit s.[p.Pos] true fracCount
                            p.Pos <- p.Pos + 1
                let mutable expSign = 1
                let mutable expVal = 0
                let mutable expOverflow = false
                if valid && p.Pos < len && (s.[p.Pos] = 'e' || s.[p.Pos] = 'E') then
                    p.Pos <- p.Pos + 1
                    if p.Pos < len && (s.[p.Pos] = '+' || s.[p.Pos] = '-') then
                        if s.[p.Pos] = '-' then expSign <- -1
                        p.Pos <- p.Pos + 1
                    if p.Pos >= len || not (isAsciiDigit s.[p.Pos]) then
                        valid <- false
                        errMsg <- "Expected digit in JSON number exponent."
                    else
                        while p.Pos < len && isAsciiDigit s.[p.Pos] do
                            let d = int s.[p.Pos] - int '0'
                            if expVal < 100000000 then
                                expVal <- expVal * 10 + d
                            else
                                expOverflow <- true
                            p.Pos <- p.Pos + 1
                if not valid then
                    Error errMsg
                elif not seenNonZero then
                    Ok (Number (if neg then -0.0 else 0.0))
                elif expOverflow then
                    if expSign > 0 then Ok (Number (makeDouble neg 0x7FF 0UL))
                    else Ok (Number (makeDouble neg 0 0UL))
                else
                    // Position of the last kept digit relative to the decimal point.
                    // For '0.005': fracCount=3, sigLen=1 -> exp10 = -3.
                    let mutable actualLen = sigLen
                    let mutable exp10 = expSign * expVal - fracCount.Value + droppedDigits
                    if droppedNonZero && actualLen = maxSig then
                        digits.[actualLen] <- 1uy
                        actualLen <- actualLen + 1
                        exp10 <- exp10 - 1
                    Ok (Number (parseDecimalExact neg digits actualLen exp10))
        else
            let mutable intDropped = 0
            while p.Pos < len && isAsciiDigit s.[p.Pos] do
                let prevSig = sigLen
                pushDigit s.[p.Pos] false fracCount
                if prevSig = maxSig then intDropped <- intDropped + 1
                p.Pos <- p.Pos + 1
            let mutable valid = true
            let mutable errMsg = ""
            if p.Pos < len && s.[p.Pos] = '.' then
                p.Pos <- p.Pos + 1
                if p.Pos >= len || not (isAsciiDigit s.[p.Pos]) then
                    valid <- false
                    errMsg <- "Expected digit after decimal point in JSON number."
                else
                    while p.Pos < len && isAsciiDigit s.[p.Pos] do
                        pushDigit s.[p.Pos] true fracCount
                        p.Pos <- p.Pos + 1
            let mutable expSign = 1
            let mutable expVal = 0
            let mutable expOverflow = false
            if valid && p.Pos < len && (s.[p.Pos] = 'e' || s.[p.Pos] = 'E') then
                p.Pos <- p.Pos + 1
                if p.Pos < len && (s.[p.Pos] = '+' || s.[p.Pos] = '-') then
                    if s.[p.Pos] = '-' then expSign <- -1
                    p.Pos <- p.Pos + 1
                if p.Pos >= len || not (isAsciiDigit s.[p.Pos]) then
                    valid <- false
                    errMsg <- "Expected digit in JSON number exponent."
                else
                    while p.Pos < len && isAsciiDigit s.[p.Pos] do
                        let d = int s.[p.Pos] - int '0'
                        if expVal < 100000000 then
                            expVal <- expVal * 10 + d
                        else
                            expOverflow <- true
                        p.Pos <- p.Pos + 1
            if not valid then
                Error errMsg
            elif expOverflow then
                if expSign > 0 then Ok (Number (makeDouble neg 0x7FF 0UL))
                else Ok (Number (makeDouble neg 0 0UL))
            else
                let mutable actualLen = sigLen
                let mutable exp10 = expSign * expVal - fracCount.Value + droppedDigits
                if droppedNonZero && actualLen = maxSig then
                    digits.[actualLen] <- 1uy
                    actualLen <- actualLen + 1
                    exp10 <- exp10 - 1
                // Adjust if integer digits alone were truncated (already counted in droppedDigits)
                let _ = intDropped
                Ok (Number (parseDecimalExact neg digits actualLen exp10))

let private matchLiteral (p: ParserState) (lit: string) : bool =
    if p.Pos + lit.Length > p.Length then false
    else
        let mutable ok = true
        let mutable i = 0
        while ok && i < lit.Length do
            if p.Input.[p.Pos + i] <> lit.[i] then ok <- false
            i <- i + 1
        if ok then p.Pos <- p.Pos + lit.Length
        ok

let rec private parseValue (p: ParserState) (depth: int) : Result<JsonValue, string> =
    skipWs p
    if p.Pos >= p.Length then
        Error "Unexpected end of JSON input."
    else
        let c = p.Input.[p.Pos]
        if c = '{' then parseObject p depth
        elif c = '[' then parseArray p depth
        elif c = '"' then
            match parseStringRaw p with
            | Ok s -> Ok (String s)
            | Error e -> Error e
        elif c = 't' then
            if matchLiteral p "true" then Ok (Bool true)
            else Error "Invalid literal in JSON input."
        elif c = 'f' then
            if matchLiteral p "false" then Ok (Bool false)
            else Error "Invalid literal in JSON input."
        elif c = 'n' then
            if matchLiteral p "null" then Ok Null
            else Error "Invalid literal in JSON input."
        elif c = '-' || isAsciiDigit c then
            parseNumber p
        else
            Error "Unexpected character in JSON input."

and private parseArray (p: ParserState) (depth: int) : Result<JsonValue, string> =
    if depth + 1 > maxNestingDepth then
        Error "Maximum JSON nesting depth (128) exceeded."
    else
        p.Pos <- p.Pos + 1
        skipWs p
        if p.Pos < p.Length && p.Input.[p.Pos] = ']' then
            p.Pos <- p.Pos + 1
            Ok (Array [])
        else
            let mutable items = []
            let mutable doneFlag = false
            let mutable err : string option = None
            while not doneFlag && err.IsNone do
                match parseValue p (depth + 1) with
                | Error e -> err <- Some e
                | Ok v ->
                    items <- v :: items
                    skipWs p
                    if p.Pos >= p.Length then
                        err <- Some "Unterminated JSON array."
                    elif p.Input.[p.Pos] = ',' then
                        p.Pos <- p.Pos + 1
                        skipWs p
                        if p.Pos < p.Length && p.Input.[p.Pos] = ']' then
                            err <- Some "Trailing comma in JSON array."
                    elif p.Input.[p.Pos] = ']' then
                        p.Pos <- p.Pos + 1
                        doneFlag <- true
                    else
                        err <- Some "Expected ',' or ']' in JSON array."
            match err with
            | Some e -> Error e
            | None -> Ok (Array (List.rev items))

and private parseObject (p: ParserState) (depth: int) : Result<JsonValue, string> =
    if depth + 1 > maxNestingDepth then
        Error "Maximum JSON nesting depth (128) exceeded."
    else
        p.Pos <- p.Pos + 1
        skipWs p
        if p.Pos < p.Length && p.Input.[p.Pos] = '}' then
            p.Pos <- p.Pos + 1
            Ok (Object [])
        else
            let mutable fields = []
            let mutable doneFlag = false
            let mutable err : string option = None
            while not doneFlag && err.IsNone do
                skipWs p
                if p.Pos >= p.Length || p.Input.[p.Pos] <> '"' then
                    err <- Some "Expected quoted property name in JSON object."
                else
                    match parseStringRaw p with
                    | Error e -> err <- Some e
                    | Ok key ->
                        skipWs p
                        if p.Pos >= p.Length || p.Input.[p.Pos] <> ':' then
                            err <- Some "Expected ':' after property name in JSON object."
                        else
                            p.Pos <- p.Pos + 1
                            match parseValue p (depth + 1) with
                            | Error e -> err <- Some e
                            | Ok v ->
                                fields <- (key, v) :: fields
                                skipWs p
                                if p.Pos >= p.Length then
                                    err <- Some "Unterminated JSON object."
                                elif p.Input.[p.Pos] = ',' then
                                    p.Pos <- p.Pos + 1
                                    skipWs p
                                    if p.Pos < p.Length && p.Input.[p.Pos] = '}' then
                                        err <- Some "Trailing comma in JSON object."
                                elif p.Input.[p.Pos] = '}' then
                                    p.Pos <- p.Pos + 1
                                    doneFlag <- true
                                else
                                    err <- Some "Expected ',' or '}' in JSON object."
            match err with
            | Some e -> Error e
            | None -> Ok (Object (List.rev fields))

let parse (text: string) : Result<JsonValue, string> =
    if isNull text then
        Error "JSON input string is null."
    else
        let p = { Input = text; Length = text.Length; Pos = 0 }
        match parseValue p 0 with
        | Error e -> Error e
        | Ok v ->
            skipWs p
            if p.Pos <> p.Length then
                Error "Unexpected trailing content after JSON value."
            else
                Ok v

let parseUtf8 (bytes: byte[]) : Result<JsonValue, string> =
    match decodeUtf8Strict bytes with
    | Error e -> Error e
    | Ok text -> parse text

// ---------------------------------------------------------------------------
// Serializer.
// ---------------------------------------------------------------------------

let private hexDigitLower (n: int) : char =
    if n < 10 then char (int '0' + n)
    else char (int 'a' + n - 10)

let private writeJsonString (sb: StringBuilder) (s: string) =
    ignore (sb.Append('"'))
    for i = 0 to s.Length - 1 do
        let c = s.[i]
        let code = int c
        if c = '"' then ignore (sb.Append("\\\""))
        elif c = '\\' then ignore (sb.Append("\\\\"))
        elif c = '\b' then ignore (sb.Append("\\b"))
        elif c = '\f' then ignore (sb.Append("\\f"))
        elif c = '\n' then ignore (sb.Append("\\n"))
        elif c = '\r' then ignore (sb.Append("\\r"))
        elif c = '\t' then ignore (sb.Append("\\t"))
        elif code < 0x20 then
            ignore (sb.Append("\\u00"))
            ignore (sb.Append(hexDigitLower ((code >>> 4) &&& 0xF)))
            ignore (sb.Append(hexDigitLower (code &&& 0xF)))
        else
            ignore (sb.Append(c))
    ignore (sb.Append('"'))

let rec private writeValue (sb: StringBuilder) (value: JsonValue) =
    match value with
    | Null -> ignore (sb.Append("null"))
    | Bool true -> ignore (sb.Append("true"))
    | Bool false -> ignore (sb.Append("false"))
    | Number n -> writeFloat sb n
    | String s -> writeJsonString sb s
    | Array items ->
        ignore (sb.Append('['))
        let mutable first = true
        for item in items do
            if not first then ignore (sb.Append(','))
            first <- false
            writeValue sb item
        ignore (sb.Append(']'))
    | Object fields ->
        ignore (sb.Append('{'))
        let mutable first = true
        for (k, v) in fields do
            if not first then ignore (sb.Append(','))
            first <- false
            writeJsonString sb k
            ignore (sb.Append(':'))
            writeValue sb v
        ignore (sb.Append('}'))

let stringify (value: JsonValue) : string =
    let sb = StringBuilder()
    writeValue sb value
    sb.ToString()

let toUtf8 (value: JsonValue) : byte[] =
    encodeUtf8 (stringify value)

// ---------------------------------------------------------------------------
// Value accessors.
// ---------------------------------------------------------------------------

let private isFiniteAndIntegral (x: float) : bool =
    let bits = BitConverter.DoubleToInt64Bits x
    let exp = int ((bits >>> 52) &&& 0x7FFL)
    if exp = 0x7FF then false
    elif exp = 0 then (bits &&& 0x000FFFFFFFFFFFFFL) = 0L
    else
        let unbiased = exp - 1023
        if unbiased < 0 then false
        elif unbiased >= 52 then true
        else
            let fracBits = 52 - unbiased
            let mask = (1L <<< fracBits) - 1L
            (bits &&& mask) = 0L

let tryProp (name: string) (value: JsonValue) : JsonValue option =
    match value with
    | Object fields ->
        let mutable rest = fields
        let mutable found : JsonValue option = None
        while not (List.isEmpty rest) && found.IsNone do
            let (k, v) = List.head rest
            if k = name then found <- Some v
            rest <- List.tail rest
        found
    | _ -> None

let tryString (value: JsonValue) : string option =
    match value with
    | String s -> Some s
    | _ -> None

let tryBool (value: JsonValue) : bool option =
    match value with
    | Bool b -> Some b
    | _ -> None

let tryInt (value: JsonValue) : int option =
    match value with
    | Number n ->
        if isFiniteAndIntegral n && n >= -2147483648.0 && n <= 2147483647.0 then
            Some (int n)
        else None
    | _ -> None

let tryInt64 (value: JsonValue) : int64 option =
    match value with
    | Number n ->
        if isFiniteAndIntegral n && n >= -9223372036854775808.0 && n < 9223372036854775808.0 then
            Some (int64 n)
        else None
    | _ -> None

let tryFloat (value: JsonValue) : float option =
    match value with
    | Number n -> Some n
    | _ -> None

let tryArray (value: JsonValue) : JsonValue list option =
    match value with
    | Array items -> Some items
    | _ -> None

let tryObject (value: JsonValue) : (string * JsonValue) list option =
    match value with
    | Object fields -> Some fields
    | _ -> None

let tryStringList (value: JsonValue) : string list option =
    match value with
    | Array items ->
        let mutable rest = items
        let mutable acc = []
        let mutable ok = true
        while ok && not (List.isEmpty rest) do
            match List.head rest with
            | String s ->
                acc <- s :: acc
                rest <- List.tail rest
            | _ ->
                ok <- false
        if ok then Some (List.rev acc) else None
    | _ -> None
