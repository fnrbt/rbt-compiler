/// Pure-F# arbitrary-precision signed integer (little-endian base 2^32 limbs).
module Rbt.Stdlib.BigInt

/// Arbitrary-precision signed integer.
/// Invariants: Sign is -1, 0, or 1; Limbs are little-endian base 2^32 with no
/// trailing zero limbs; zero has Sign = 0 and empty Limbs.
type BigInt = { Sign: int; Limbs: uint32[] }

let zero : BigInt = { Sign = 0; Limbs = [||] }
let one : BigInt = { Sign = 1; Limbs = [| 1u |] }
let minusOne : BigInt = { Sign = -1; Limbs = [| 1u |] }

let private maxUInt32AsUInt64 = 0xFFFFFFFFUL
let private baseUInt64 = 0x100000000UL
let private baseInt64 = 0x100000000L

let private normalizeMag (limbs: uint32[]) : uint32[] =
    let mutable n = limbs.Length
    while n > 0 && limbs.[n - 1] = 0u do
        n <- n - 1
    if n = 0 then [||]
    elif n = limbs.Length then limbs
    else
        let res = Array.zeroCreate<uint32> n
        for i = 0 to n - 1 do
            res.[i] <- limbs.[i]
        res

let private effectiveLen (limbs: uint32[]) : int =
    let mutable n = limbs.Length
    while n > 0 && limbs.[n - 1] = 0u do
        n <- n - 1
    n

let private fromMag (sign: int) (limbs: uint32[]) : BigInt =
    let norm = normalizeMag limbs
    if norm.Length = 0 || sign = 0 then zero
    else { Sign = (if sign < 0 then -1 else 1); Limbs = norm }

let private limbAt (limbs: uint32[]) (index: int) : uint32 =
    if index >= 0 && index < limbs.Length then limbs.[index] else 0u

let private bitLengthU32 (v: uint32) : int =
    let mutable x = v
    let mutable n = 0
    if (x &&& 0xFFFF0000u) <> 0u then
        n <- n + 16
        x <- x >>> 16
    if (x &&& 0x0000FF00u) <> 0u then
        n <- n + 8
        x <- x >>> 8
    if (x &&& 0x000000F0u) <> 0u then
        n <- n + 4
        x <- x >>> 4
    if (x &&& 0x0000000Cu) <> 0u then
        n <- n + 2
        x <- x >>> 2
    if (x &&& 0x00000002u) <> 0u then
        n <- n + 1
        x <- x >>> 1
    if x <> 0u then
        n <- n + 1
    n

let private leadingZerosU32 (v: uint32) : int =
    32 - bitLengthU32 v

let isZero (x: BigInt) : bool =
    x.Sign = 0 || effectiveLen x.Limbs = 0

let sign (x: BigInt) : int =
    if isZero x then 0
    elif x.Sign < 0 then -1
    else 1

let ofUInt64 (value: uint64) : BigInt =
    if value = 0UL then zero
    else
        let lo = uint32 (value &&& maxUInt32AsUInt64)
        let hi = uint32 (value >>> 32)
        if hi = 0u then { Sign = 1; Limbs = [| lo |] }
        else { Sign = 1; Limbs = [| lo; hi |] }

let ofInt64 (value: int64) : BigInt =
    if value = 0L then zero
    elif value > 0L then ofUInt64 (uint64 value)
    else
        // Avoids signed overflow for Int64.MinValue.
        let mag = uint64 (-(value + 1L)) + 1UL
        let pos = ofUInt64 mag
        { Sign = -1; Limbs = pos.Limbs }

let ofInt (value: int) : BigInt =
    ofInt64 (int64 value)

let toUInt64Option (x: BigInt) : uint64 option =
    let s = sign x
    if s = 0 then Some 0UL
    elif s < 0 then None
    else
        let n = effectiveLen x.Limbs
        if n = 1 then Some (uint64 x.Limbs.[0])
        elif n = 2 then Some ((uint64 x.Limbs.[1] <<< 32) ||| uint64 x.Limbs.[0])
        else None

let toInt64Option (x: BigInt) : int64 option =
    let s = sign x
    if s = 0 then Some 0L
    else
        let n = effectiveLen x.Limbs
        if n > 2 then None
        else
            let mag =
                if n = 1 then uint64 x.Limbs.[0]
                else (uint64 x.Limbs.[1] <<< 32) ||| uint64 x.Limbs.[0]
            if s > 0 then
                if mag <= 0x7FFFFFFFFFFFFFFFUL then Some (int64 mag)
                else None
            else
                if mag < 0x8000000000000000UL then Some (-(int64 mag))
                elif mag = 0x8000000000000000UL then Some System.Int64.MinValue
                else None

let bitLength (x: BigInt) : int =
    if isZero x then 0
    else
        let n = effectiveLen x.Limbs
        (n - 1) * 32 + bitLengthU32 x.Limbs.[n - 1]

let private pow2Float (exp: int) : float =
    let mutable result = 1.0
    let mutable baseVal = 2.0
    let mutable e = exp
    while e > 0 do
        if (e &&& 1) <> 0 then result <- result * baseVal
        e <- e >>> 1
        if e > 0 then baseVal <- baseVal * baseVal
    result

let toFloat (x: BigInt) : float =
    let s = sign x
    if s = 0 then 0.0
    else
        let bits = bitLength x
        let magVal =
            if bits <= 53 then
                let lo = uint64 (limbAt x.Limbs 0)
                let hi = uint64 (limbAt x.Limbs 1)
                float ((hi <<< 32) ||| lo)
            elif bits > 1025 then
                System.Double.PositiveInfinity
            else
                let shift = bits - 53
                let wordIdx = shift / 32
                let bitOff = shift % 32
                let w0 = uint64 (limbAt x.Limbs wordIdx)
                let w1 = uint64 (limbAt x.Limbs (wordIdx + 1))
                let w2 = uint64 (limbAt x.Limbs (wordIdx + 2))
                let top53 =
                    if bitOff = 0 then
                        (w0 ||| (w1 <<< 32)) &&& 0x001FFFFFFFFFFFFFUL
                    else
                        ((w0 >>> bitOff) ||| (w1 <<< (32 - bitOff)) ||| (w2 <<< (64 - bitOff)))
                        &&& 0x001FFFFFFFFFFFFFUL
                let rIdx = shift - 1
                let roundBit = (limbAt x.Limbs (rIdx / 32) >>> (rIdx % 32)) &&& 1u
                let mutable sticky = false
                if rIdx > 0 then
                    let rWord = rIdx / 32
                    let rBit = rIdx % 32
                    let mutable i = 0
                    while not sticky && i < rWord do
                        if x.Limbs.[i] <> 0u then sticky <- true
                        i <- i + 1
                    if not sticky && rBit > 0 then
                        let mask = (1u <<< rBit) - 1u
                        if (x.Limbs.[rWord] &&& mask) <> 0u then sticky <- true
                // IEEE-754 round-to-nearest, ties-to-even.
                let roundUp = roundBit = 1u && (sticky || (top53 &&& 1UL) = 1UL)
                let mutable sig53 = if roundUp then top53 + 1UL else top53
                let mutable exp2 = shift
                if sig53 = 0x0020000000000000UL then
                    sig53 <- sig53 >>> 1
                    exp2 <- exp2 + 1
                if exp2 > 971 then System.Double.PositiveInfinity
                else float sig53 * pow2Float exp2
        if s < 0 then -magVal else magVal

let abs (x: BigInt) : BigInt =
    if isZero x then zero
    elif x.Sign < 0 then { Sign = 1; Limbs = x.Limbs }
    else x

let negate (x: BigInt) : BigInt =
    if isZero x then zero
    else { Sign = -x.Sign; Limbs = x.Limbs }

let private compareMag (a: uint32[]) (b: uint32[]) : int =
    let lenA = effectiveLen a
    let lenB = effectiveLen b
    if lenA < lenB then -1
    elif lenA > lenB then 1
    else
        let mutable i = lenA - 1
        let mutable cmp = 0
        while i >= 0 && cmp = 0 do
            if a.[i] < b.[i] then cmp <- -1
            elif a.[i] > b.[i] then cmp <- 1
            i <- i - 1
        cmp

let compare (a: BigInt) (b: BigInt) : int =
    let sa = sign a
    let sb = sign b
    if sa < sb then -1
    elif sa > sb then 1
    elif sa = 0 then 0
    else
        let c = compareMag a.Limbs b.Limbs
        if sa > 0 then c else -c

let equals (a: BigInt) (b: BigInt) : bool =
    compare a b = 0

let private addMag (a: uint32[]) (b: uint32[]) : uint32[] =
    let lenA = effectiveLen a
    let lenB = effectiveLen b
    let maxLen = if lenA > lenB then lenA else lenB
    if maxLen = 0 then [||]
    else
        let res = Array.zeroCreate<uint32> (maxLen + 1)
        let mutable carry = 0UL
        for i = 0 to maxLen - 1 do
            let ai = if i < lenA then uint64 a.[i] else 0UL
            let bi = if i < lenB then uint64 b.[i] else 0UL
            let sum = ai + bi + carry
            res.[i] <- uint32 sum
            carry <- sum >>> 32
        res.[maxLen] <- uint32 carry
        normalizeMag res

// Assumes |a| >= |b|.
let private subMag (a: uint32[]) (b: uint32[]) : uint32[] =
    let lenA = effectiveLen a
    let lenB = effectiveLen b
    if lenA = 0 then [||]
    else
        let res = Array.zeroCreate<uint32> lenA
        let mutable borrow = 0L
        for i = 0 to lenA - 1 do
            let ai = int64 a.[i]
            let bi = if i < lenB then int64 b.[i] else 0L
            let diff = ai - bi - borrow
            if diff < 0L then
                res.[i] <- uint32 (diff + baseInt64)
                borrow <- 1L
            else
                res.[i] <- uint32 diff
                borrow <- 0L
        normalizeMag res

let add (a: BigInt) (b: BigInt) : BigInt =
    let sa = sign a
    let sb = sign b
    if sa = 0 then b
    elif sb = 0 then a
    elif sa = sb then fromMag sa (addMag a.Limbs b.Limbs)
    else
        let c = compareMag a.Limbs b.Limbs
        if c = 0 then zero
        elif c > 0 then fromMag sa (subMag a.Limbs b.Limbs)
        else fromMag sb (subMag b.Limbs a.Limbs)

let sub (a: BigInt) (b: BigInt) : BigInt =
    add a (negate b)

let private mulMag (a: uint32[]) (b: uint32[]) : uint32[] =
    let lenA = effectiveLen a
    let lenB = effectiveLen b
    if lenA = 0 || lenB = 0 then [||]
    else
        let res = Array.zeroCreate<uint32> (lenA + lenB)
        for i = 0 to lenA - 1 do
            let ai = uint64 a.[i]
            if ai <> 0UL then
                let mutable carry = 0UL
                for j = 0 to lenB - 1 do
                    let prod = ai * uint64 b.[j] + uint64 res.[i + j] + carry
                    res.[i + j] <- uint32 prod
                    carry <- prod >>> 32
                let mutable k = i + lenB
                while carry <> 0UL do
                    let sum = uint64 res.[k] + carry
                    res.[k] <- uint32 sum
                    carry <- sum >>> 32
                    k <- k + 1
        normalizeMag res

let mul (a: BigInt) (b: BigInt) : BigInt =
    let sa = sign a
    let sb = sign b
    if sa = 0 || sb = 0 then zero
    else fromMag (if sa = sb then 1 else -1) (mulMag a.Limbs b.Limbs)

let private divRemSingle (u: uint32[]) (v: uint32) : uint32[] * uint32 =
    let n = effectiveLen u
    if n = 0 then [||], 0u
    else
        let q = Array.zeroCreate<uint32> n
        let d = uint64 v
        let mutable rem = 0UL
        for i = n - 1 downto 0 do
            let cur = (rem <<< 32) ||| uint64 u.[i]
            q.[i] <- uint32 (cur / d)
            rem <- cur % d
        normalizeMag q, uint32 rem

// Knuth TAOCP Vol. 2, 4.3.1, Algorithm D for normalized base 2^32 magnitudes.
// Assumes lenU >= lenV >= 2 and u >= v.
let private divRemKnuth (u: uint32[]) (lenU: int) (v: uint32[]) (lenV: int) : uint32[] * uint32[] =
    let n = lenV
    let m = lenU - n
    let s = leadingZerosU32 v.[n - 1]
    let un = Array.zeroCreate<uint32> (m + n + 1)
    let vn = Array.zeroCreate<uint32> n
    if s = 0 then
        for i = 0 to lenU - 1 do
            un.[i] <- u.[i]
        for i = 0 to n - 1 do
            vn.[i] <- v.[i]
    else
        let rs = 32 - s
        let mutable carry = 0u
        for i = 0 to n - 1 do
            vn.[i] <- (v.[i] <<< s) ||| carry
            carry <- v.[i] >>> rs
        carry <- 0u
        for i = 0 to lenU - 1 do
            un.[i] <- (u.[i] <<< s) ||| carry
            carry <- u.[i] >>> rs
        un.[lenU] <- carry

    let q = Array.zeroCreate<uint32> (m + 1)
    let vn1 = uint64 vn.[n - 1]
    let vn2 = uint64 vn.[n - 2]

    for j = m downto 0 do
        let dividend = (uint64 un.[j + n] <<< 32) ||| uint64 un.[j + n - 1]
        let mutable qhat = dividend / vn1
        let mutable rhat = dividend - qhat * vn1
        let mutable refine = true
        while refine do
            if qhat >= baseUInt64 || qhat * vn2 > (rhat <<< 32) + uint64 un.[j + n - 2] then
                qhat <- qhat - 1UL
                rhat <- rhat + vn1
                if rhat >= baseUInt64 then refine <- false
            else
                refine <- false

        let mutable carry = 0UL
        let mutable borrow = 0L
        for i = 0 to n - 1 do
            let p = qhat * uint64 vn.[i] + carry
            carry <- p >>> 32
            let diff = int64 un.[j + i] - int64 (p &&& maxUInt32AsUInt64) - borrow
            if diff < 0L then
                un.[j + i] <- uint32 (diff + baseInt64)
                borrow <- 1L
            else
                un.[j + i] <- uint32 diff
                borrow <- 0L
        let finalDiff = int64 un.[j + n] - int64 carry - borrow
        if finalDiff < 0L then
            q.[j] <- uint32 (qhat - 1UL)
            let mutable c = 0UL
            for i = 0 to n - 1 do
                let sum = uint64 un.[j + i] + uint64 vn.[i] + c
                un.[j + i] <- uint32 sum
                c <- sum >>> 32
            un.[j + n] <- uint32 (finalDiff + int64 c)
        else
            q.[j] <- uint32 qhat
            un.[j + n] <- uint32 finalDiff

    let r = Array.zeroCreate<uint32> n
    if s = 0 then
        for i = 0 to n - 1 do
            r.[i] <- un.[i]
    else
        let ls = 32 - s
        for i = 0 to n - 2 do
            r.[i] <- (un.[i] >>> s) ||| (un.[i + 1] <<< ls)
        r.[n - 1] <- un.[n - 1] >>> s
    normalizeMag q, normalizeMag r

let divRem (a: BigInt) (b: BigInt) : BigInt * BigInt =
    let sb = sign b
    if sb = 0 then raise (System.DivideByZeroException())
    let sa = sign a
    if sa = 0 then zero, zero
    else
        let cmp = compareMag a.Limbs b.Limbs
        if cmp < 0 then zero, a
        elif cmp = 0 then (if sa = sb then one else minusOne), zero
        else
            let qSign = if sa = sb then 1 else -1
            let lenU = effectiveLen a.Limbs
            let lenV = effectiveLen b.Limbs
            if lenV = 1 then
                let q, r = divRemSingle a.Limbs b.Limbs.[0]
                let rBig = if r = 0u then zero else { Sign = sa; Limbs = [| r |] }
                fromMag qSign q, rBig
            else
                let q, r = divRemKnuth a.Limbs lenU b.Limbs lenV
                fromMag qSign q, fromMag sa r

let div (a: BigInt) (b: BigInt) : BigInt =
    fst (divRem a b)

let rem (a: BigInt) (b: BigInt) : BigInt =
    snd (divRem a b)

let pow (baseVal: BigInt) (exp: int) : BigInt =
    if exp < 0 then invalidArg "exp" "Exponent must be non-negative."
    elif exp = 0 then one
    elif isZero baseVal then zero
    else
        let s = sign baseVal
        let len = effectiveLen baseVal.Limbs
        if len = 1 && baseVal.Limbs.[0] = 1u then
            if s > 0 || (exp &&& 1) = 0 then one else minusOne
        else
            let mutable result = one
            let mutable b = baseVal
            let mutable e = exp
            while e > 0 do
                if (e &&& 1) <> 0 then result <- mul result b
                e <- e >>> 1
                if e > 0 then b <- mul b b
            result

let pow10 (exp: int) : BigInt =
    if exp < 0 then invalidArg "exp" "Exponent must be non-negative."
    else pow { Sign = 1; Limbs = [| 10u |] } exp

let private shiftLeftMag (limbs: uint32[]) (count: int) : uint32[] =
    let len = effectiveLen limbs
    if len = 0 then [||]
    elif count = 0 then normalizeMag limbs
    else
        let wordShift = count / 32
        let bitShift = count % 32
        if bitShift = 0 then
            let res = Array.zeroCreate<uint32> (len + wordShift)
            for i = 0 to len - 1 do
                res.[i + wordShift] <- limbs.[i]
            res
        else
            let rShift = 32 - bitShift
            let res = Array.zeroCreate<uint32> (len + wordShift + 1)
            let mutable carry = 0u
            for i = 0 to len - 1 do
                let v = limbs.[i]
                res.[i + wordShift] <- (v <<< bitShift) ||| carry
                carry <- v >>> rShift
            res.[len + wordShift] <- carry
            normalizeMag res

let private shiftRightMag (limbs: uint32[]) (count: int) : uint32[] * bool =
    let len = effectiveLen limbs
    if len = 0 then [||], false
    elif count = 0 then normalizeMag limbs, false
    else
        let wordShift = count / 32
        let bitShift = count % 32
        if wordShift >= len then [||], true
        else
            let mutable dropped = false
            let mutable i = 0
            while not dropped && i < wordShift do
                if limbs.[i] <> 0u then dropped <- true
                i <- i + 1
            if not dropped && bitShift > 0 then
                let mask = (1u <<< bitShift) - 1u
                if (limbs.[wordShift] &&& mask) <> 0u then dropped <- true
            let newLen = len - wordShift
            let res = Array.zeroCreate<uint32> newLen
            if bitShift = 0 then
                for k = 0 to newLen - 1 do
                    res.[k] <- limbs.[k + wordShift]
            else
                let lShift = 32 - bitShift
                for k = 0 to newLen - 2 do
                    res.[k] <- (limbs.[k + wordShift] >>> bitShift) ||| (limbs.[k + wordShift + 1] <<< lShift)
                res.[newLen - 1] <- limbs.[len - 1] >>> bitShift
            normalizeMag res, dropped

let rec shiftLeft (x: BigInt) (count: int) : BigInt =
    if count = 0 || isZero x then x
    elif count < 0 then
        if count = System.Int32.MinValue then invalidArg "count" "Shift count out of range."
        else shiftRight x (-count)
    else
        fromMag (sign x) (shiftLeftMag x.Limbs count)

and shiftRight (x: BigInt) (count: int) : BigInt =
    if count = 0 || isZero x then x
    elif count < 0 then
        if count = System.Int32.MinValue then invalidArg "count" "Shift count out of range."
        else shiftLeft x (-count)
    else
        let s = sign x
        let q, dropped = shiftRightMag x.Limbs count
        if s > 0 then fromMag 1 q
        else
            let mag = if dropped then addMag q [| 1u |] else q
            fromMag -1 mag

let private toTwosComplement (x: BigInt) (len: int) : uint32[] * uint32 =
    let s = sign x
    let res = Array.zeroCreate<uint32> len
    if s >= 0 then
        for i = 0 to len - 1 do
            res.[i] <- limbAt x.Limbs i
        res, 0u
    else
        let magMinus1 = subMag x.Limbs [| 1u |]
        for i = 0 to len - 1 do
            res.[i] <- ~~~(limbAt magMinus1 i)
        res, 0xFFFFFFFFu

let private fromTwosComplement (limbs: uint32[]) (signExt: uint32) : BigInt =
    if signExt = 0u then
        fromMag 1 limbs
    else
        let inv = Array.zeroCreate<uint32> limbs.Length
        for i = 0 to limbs.Length - 1 do
            inv.[i] <- ~~~limbs.[i]
        fromMag -1 (addMag inv [| 1u |])

let private applyBitwise (op: uint32 -> uint32 -> uint32) (a: BigInt) (b: BigInt) : BigInt =
    let lenA = effectiveLen a.Limbs
    let lenB = effectiveLen b.Limbs
    let len = if lenA > lenB then lenA else lenB
    let ta, extA = toTwosComplement a len
    let tb, extB = toTwosComplement b len
    let res = Array.zeroCreate<uint32> len
    for i = 0 to len - 1 do
        res.[i] <- op ta.[i] tb.[i]
    fromTwosComplement res (op extA extB)

let bitAnd (a: BigInt) (b: BigInt) : BigInt =
    applyBitwise (fun x y -> x &&& y) a b

let bitOr (a: BigInt) (b: BigInt) : BigInt =
    applyBitwise (fun x y -> x ||| y) a b

let bitXor (a: BigInt) (b: BigInt) : BigInt =
    applyBitwise (fun x y -> x ^^^ y) a b

let bitNot (x: BigInt) : BigInt =
    negate (add x one)

let private digitChars = "0123456789abcdefghijklmnopqrstuvwxyz"

let private radixChunk (radix: int) : uint32 * int =
    let r = uint64 radix
    let mutable chunkBase = r
    let mutable chunkDigits = 1
    while chunkBase * r <= maxUInt32AsUInt64 do
        chunkBase <- chunkBase * r
        chunkDigits <- chunkDigits + 1
    uint32 chunkBase, chunkDigits

let toStringRadix (radix: int) (x: BigInt) : string =
    if radix < 2 || radix > 36 then invalidArg "radix" "Radix must be between 2 and 36."
    let s = sign x
    if s = 0 then "0"
    else
        let chunkBase, chunkDigits = radixChunk radix
        let r = uint32 radix
        let rev = ResizeArray<char>()
        let mutable cur = normalizeMag x.Limbs
        while cur.Length > 0 do
            let q, rem = divRemSingle cur chunkBase
            let mutable v = rem
            let isLast = q.Length = 0
            if isLast then
                while v > 0u do
                    rev.Add(digitChars.[int (v % r)])
                    v <- v / r
            else
                for _ = 1 to chunkDigits do
                    rev.Add(digitChars.[int (v % r)])
                    v <- v / r
            cur <- q
        if s < 0 then rev.Add('-')
        let out = Array.zeroCreate<char> rev.Count
        for i = 0 to rev.Count - 1 do
            out.[i] <- rev.[rev.Count - 1 - i]
        System.String(out)

let toString (x: BigInt) : string =
    toStringRadix 10 x

let private digitValue (c: char) (radix: int) : int =
    let d =
        if c >= '0' && c <= '9' then int c - int '0'
        elif c >= 'a' && c <= 'z' then int c - int 'a' + 10
        elif c >= 'A' && c <= 'Z' then int c - int 'A' + 10
        else -1
    if d >= 0 && d < radix then d else -1

let private mulAddSingle (a: uint32[]) (m: uint32) (addVal: uint32) : uint32[] =
    let len = effectiveLen a
    if len = 0 then
        if addVal = 0u then [||] else [| addVal |]
    else
        let res = Array.zeroCreate<uint32> (len + 1)
        let mul64 = uint64 m
        let mutable carry = uint64 addVal
        for i = 0 to len - 1 do
            let prod = uint64 a.[i] * mul64 + carry
            res.[i] <- uint32 prod
            carry <- prod >>> 32
        res.[len] <- uint32 carry
        normalizeMag res

let tryParseRadix (radix: int) (text: string) : BigInt option =
    if radix < 2 || radix > 36 then invalidArg "radix" "Radix must be between 2 and 36."
    if isNull text || text.Length = 0 then None
    else
        let mutable idx = 0
        let mutable neg = false
        if text.[0] = '+' then
            idx <- 1
        elif text.[0] = '-' then
            neg <- true
            idx <- 1
        if idx >= text.Length then None
        else
            let _, chunkDigits = radixChunk radix
            let r = uint32 radix
            let mutable acc = [||]
            let mutable valid = true
            while valid && idx < text.Length do
                let mutable chunkVal = 0u
                let mutable chunkMul = 1u
                let mutable taken = 0
                while valid && taken < chunkDigits && idx < text.Length do
                    let d = digitValue text.[idx] radix
                    if d < 0 then
                        valid <- false
                    else
                        chunkVal <- chunkVal * r + uint32 d
                        chunkMul <- chunkMul * r
                        taken <- taken + 1
                        idx <- idx + 1
                if valid then
                    acc <- mulAddSingle acc chunkMul chunkVal
            if valid then Some (fromMag (if neg then -1 else 1) acc)
            else None
