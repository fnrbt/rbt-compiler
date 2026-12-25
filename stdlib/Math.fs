/// IEEE-754 / ECMA-262 binary64 math for freestanding and shared-library targets.
/// Pure F#, zero managed-heap allocations, zero external libm calls.
/// All exported routines carry `[<NoAlloc>]` and `[<NoAllocSysV>]` so non-rbtc
/// callers (e.g. the browser VM or ring-3 C/POSIX loaders) can map the immutable
/// RX pages of `Rbt.Stdlib.rbo` and bind them directly via System V AMD64 FP ABI.
module Rbt.Stdlib.Math

open System

type internal NoAllocAttribute() =
    inherit Attribute()

[<AttributeUsage(AttributeTargets.Method, AllowMultiple = false)>]
type internal NoAllocSysVAttribute(name: string) =
    inherit Attribute()
    member _.Name = name

[<Literal>]
let private pi = 3.14159265358979323846
[<Literal>]
let private halfPi = 1.57079632679489661923
[<Literal>]
let private quarterPi = 0.78539816339744830962
[<Literal>]
let private invHalfPi = 0.63661977236758134308
[<Literal>]
let private halfPi1 = 1.5707963267341256
[<Literal>]
let private halfPi2 = 6.077100506303966e-11
[<Literal>]
let private halfPi3 = 2.0222662487959506e-21
[<Literal>]
let private ln2 = 0.69314718055994530942
[<Literal>]
let private ln2Hi = 0.69314718036912381649
[<Literal>]
let private ln2Lo = 1.90821492927058770002e-10
[<Literal>]
let private invLn2 = 1.44269504088896340736
[<Literal>]
let private invLn10 = 0.43429448190325182765
[<Literal>]
let private sqrtHalf = 0.70710678118654752440
[<Literal>]
let private sqrt2 = 1.41421356237309504880
[<Literal>]
let private two52 = 4503599627370496.0
[<Literal>]
let private two54 = 18014398509481984.0
[<Literal>]
let private twoNeg54 = 5.55111512312578270212e-17
[<Literal>]
let private expMax = 709.782712893383973096
[<Literal>]
let private expMin = -745.133219101941207624
[<Literal>]
let private signMask = 0x8000000000000000L
[<Literal>]
let private magMask = 0x7FFFFFFFFFFFFFFFL
[<Literal>]
let private expMask = 0x7FF0000000000000L
[<Literal>]
let private mantMask = 0x000FFFFFFFFFFFFFL
[<Literal>]
let private biasOne = 0x3FF0000000000000L

[<NoAlloc>]
let private d2b (x: float) : int64 = BitConverter.DoubleToInt64Bits x

[<NoAlloc>]
let private b2d (b: int64) : float = BitConverter.Int64BitsToDouble b

[<NoAlloc>]
let private isNegZero (x: float) : bool = d2b x = signMask

[<NoAlloc>]
let private isNegative (x: float) : bool = (d2b x &&& signMask) <> 0L

[<NoAlloc>]
let private isNaN (x: float) : bool = (d2b x &&& magMask) > expMask

[<NoAlloc>]
let private isInf (x: float) : bool = (d2b x &&& magMask) = expMask

[<NoAlloc>]
let private isFinite (x: float) : bool = (d2b x &&& magMask) < expMask

[<NoAlloc>]
let private nan () : float = b2d 0x7FF8000000000000L

[<NoAlloc>]
let private posInf () : float = b2d 0x7FF0000000000000L

[<NoAlloc>]
let private negInf () : float = b2d 0xFFF0000000000000L

[<NoAlloc>]
let private copySign (mag: float) (signSrc: float) : float =
    b2d ((d2b mag &&& magMask) ||| (d2b signSrc &&& signMask))

/// Multiply `x` by `2^k` in O(1) using IEEE-754 bit manipulation.
/// Handles overflow, underflow, and subnormals cleanly.
[<NoAlloc>]
let private ldexp (x: float) (k: int) : float =
    let bits = d2b x
    let mag = bits &&& magMask
    if mag = 0L || mag >= expMask then x
    else
        let sign = bits &&& signMask
        let mutable m = x
        let mutable exp = int (mag >>> 52)
        if exp = 0 then
            m <- m * two54
            exp <- int ((d2b m &&& magMask) >>> 52) - 54
        let newExp = exp + k
        if newExp > 2046 then
            if sign <> 0L then negInf () else posInf ()
        elif newExp > 0 then
            b2d (sign ||| (int64 newExp <<< 52) ||| (d2b m &&& mantMask))
        elif newExp <= -54 then
            if sign <> 0L then -0.0 else 0.0
        else
            let shifted = newExp + 54
            let scaled = b2d (sign ||| (int64 shifted <<< 52) ||| (d2b m &&& mantMask))
            scaled * twoNeg54

/// Extract base-2 exponent `e` such that `x = m * 2^e` with `m in [sqrt(0.5), sqrt(2)]`, for finite `x > 0`.
[<NoAlloc>]
let private frexpExp (x: float) : int =
    let mutable m = x
    let mutable bits = d2b m
    let mutable e = int ((bits &&& expMask) >>> 52) - 1023
    if e = -1023 then
        m <- m * two54
        bits <- d2b m
        e <- int ((bits &&& expMask) >>> 52) - 1023 - 54
    let norm = b2d (biasOne ||| (bits &&& mantMask))
    if norm > sqrt2 then e + 1 else e

/// Extract normalized mantissa `m in [sqrt(0.5), sqrt(2)]` such that `x = m * 2^e`, for finite `x > 0`.
[<NoAlloc>]
let private frexpMant (x: float) : float =
    let mutable m = x
    let mutable bits = d2b m
    let e = int ((bits &&& expMask) >>> 52) - 1023
    if e = -1023 then
        m <- m * two54
        bits <- d2b m
    let norm = b2d (biasOne ||| (bits &&& mantMask))
    if norm > sqrt2 then norm * 0.5 else norm

// ---------------------------------------------------------------------------
// Trigonometric functions (zero heap arrays: Payne-Hanek digits as pure match)
// ---------------------------------------------------------------------------

[<NoAlloc>]
let private sineKernel (x: float) : float =
    let z = x * x
    let p = 1.0 / 6227020800.0 + z * (-1.0 / 1307674368000.0 + z / 355687428096000.0)
    let q = 1.0 / 362880.0 + z * (-1.0 / 39916800.0 + z * p)
    let r = 1.0 / 120.0 + z * (-1.0 / 5040.0 + z * q)
    x + x * z * (-1.0 / 6.0 + z * r)

[<NoAlloc>]
let private cosineKernel (x: float) : float =
    let z = x * x
    let p = 1.0 / 479001600.0 + z * (-1.0 / 87178291200.0 + z / 20922789888000.0)
    let q = 1.0 / 40320.0 + z * (-1.0 / 3628800.0 + z * p)
    let r = 1.0 / 24.0 + z * (-1.0 / 720.0 + z * q)
    1.0 + z * (-0.5 + z * r)

[<NoAlloc>]
let private quadrant (n: int) (x: float) : float =
    match n &&& 3 with
    | 0 -> sineKernel x
    | 1 -> cosineKernel x
    | 2 -> -sineKernel x
    | _ -> -cosineKernel x

// Fractional digits of 2/pi in base 2^24 (1-indexed). Pure match => zero .data/heap.
[<NoAlloc>]
let private twoOverPiDigit (i: int) : int64 =
    match i with
    | 1 -> 0xA2F983L | 2 -> 0x6E4E44L | 3 -> 0x1529FCL | 4 -> 0x2757D1L | 5 -> 0xF534DDL | 6 -> 0xC0DB62L
    | 7 -> 0x95993CL | 8 -> 0x439041L | 9 -> 0xFE5163L | 10 -> 0xABDEBBL | 11 -> 0xC561B7L | 12 -> 0x246E3AL
    | 13 -> 0x424DD2L | 14 -> 0xE00649L | 15 -> 0x2EEA09L | 16 -> 0xD1921CL | 17 -> 0xFE1DEBL | 18 -> 0x1CB129L
    | 19 -> 0xA73EE8L | 20 -> 0x8235F5L | 21 -> 0x2EBB44L | 22 -> 0x84E99CL | 23 -> 0x7026B4L | 24 -> 0x5F7E41L
    | 25 -> 0x3991D6L | 26 -> 0x398353L | 27 -> 0x39F49CL | 28 -> 0x845F8BL | 29 -> 0xBDF928L | 30 -> 0x3B1FF8L
    | 31 -> 0x97FFDEL | 32 -> 0x05980FL | 33 -> 0xEF2F11L | 34 -> 0x8B5A0AL | 35 -> 0x6D1F6DL | 36 -> 0x367ECFL
    | 37 -> 0x27CB09L | 38 -> 0xB74F46L | 39 -> 0x3F669EL | 40 -> 0x5FEA2DL | 41 -> 0x7527BAL | 42 -> 0xC7EBE5L
    | 43 -> 0xF17B3DL | 44 -> 0x0739F7L | 45 -> 0x8A5292L | 46 -> 0xEA6BFBL | 47 -> 0x5FB11FL | 48 -> 0x8D5D08L
    | _ -> 0L

[<NoAlloc>]
let private largeAngle (phase: int) (x: float) : float =
    let radix = 16777216.0
    let bits = d2b x
    let exp = int ((bits &&& expMask) >>> 52) - 1023
    // Split x * 2^(-24*k) into base-2^24 digits in O(1).
    let k = exp / 24
    let mutable m = ldexp x (-24 * k)
    let a = int64 m
    m <- (m - float a) * radix
    let b = int64 m
    m <- (m - float b) * radix
    let c = int64 m
    let d = int64 ((m - float c) * radix)
    let mutable carry = 0L
    let mutable fraction = 0.0
    for j = 6 downto 0 do
        let i = k + j
        let v =
            carry
            + a * twoOverPiDigit i
            + b * twoOverPiDigit (i - 1)
            + c * twoOverPiDigit (i - 2)
            + d * twoOverPiDigit (i - 3)
        if j = 0 then
            carry <- v
        else
            let part = v &&& 0xFFFFFFL
            let high = j = 1 && part >= 0x800000L
            carry <- (v >>> 24) + (if high then 1L else 0L)
            fraction <- ((if high then float part - radix else float part) + fraction) / radix
    quadrant (phase + int (carry &&& 3L)) (fraction * halfPi)

[<NoAlloc>]
let private wave (phase: int) (x: float) : float =
    if x <= quarterPi then quadrant phase x
    elif x < 262144.0 then
        let n = round (x * invHalfPi)
        let r = (x - n * halfPi1) - n * halfPi2
        quadrant (phase + int n) (r - n * halfPi3)
    elif isFinite x then largeAngle phase x
    else nan ()

[<NoAlloc; NoAllocSysV("sin")>]
let sin (x: float) : float =
    if x = 0.0 then x
    elif isNegative x then -wave 0 (-x)
    else wave 0 x

[<NoAlloc; NoAllocSysV("cos")>]
let cos (x: float) : float =
    if not (isFinite x) then nan ()
    else wave 1 (abs x)

[<NoAlloc; NoAllocSysV("tan")>]
let tan (x: float) : float =
    if x = 0.0 then x
    elif not (isFinite x) then nan ()
    else
        let ax = abs x
        let res =
            if ax <= quarterPi then
                sineKernel ax / cosineKernel ax
            elif ax < 262144.0 then
                let n = round (ax * invHalfPi)
                let r = ((ax - n * halfPi1) - n * halfPi2) - n * halfPi3
                let q = int n
                quadrant q r / quadrant (q + 1) r
            else
                largeAngle 0 ax / largeAngle 1 ax
        if isNegative x then -res else res

// ---------------------------------------------------------------------------
// Inverse trigonometric functions
// ---------------------------------------------------------------------------

[<NoAlloc>]
let private atanUnit (t: float) : float =
    let shift = if t > 0.6681786379192989 then 2 elif t > 0.198912367379658 then 1 else 0
    let k = if shift = 2 then 1.0 elif shift = 1 then 0.41421356237309505 else 0.0
    let x = (t - k) / (1.0 + t * k)
    let z = x * x
    let p = 1.0 / 17.0 + z * (-1.0 / 19.0 + z / 21.0)
    let q = 1.0 / 13.0 + z * (-1.0 / 15.0 + z * p)
    let r = 1.0 / 9.0 + z * (-1.0 / 11.0 + z * q)
    let s = 1.0 / 5.0 + z * (-1.0 / 7.0 + z * r)
    float shift * (quarterPi * 0.5) + (x + x * z * (-1.0 / 3.0 + z * s))

[<NoAlloc; NoAllocSysV("atan2")>]
let atan2 (y: float) (x: float) : float =
    if isNaN x || isNaN y then nan ()
    else
        let a = abs y
        let b = abs x
        let theta =
            if isInf a && isInf b then quarterPi
            elif isInf a then halfPi
            elif isInf b then 0.0
            elif a = 0.0 then 0.0
            elif a = b then quarterPi
            elif a > b then halfPi - atanUnit (b / a)
            else atanUnit (a / b)
        let angle = if isNegative x then pi - theta else theta
        if isNegative y then -angle else angle

[<NoAlloc; NoAllocSysV("atan")>]
let atan (x: float) : float =
    if isNaN x then nan ()
    elif x = 0.0 then x
    elif isInf x then copySign halfPi x
    else
        let ax = abs x
        let res = if ax > 1.0 then halfPi - atanUnit (1.0 / ax) else atanUnit ax
        if isNegative x then -res else res

[<NoAlloc; NoAllocSysV("asin")>]
let asin (x: float) : float =
    if isNaN x || x < -1.0 || x > 1.0 then nan ()
    elif x = 0.0 then x
    elif x = 1.0 then halfPi
    elif x = -1.0 then -halfPi
    else atan2 x (sqrt ((1.0 - x) * (1.0 + x)))

[<NoAlloc; NoAllocSysV("acos")>]
let acos (x: float) : float =
    if isNaN x || x < -1.0 || x > 1.0 then nan ()
    elif x = 1.0 then 0.0
    elif x = -1.0 then pi
    else atan2 (sqrt ((1.0 - x) * (1.0 + x))) x

// ---------------------------------------------------------------------------
// Exponential and logarithmic functions
// ---------------------------------------------------------------------------

// exp(r) - 1 for |r| <= ln(2)/2 without cancellation.
[<NoAlloc>]
let private expm1Poly (r: float) : float =
    let mutable p = 1.0 / 6227020800.0
    p <- 1.0 / 479001600.0 + r * p
    p <- 1.0 / 39916800.0 + r * p
    p <- 1.0 / 3628800.0 + r * p
    p <- 1.0 / 362880.0 + r * p
    p <- 1.0 / 40320.0 + r * p
    p <- 1.0 / 5040.0 + r * p
    p <- 1.0 / 720.0 + r * p
    p <- 1.0 / 120.0 + r * p
    p <- 1.0 / 24.0 + r * p
    p <- 1.0 / 6.0 + r * p
    p <- 0.5 + r * p
    r + r * r * p

[<NoAlloc; NoAllocSysV("exp")>]
let exp (x: float) : float =
    if isNaN x then nan ()
    elif x = 0.0 then 1.0
    elif x >= expMax then posInf ()
    elif x <= expMin then 0.0
    else
        let n = round (x * invLn2)
        let r = (x - n * ln2Hi) - n * ln2Lo
        ldexp (1.0 + expm1Poly r) (int n)

[<NoAlloc; NoAllocSysV("expm1")>]
let expm1 (x: float) : float =
    if isNaN x || x = 0.0 then x
    elif x >= expMax then posInf ()
    elif x < -37.0 then -1.0
    elif abs x <= ln2 * 0.5 then expm1Poly x
    else
        let n = round (x * invLn2)
        let r = (x - n * ln2Hi) - n * ln2Lo
        let e = expm1Poly r
        let k = int n
        if k > 52 then ldexp (1.0 + e) k - 1.0
        elif k > 0 then ldexp (e + (1.0 - ldexp 1.0 (-k))) k
        elif k < -53 then -1.0
        else ldexp (1.0 + e) k - 1.0

// log(norm) for norm in [sqrt(0.5), sqrt(2)], using 2 * atanh((norm-1)/(norm+1)).
[<NoAlloc>]
let private logKernel (norm: float) : float =
    let t = (norm - 1.0) / (norm + 1.0)
    let z = t * t
    let mutable p = 1.0 / 23.0
    p <- 1.0 / 21.0 + z * p
    p <- 1.0 / 19.0 + z * p
    p <- 1.0 / 17.0 + z * p
    p <- 1.0 / 15.0 + z * p
    p <- 1.0 / 13.0 + z * p
    p <- 1.0 / 11.0 + z * p
    p <- 1.0 / 9.0 + z * p
    p <- 1.0 / 7.0 + z * p
    p <- 1.0 / 5.0 + z * p
    p <- 1.0 / 3.0 + z * p
    p <- 1.0 + z * p
    2.0 * t * p

[<NoAlloc; NoAllocSysV("log")>]
let log (x: float) : float =
    if isNaN x || x < 0.0 then nan ()
    elif x = 0.0 then negInf ()
    elif isInf x then posInf ()
    elif x = 1.0 then 0.0
    else
        let m = frexpMant x
        let ef = float (frexpExp x)
        ef * ln2Hi + (ef * ln2Lo + logKernel m)

[<NoAlloc; NoAllocSysV("log1p")>]
let log1p (x: float) : float =
    if isNaN x || x < -1.0 then nan ()
    elif x = -1.0 then negInf ()
    elif x = 0.0 then x
    elif isInf x then posInf ()
    elif x >= -0.29 && x <= 0.41 then
        let t = x / (2.0 + x)
        let z = t * t
        let mutable p = 1.0 / 23.0
        p <- 1.0 / 21.0 + z * p
        p <- 1.0 / 19.0 + z * p
        p <- 1.0 / 17.0 + z * p
        p <- 1.0 / 15.0 + z * p
        p <- 1.0 / 13.0 + z * p
        p <- 1.0 / 11.0 + z * p
        p <- 1.0 / 9.0 + z * p
        p <- 1.0 / 7.0 + z * p
        p <- 1.0 / 5.0 + z * p
        p <- 1.0 / 3.0 + z * p
        p <- 1.0 + z * p
        2.0 * t * p
    else
        let u = 1.0 + x
        let c = if x > 1.0 then x - (u - 1.0) else 1.0 - (u - x)
        log u + c / u

[<NoAlloc; NoAllocSysV("log2")>]
let log2 (x: float) : float =
    if isNaN x || x < 0.0 then nan ()
    elif x = 0.0 then negInf ()
    elif isInf x then posInf ()
    elif x = 1.0 then 0.0
    else
        let m = frexpMant x
        let e = frexpExp x
        float e + logKernel m * invLn2

[<NoAlloc; NoAllocSysV("log10")>]
let log10 (x: float) : float =
    if isNaN x || x < 0.0 then nan ()
    elif x = 0.0 then negInf ()
    elif isInf x then posInf ()
    elif x = 1.0 then 0.0
    else log x * invLn10

[<NoAlloc>]
let private exp2 (x: float) : float =
    if isNaN x then nan ()
    elif x >= 1024.0 then posInf ()
    elif x <= -1075.0 then 0.0
    elif x = 0.0 then 1.0
    else
        let n = round x
        let r = (x - n) * ln2
        ldexp (1.0 + expm1Poly r) (int n)

[<NoAlloc>]
let private isFiniteInt (y: float) : bool =
    if not (isFinite y) then false
    else
        let ay = abs y
        ay >= two52 || float (int64 y) = y

[<NoAlloc>]
let private isOddInt (y: float) : bool =
    let ay = abs y
    ay < two52 && float (int64 y) = y && (int64 y &&& 1L) <> 0L

[<NoAlloc; NoAllocSysV("pow")>]
let pow (x: float) (y: float) : float =
    if isNaN y then nan ()
    elif y = 0.0 then 1.0
    elif isNaN x then nan ()
    elif isInf y then
        let ax = abs x
        if ax = 1.0 then nan ()
        elif (ax > 1.0 && y > 0.0) || (ax < 1.0 && y < 0.0) then posInf ()
        else 0.0
    elif isInf x then
        if x > 0.0 then (if y > 0.0 then posInf () else 0.0)
        else
            let odd = isOddInt y
            if y > 0.0 then (if odd then negInf () else posInf ())
            else (if odd then -0.0 else 0.0)
    elif x = 0.0 then
        let negZ = isNegZero x
        let odd = isOddInt y
        if y > 0.0 then (if negZ && odd then -0.0 else 0.0)
        else (if negZ && odd then negInf () else posInf ())
    elif x < 0.0 then
        if not (isFiniteInt y) then nan ()
        else
            let odd = isOddInt y
            let mag =
                if y = 1.0 then -x
                elif y = 2.0 then x * x
                elif y = -1.0 then -1.0 / x
                else exp2 (y * log2 (-x))
            if odd then -mag else mag
    else
        if x = 1.0 || y = 0.0 then 1.0
        elif y = 1.0 then x
        elif y = 2.0 then x * x
        elif y = -1.0 then 1.0 / x
        elif y = 0.5 then sqrt x
        else exp2 (y * log2 x)

// ---------------------------------------------------------------------------
// Hyperbolic and inverse hyperbolic functions
// ---------------------------------------------------------------------------

[<NoAlloc; NoAllocSysV("sinh")>]
let sinh (x: float) : float =
    if isNaN x || x = 0.0 || isInf x then x
    else
        let ax = abs x
        let mag =
            if ax < 1.0 then
                let t = expm1 ax
                if t = 0.0 then ax
                else 0.5 * (t + t / (t + 1.0))
            elif ax < 22.0 then
                let e = exp ax
                0.5 * (e - 1.0 / e)
            elif ax < expMax then
                0.5 * exp ax
            else
                let h = exp (0.5 * ax)
                (0.5 * h) * h
        if isNegative x then -mag else mag

[<NoAlloc; NoAllocSysV("cosh")>]
let cosh (x: float) : float =
    if isNaN x then nan ()
    elif isInf x then posInf ()
    elif x = 0.0 then 1.0
    else
        let ax = abs x
        if ax < 22.0 then
            let e = exp ax
            0.5 * (e + 1.0 / e)
        elif ax < expMax then
            0.5 * exp ax
        else
            let h = exp (0.5 * ax)
            (0.5 * h) * h

[<NoAlloc; NoAllocSysV("tanh")>]
let tanh (x: float) : float =
    if isNaN x || x = 0.0 then x
    elif x >= 22.0 then 1.0
    elif x <= -22.0 then -1.0
    else
        let ax = abs x
        let t = expm1 (2.0 * ax)
        let mag = t / (t + 2.0)
        if isNegative x then -mag else mag

[<NoAlloc; NoAllocSysV("asinh")>]
let asinh (x: float) : float =
    if isNaN x || x = 0.0 || isInf x then x
    else
        let ax = abs x
        let mag =
            if ax < 1e-8 then ax
            elif ax > 1e8 then log ax + ln2
            elif ax > 2.0 then log (2.0 * ax + 1.0 / (ax + sqrt (ax * ax + 1.0)))
            else
                let z = ax * ax
                log1p (ax + z / (1.0 + sqrt (1.0 + z)))
        if isNegative x then -mag else mag

[<NoAlloc; NoAllocSysV("acosh")>]
let acosh (x: float) : float =
    if isNaN x || x < 1.0 then nan ()
    elif isInf x then posInf ()
    elif x = 1.0 then 0.0
    elif x > 1e8 then log x + ln2
    elif x > 2.0 then log (2.0 * x - 1.0 / (x + sqrt (x * x - 1.0)))
    else
        let t = x - 1.0
        log1p (t + sqrt (2.0 * t + t * t))

[<NoAlloc; NoAllocSysV("atanh")>]
let atanh (x: float) : float =
    if isNaN x || x < -1.0 || x > 1.0 then nan ()
    elif x = 0.0 then x
    elif x = 1.0 then posInf ()
    elif x = -1.0 then negInf ()
    else
        let ax = abs x
        let mag = 0.5 * log1p (2.0 * ax / (1.0 - ax))
        if isNegative x then -mag else mag

// ---------------------------------------------------------------------------
// Roots, norms, rounding, and remainder
// ---------------------------------------------------------------------------

[<NoAlloc; NoAllocSysV("hypot")>]
let hypot (x: float) (y: float) : float =
    let ax = abs x
    let ay = abs y
    if isInf ax || isInf ay then posInf ()
    elif isNaN ax || isNaN ay then nan ()
    else
        let hi = if ax >= ay then ax else ay
        let lo = if ax >= ay then ay else ax
        if hi = 0.0 then 0.0
        else
            let r = lo / hi
            hi * sqrt (1.0 + r * r)

[<NoAlloc; NoAllocSysV("cbrt")>]
let cbrt (x: float) : float =
    if isNaN x || isInf x || x = 0.0 then x
    else
        let neg = isNegative x
        let mutable a = abs x
        // Normalize subnormals before exponent division so initial guess is exact.
        let scale =
            if a < 2.2250738585072014e-308 then
                a <- a * 18014398509481984.0 // 2^54
                -18 // divide by 3
            else 0
        let bits = d2b a
        // Bit-hack initial guess accurate to ~5 bits, then 4 Newton steps -> 53 bits.
        let e3 = (int ((bits >>> 52) - 1023L) + 1023 * 3) / 3 - 1023 + 1023
        let rem = (int ((bits >>> 52) - 1023L) + 3069) % 3
        let mant = bits &&& mantMask
        let guessBits = (int64 e3 <<< 52) ||| (mant / 3L)
        let mutable g = b2d guessBits
        if rem = 1 then g <- g * 1.2599210498948732
        elif rem = 2 then g <- g * 1.5874010519681994
        // 4 Newton-Raphson iterations: g <- (2*g + a/(g*g)) / 3
        g <- (2.0 * g + a / (g * g)) / 3.0
        g <- (2.0 * g + a / (g * g)) / 3.0
        g <- (2.0 * g + a / (g * g)) / 3.0
        g <- (2.0 * g + a / (g * g)) / 3.0
        let res = if scale <> 0 then ldexp g scale else g
        if neg then -res else res

[<NoAlloc; NoAllocSysV("sqrt")>]
let sqrt (x: float) : float = Operators.sqrt x

[<NoAlloc; NoAllocSysV("floor")>]
let floor (x: float) : float = Operators.floor x

[<NoAlloc; NoAllocSysV("ceil")>]
let ceil (x: float) : float = Operators.ceil x

[<NoAlloc; NoAllocSysV("round")>]
let round (x: float) : float = Operators.round x

[<NoAlloc; NoAllocSysV("fmod")>]
let fmod (x: float) (y: float) : float =
    if isNaN x || isNaN y || isInf x || y = 0.0 then nan ()
    elif isInf y || x = 0.0 then x
    else
        let neg = isNegative x
        let mutable a = abs x
        let b = abs y
        if a < b then x
        elif a = b then (if neg then -0.0 else 0.0)
        else
            let expOf (v: float) =
                let bits = d2b v
                let e = int ((bits &&& expMask) >>> 52)
                if e = 0 then
                    let s = v * two54
                    int ((d2b s &&& expMask) >>> 52) - 54
                else e
            let mutable ea = expOf a
            let eb = expOf b
            while ea > eb && a >= b do
                let d = ldexp b (ea - eb)
                if a >= d then a <- a - d
                else
                    let d2 = ldexp b (ea - eb - 1)
                    if a >= d2 then a <- a - d2
                if a > 0.0 then ea <- expOf a
                else ea <- -10000
            if a >= b then a <- a - b
            if neg then -a else a
