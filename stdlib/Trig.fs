/// Binary64 math for freestanding targets, using only arithmetic, rounding
/// and square root. Angles are in radians.
module Rbt.Stdlib.Trig

let private pi = 3.14159265358979323846
let private halfPi = 1.57079632679489661923
let private quarterPi = 0.78539816339744830962

// Taylor series on [-pi/4, pi/4]. The first omitted terms are below 3e-18.
let private sine x =
    let z = x * x
    let p = 1.0 / 6227020800.0 + z * (-1.0 / 1307674368000.0 + z / 355687428096000.0)
    let q = 1.0 / 362880.0 + z * (-1.0 / 39916800.0 + z * p)
    let r = 1.0 / 120.0 + z * (-1.0 / 5040.0 + z * q)
    x + x * z * (-1.0 / 6.0 + z * r)

let private cosine x =
    let z = x * x
    let p = 1.0 / 479001600.0 + z * (-1.0 / 87178291200.0 + z / 20922789888000.0)
    let q = 1.0 / 40320.0 + z * (-1.0 / 3628800.0 + z * p)
    let r = 1.0 / 24.0 + z * (-1.0 / 720.0 + z * q)
    1.0 + z * (-0.5 + z * r)

let private quadrant n x =
    match n &&& 3 with
    | 0 -> sine x
    | 1 -> cosine x
    | 2 -> -sine x
    | _ -> -cosine x

// Fractional digits of 2/pi in base 2^24. Even for the largest finite
// binary64 exponent this leaves six digits for the fractional product.
let private twoOverPi =
    [| 0L
       0xA2F983L; 0x6E4E44L; 0x1529FCL; 0x2757D1L; 0xF534DDL; 0xC0DB62L
       0x95993CL; 0x439041L; 0xFE5163L; 0xABDEBBL; 0xC561B7L; 0x246E3AL
       0x424DD2L; 0xE00649L; 0x2EEA09L; 0xD1921CL; 0xFE1DEBL; 0x1CB129L
       0xA73EE8L; 0x8235F5L; 0x2EBB44L; 0x84E99CL; 0x7026B4L; 0x5F7E41L
       0x3991D6L; 0x398353L; 0x39F49CL; 0x845F8BL; 0xBDF928L; 0x3B1FF8L
       0x97FFDEL; 0x05980FL; 0xEF2F11L; 0x8B5A0AL; 0x6D1F6DL; 0x367ECFL
       0x27CB09L; 0xB74F46L; 0x3F669EL; 0x5FEA2DL; 0x7527BAL; 0xC7EBE5L
       0xF17B3DL; 0x0739F7L; 0x8A5292L; 0xEA6BFBL; 0x5FB11FL; 0x8D5D08L |]

let private digit i = if i < 1 then 0L else twoOverPi.[i]

// Multiply just the digits of x * 2/pi needed for the quadrant and the
// signed fractional turn. Integer digits above the units are multiples of 4.
let private largeAngle phase x =
    let radix = 16777216.0
    let mutable m = x
    let mutable k = 0
    while m >= radix do
        m <- m / radix
        k <- k + 1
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
        let v = carry + a * digit i + b * digit (i - 1) + c * digit (i - 2) + d * digit (i - 3)
        if j = 0 then carry <- v
        else
            let part = v &&& 0xFFFFFFL
            let high = j = 1 && part >= 0x800000L
            carry <- (v >>> 24) + (if high then 1L else 0L)
            fraction <- ((if high then float part - radix else float part) + fraction) / radix
    quadrant (phase + int (carry &&& 3L)) (fraction * halfPi)

let private wave phase x =
    if x <= quarterPi then quadrant phase x
    elif x < 262144.0 then
        // Split pi/2 so the leading product is exact and near-axis angles
        // retain their small residual even after subtracting many turns.
        let n = round (x * 0.63661977236758134308)
        let r = (x - n * 1.5707963267341256) - n * 6.077100506303966e-11
        quadrant (phase + int n) (r - n * 2.0222662487959506e-21)
    elif x < System.Double.PositiveInfinity then largeAngle phase x
    else System.Double.NaN

let sin (x: float) =
    if x = 0.0 then x
    elif x < 0.0 then -wave 0 (-x)
    else wave 0 x

let cos (x: float) = wave 1 (abs x)

// atan on [0,1], reduced by the nearest multiple of pi/8. The series
// argument is bounded by tan(pi/16), including at the interval endpoints.
let private atanUnit t =
    let shift = if t > 0.6681786379192989 then 2 elif t > 0.198912367379658 then 1 else 0
    let k = if shift = 2 then 1.0 elif shift = 1 then 0.41421356237309505 else 0.0
    let x = (t - k) / (1.0 + t * k)
    let z = x * x
    let p = 1.0 / 17.0 + z * (-1.0 / 19.0 + z / 21.0)
    let q = 1.0 / 13.0 + z * (-1.0 / 15.0 + z * p)
    let r = 1.0 / 9.0 + z * (-1.0 / 11.0 + z * q)
    let s = 1.0 / 5.0 + z * (-1.0 / 7.0 + z * r)
    float shift * (quarterPi / 2.0) + (x + x * z * (-1.0 / 3.0 + z * s))

let private negative x = x < 0.0 || (x = 0.0 && 1.0 / x < 0.0)

let atan2 (y: float) (x: float) =
    if System.Double.IsNaN x || System.Double.IsNaN y then System.Double.NaN
    else
        let a = abs y
        let b = abs x
        let theta =
            if a = 0.0 then 0.0
            elif a = b then quarterPi
            elif a > b then halfPi - atanUnit (b / a)
            else atanUnit (a / b)
        let angle = if negative x then pi - theta else theta
        if negative y then -angle else angle

let acos (x: float) = atan2 (sqrt ((1.0 - x) * (1.0 + x))) x

// log2(m) = 2 atanh((m-1)/(m+1)) / ln(2). Normalizing m around 1 keeps
// the series argument below 0.172, and avoids cancellation near x = 1.
let private log2Positive x =
    let mutable m = x
    let mutable e = 0
    while m < 5.421010862427522e-20 do
        m <- m * 18446744073709551616.0
        e <- e - 64
    while m >= 18446744073709551616.0 do
        m <- m * 5.421010862427522e-20
        e <- e + 64
    while m < 0.7071067811865476 do
        m <- m * 2.0
        e <- e - 1
    while m > 1.4142135623730951 do
        m <- m * 0.5
        e <- e + 1
    let t = (m - 1.0) / (m + 1.0)
    let z = t * t
    let mutable p = 1.0 / 21.0
    for i = 9 downto 0 do
        p <- 1.0 / float (2 * i + 1) + z * p
    float e + t * p * 2.88539008177792681472

let private exp2 x =
    if x >= 1024.0 then System.Double.PositiveInfinity
    elif x <= -1075.0 then 0.0
    else
        let n = round x
        let z = (x - n) * 0.69314718055994530942
        let mutable p = 1.0
        for i = 13 downto 1 do p <- 1.0 + z * p / float i
        let mutable e = int n
        while e >= 64 do
            p <- p * 18446744073709551616.0
            e <- e - 64
        while e <= -64 do
            p <- p * 5.421010862427522e-20
            e <- e + 64
        if e > 0 then p * float (1UL <<< e)
        elif e < 0 then p / float (1UL <<< -e)
        else p

/// Real power for non-negative bases, including fractional exponents.
let pow (x: float) (y: float) =
    if y = 0.0 || x = 1.0 then 1.0
    elif x < 0.0 || System.Double.IsNaN x || System.Double.IsNaN y then System.Double.NaN
    elif x = 0.0 then (if y < 0.0 then System.Double.PositiveInfinity else 0.0)
    elif System.Double.IsInfinity x then (if y < 0.0 then 0.0 else x)
    elif y = 1.0 then x
    elif y = 2.0 then x * x
    elif y = 0.5 then sqrt x
    else exp2 (y * log2Positive x)
