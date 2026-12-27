#load "BigInt.fs"

open System
open System.Numerics
open Rbt.Stdlib.BigInt

let check (label: string) expected actual =
    if expected <> actual then
        failwithf "FAIL [%s]: expected %A, got %A" label expected actual

let checkTrue (label: string) cond =
    if not cond then
        failwithf "FAIL [%s]: condition was false" label

let checkInvariant (label: string) (x: BigInt) =
    if x.Sign < -1 || x.Sign > 1 then
        failwithf "INVARIANT [%s]: invalid sign %d" label x.Sign
    if x.Sign = 0 then
        if x.Limbs.Length <> 0 then
            failwithf "INVARIANT [%s]: zero has non-empty limbs (len=%d)" label x.Limbs.Length
    else
        if x.Limbs.Length = 0 then
            failwithf "INVARIANT [%s]: non-zero sign %d has empty limbs" label x.Sign
        if x.Limbs.[x.Limbs.Length - 1] = 0u then
            failwithf "INVARIANT [%s]: trailing zero limb (len=%d)" label x.Limbs.Length

let toNet (x: BigInt) : BigInteger =
    checkInvariant "toNet" x
    if x.Sign = 0 then BigInteger.Zero
    else
        let mutable acc = BigInteger.Zero
        for i = x.Limbs.Length - 1 downto 0 do
            acc <- (acc <<< 32) + BigInteger(x.Limbs.[i])
        if x.Sign < 0 then -acc else acc

let ofNet (x: BigInteger) : BigInt =
    if x.IsZero then zero
    else
        let neg = x.Sign < 0
        let mutable cur = if neg then -x else x
        let mask = BigInteger(0xFFFFFFFFu)
        let limbs = ResizeArray<uint32>()
        while not cur.IsZero do
            limbs.Add(uint32 (cur &&& mask))
            cur <- cur >>> 32
        let res = { Sign = (if neg then -1 else 1); Limbs = limbs.ToArray() }
        checkInvariant "ofNet" res
        res

let checkEq (label: string) (expected: BigInteger) (actual: BigInt) =
    checkInvariant label actual
    let got = toNet actual
    if expected <> got then
        failwithf "FAIL [%s]: expected %O, got %O" label expected got

let checkFloatBits (label: string) (expected: float) (actual: float) =
    let eb = BitConverter.DoubleToInt64Bits expected
    let ab = BitConverter.DoubleToInt64Bits actual
    if eb <> ab then
        failwithf "FAIL [%s]: float mismatch expected %.17g (0x%016X), got %.17g (0x%016X)" label expected eb actual ab

let checkRaises (label: string) (f: unit -> unit) =
    let mutable raised = false
    try
        f ()
    with _ ->
        raised <- true
    if not raised then
        failwithf "FAIL [%s]: expected exception" label

let netToRadix (radix: int) (x: BigInteger) : string =
    let alphabet = "0123456789abcdefghijklmnopqrstuvwxyz"
    if x.IsZero then "0"
    else
        let neg = x.Sign < 0
        let mutable cur = if neg then -x else x
        let r = BigInteger(radix)
        let chars = ResizeArray<char>()
        while not cur.IsZero do
            let mutable rem = BigInteger.Zero
            cur <- BigInteger.DivRem(cur, r, &rem)
            chars.Add(alphabet.[int rem])
        if neg then chars.Add('-')
        let arr = chars.ToArray()
        Array.Reverse(arr)
        String(arr)

let netBitLength (x: BigInteger) : int =
    if x.IsZero then 0
    else
        let mutable m = if x.Sign < 0 then -x else x
        let mutable n = 0
        while not m.IsZero do
            n <- n + 1
            m <- m >>> 1
        n

// 1. Constants & invariants
checkInvariant "zero" zero
checkInvariant "one" one
checkInvariant "minusOne" minusOne
check "zero.isZero" true (isZero zero)
check "one.isZero" false (isZero one)
check "zero.sign" 0 (sign zero)
check "one.sign" 1 (sign one)
check "minusOne.sign" -1 (sign minusOne)
checkEq "zero" BigInteger.Zero zero
checkEq "one" BigInteger.One one
checkEq "minusOne" BigInteger.MinusOne minusOne

// 2. Constructors & conversions
let int64Cases =
    [ 0L; 1L; -1L; 2L; -2L; 10L; -10L
      int64 Int32.MinValue; int64 Int32.MaxValue
      0xFFFFFFFFL; -0xFFFFFFFFL; 0x100000000L; -0x100000000L
      Int64.MinValue; Int64.MinValue + 1L; Int64.MaxValue; Int64.MaxValue - 1L ]

for v in int64Cases do
    let b = ofInt64 v
    checkEq (sprintf "ofInt64(%d)" v) (BigInteger v) b
    check (sprintf "toInt64Option(%d)" v) (Some v) (toInt64Option b)
    let expectedU = if v >= 0L then Some (uint64 v) else None
    check (sprintf "toUInt64Option(%d)" v) expectedU (toUInt64Option b)

for v in [ 0; 1; -1; 42; -42; Int32.MinValue; Int32.MaxValue ] do
    checkEq (sprintf "ofInt(%d)" v) (BigInteger v) (ofInt v)

for v in [ 0UL; 1UL; 0xFFFFFFFFUL; 0x100000000UL; uint64 Int64.MaxValue; uint64 Int64.MaxValue + 1UL; UInt64.MaxValue ] do
    let b = ofUInt64 v
    checkEq (sprintf "ofUInt64(%d)" v) (BigInteger v) b
    check (sprintf "toUInt64Option(%u)" v) (Some v) (toUInt64Option b)
    let expectedI = if v <= uint64 Int64.MaxValue then Some (int64 v) else None
    check (sprintf "toInt64Option(%u)" v) expectedI (toInt64Option b)

// Out-of-range conversions
check "toInt64Option(Int64.MaxValue+1)" None (toInt64Option (add (ofInt64 Int64.MaxValue) one))
check "toInt64Option(Int64.MinValue-1)" None (toInt64Option (sub (ofInt64 Int64.MinValue) one))
check "toUInt64Option(UInt64.MaxValue+1)" None (toUInt64Option (add (ofUInt64 UInt64.MaxValue) one))
check "toUInt64Option(-1)" None (toUInt64Option minusOne)

// 3. Core sample corpus (covering single, 2, 3, 4+ limbs and boundaries)
let samples : BigInteger list =
    [ BigInteger.Zero
      BigInteger.One
      BigInteger.MinusOne
      BigInteger 2
      BigInteger -2
      BigInteger 9
      BigInteger -9
      BigInteger 10
      BigInteger -10
      BigInteger 16
      BigInteger -16
      BigInteger 0x7FFFFFFF
      BigInteger -0x7FFFFFFF
      BigInteger 0x80000000u
      -(BigInteger 0x80000000u)
      BigInteger 0xFFFFFFFFu
      -(BigInteger 0xFFFFFFFFu)
      BigInteger.One <<< 32
      -(BigInteger.One <<< 32)
      (BigInteger.One <<< 32) + BigInteger.One
      -((BigInteger.One <<< 32) + BigInteger.One)
      BigInteger Int64.MaxValue
      BigInteger Int64.MinValue
      BigInteger UInt64.MaxValue
      -BigInteger UInt64.MaxValue
      BigInteger.One <<< 64
      -(BigInteger.One <<< 64)
      (BigInteger.One <<< 96) - BigInteger.One
      -((BigInteger.One <<< 96) - BigInteger.One)
      (BigInteger.One <<< 128) - BigInteger.One
      -(BigInteger.One <<< 128)
      BigInteger.Pow(BigInteger 10, 50)
      -BigInteger.Pow(BigInteger 10, 50)
      BigInteger.Parse("12345678901234567890123456789012345678901234567890")
      BigInteger.Parse("-98765432109876543210987654321098765432109876543210") ]

// 4. bitLength, abs, negate
for x in samples do
    let bx = ofNet x
    check (sprintf "bitLength(%O)" x) (netBitLength x) (bitLength bx)
    checkEq (sprintf "abs(%O)" x) (BigInteger.Abs x) (abs bx)
    checkEq (sprintf "negate(%O)" x) (-x) (negate bx)

// 5. compare, equals, add, sub, mul across all sample pairs
for a in samples do
    let ba = ofNet a
    for b in samples do
        let bb = ofNet b
        check (sprintf "compare(%O,%O)" a b) (Math.Sign(a.CompareTo(b))) (compare ba bb)
        check (sprintf "equals(%O,%O)" a b) (a = b) (equals ba bb)
        checkEq (sprintf "add(%O,%O)" a b) (a + b) (add ba bb)
        checkEq (sprintf "sub(%O,%O)" a b) (a - b) (sub ba bb)
        checkEq (sprintf "mul(%O,%O)" a b) (a * b) (mul ba bb)

// 6. divRem, div, rem (all sign combos + Knuth D edge cases)
checkRaises "divRem by zero" (fun () -> divRem one zero |> ignore)
checkRaises "div by zero" (fun () -> div (ofInt 123) zero |> ignore)
checkRaises "rem by zero" (fun () -> rem (ofInt -123) zero |> ignore)

let checkDivRem (label: string) (a: BigInteger) (b: BigInteger) =
    if not b.IsZero then
        let mutable expectedR = BigInteger.Zero
        let expectedQ = BigInteger.DivRem(a, b, &expectedR)
        let q, r = divRem (ofNet a) (ofNet b)
        checkEq (label + ".q") expectedQ q
        checkEq (label + ".r") expectedR r
        checkEq (label + ".div") expectedQ (div (ofNet a) (ofNet b))
        checkEq (label + ".rem") expectedR (rem (ofNet a) (ofNet b))
        // Fundamental identity: a = q * b + r
        checkEq (label + ".id") a (add (mul q (ofNet b)) r)

for a in samples do
    for b in samples do
        if not b.IsZero then
            checkDivRem (sprintf "sample(%O,%O)" a b) a b

// Explicit Knuth Algorithm D nasty edge cases (base b = 2^32):
let B = BigInteger.One <<< 32
let fromLimbs (limbs: uint32[]) =
    let mutable acc = BigInteger.Zero
    for i = limbs.Length - 1 downto 0 do
        acc <- (acc <<< 32) + BigInteger limbs.[i]
    acc

let knuthPairs =
    [ // Classic D6 add-back trigger: v = (b/2, b-1, b-1), u = (0, 0, b/2 - 1, b/2)
      fromLimbs [| 0u; 0u; 0x7FFFFFFFu; 0x80000000u |], fromLimbs [| 0xFFFFFFFFu; 0xFFFFFFFFu; 0x80000000u |]
      // Classic D6 add-back trigger (4-limb dividend, 3-limb divisor, shift s=0)
      fromLimbs [| 0u; 0u; 0x7FFFFFFFu; 0x80000000u |], fromLimbs [| 0xFFFFFFFFu; 0x80000000u; 0x80000000u |]
      // D6 add-back with normalization shift s > 0 (s = 1, 15, 31)
      (fromLimbs [| 0u; 0u; 0x7FFFFFFFu; 0x80000000u |]) >>> 1, (fromLimbs [| 0xFFFFFFFFu; 0xFFFFFFFFu; 0x80000000u |]) >>> 1
      (fromLimbs [| 0u; 0u; 0x7FFFFFFFu; 0x80000000u |]) >>> 15, (fromLimbs [| 0xFFFFFFFFu; 0xFFFFFFFFu; 0x80000000u |]) >>> 15
      (fromLimbs [| 0u; 0u; 0x7FFFFFFFu; 0x80000000u |]) >>> 31, (fromLimbs [| 0xFFFFFFFFu; 0xFFFFFFFFu; 0x80000000u |]) >>> 31
      // qhat = B case (dividend top = vn1, second = 0)
      fromLimbs [| 0x12345678u; 0x9ABCDEF0u; 0x00000000u; 0x80000000u |], fromLimbs [| 0x00000001u; 0x80000000u |]
      fromLimbs [| 0u; 0u; 0xFFFFFFFFu; 0xFFFFFFFFu |], fromLimbs [| 0u; 0xFFFFFFFFu; 0xFFFFFFFFu |]
      // Known Knuth D6 trigger from Hacker's Delight / Warren
      (B * B * B * BigInteger 0x80000000u) + (B * B * BigInteger 0x7FFFFFFEu) + B,
      (B * B * BigInteger 0x80000000u) + (B * BigInteger 0xFFFFFFFFu) + BigInteger 1
      // All-ones divided by near-all-ones
      fromLimbs [| 0xFFFFFFFFu; 0xFFFFFFFFu; 0xFFFFFFFFu; 0xFFFFFFFFu; 0xFFFFFFFFu |],
      fromLimbs [| 0xFFFFFFFEu; 0xFFFFFFFFu; 0xFFFFFFFFu |]
      // Multi-limb exact multiple & off-by-one
      fromLimbs [| 0x00000001u; 0x00000000u; 0x80000000u |] * fromLimbs [| 0xFFFFFFFFu; 0xFFFFFFFFu; 0x00000001u |],
      fromLimbs [| 0xFFFFFFFFu; 0xFFFFFFFFu; 0x00000001u |]
      fromLimbs [| 0x00000001u; 0x00000000u; 0x80000000u |] * fromLimbs [| 0xFFFFFFFFu; 0xFFFFFFFFu; 0x00000001u |] - BigInteger.One,
      fromLimbs [| 0xFFFFFFFFu; 0xFFFFFFFFu; 0x00000001u |]
      // Another classic D6 trigger: qhat - 2 refinement
      fromLimbs [| 0x00000000u; 0x00000000u; 0x00000000u; 0x80000000u; 0x7FFFFFFFu |],
      fromLimbs [| 0x00000001u; 0xFFFFFFFFu; 0x80000000u |]
      // Large 10^350 / 10^175
      BigInteger.Pow(BigInteger 10, 350), BigInteger.Pow(BigInteger 10, 175) ]

for (u, v) in knuthPairs do
    for su in [ 1; -1 ] do
        for sv in [ 1; -1 ] do
            let a = if su > 0 then u else -u
            let b = if sv > 0 then v else -v
            checkDivRem (sprintf "knuth(%d,%d)" su sv) a b

// Deterministic pseudo-random multi-limb fuzz (200 cases, 1..8 limbs)
let rng = Random(20261221)
let randBig (maxLimbs: int) =
    let n = rng.Next(0, maxLimbs + 1)
    if n = 0 then BigInteger.Zero
    else
        let limbs = Array.init n (fun i ->
            if i = n - 1 then
                // Bias toward high bits / low bits / all-ones
                match rng.Next(4) with
                | 0 -> 0x80000000u ||| uint32 (rng.Next())
                | 1 -> 0xFFFFFFFFu
                | 2 -> 1u
                | _ -> uint32 (rng.Next())
            else
                match rng.Next(4) with
                | 0 -> 0u
                | 1 -> 0xFFFFFFFFu
                | _ -> (uint32 (rng.Next()) <<< 1) ||| uint32 (rng.Next(2)))
        let mag = fromLimbs limbs
        if rng.Next(2) = 0 then mag else -mag

for i = 1 to 200 do
    let a = randBig 8
    let b = randBig 5
    let ba = ofNet a
    let bb = ofNet b
    checkEq (sprintf "fuzz.add.%d" i) (a + b) (add ba bb)
    checkEq (sprintf "fuzz.sub.%d" i) (a - b) (sub ba bb)
    checkEq (sprintf "fuzz.mul.%d" i) (a * b) (mul ba bb)
    if not b.IsZero then
        checkDivRem (sprintf "fuzz.divRem.%d" i) a b
    checkEq (sprintf "fuzz.and.%d" i) (a &&& b) (bitAnd ba bb)
    checkEq (sprintf "fuzz.or.%d" i) (a ||| b) (bitOr ba bb)
    checkEq (sprintf "fuzz.xor.%d" i) (a ^^^ b) (bitXor ba bb)
    checkEq (sprintf "fuzz.not.%d" i) (BigInteger.op_OnesComplement a) (bitNot ba)

// 7. pow & pow10 (up to 10^350)
checkRaises "pow negative" (fun () -> pow (ofInt 2) -1 |> ignore)
checkRaises "pow10 negative" (fun () -> pow10 -1 |> ignore)
checkEq "0^0" BigInteger.One (pow zero 0)
checkEq "0^5" BigInteger.Zero (pow zero 5)
checkEq "1^1000" BigInteger.One (pow one 1000)
checkEq "(-1)^0" BigInteger.One (pow minusOne 0)
checkEq "(-1)^1" BigInteger.MinusOne (pow minusOne 1)
checkEq "(-1)^2" BigInteger.One (pow minusOne 2)
checkEq "(-1)^99" BigInteger.MinusOne (pow minusOne 99)
checkEq "(-1)^100" BigInteger.One (pow minusOne 100)
checkEq "(-3)^33" (BigInteger.Pow(BigInteger -3, 33)) (pow (ofInt -3) 33)
checkEq "(-3)^34" (BigInteger.Pow(BigInteger -3, 34)) (pow (ofInt -3) 34)
checkEq "2^128" (BigInteger.Pow(BigInteger 2, 128)) (pow (ofInt 2) 128)
for e = 0 to 350 do
    checkEq (sprintf "pow10(%d)" e) (BigInteger.Pow(BigInteger 10, e)) (pow10 e)

// 8. toFloat exact IEEE-754 binary64 rounding
// Note: use Double.Parse as the exact IEEE-754 oracle because F#'s float(BigInteger)
// (BigInteger.op_Explicit) mis-rounds Int64.MaxValue (0x43DFFFFFFFFFFFFF vs 0x43E0000000000000).
let netExactFloat (x: BigInteger) : float =
    Double.Parse(x.ToString(), Globalization.CultureInfo.InvariantCulture)

let checkFloat (label: string) (x: BigInteger) =
    let expected = netExactFloat x
    let actual = toFloat (ofNet x)
    checkFloatBits label expected actual
    checkFloatBits ("neg." + label) (netExactFloat (-x)) (toFloat (ofNet (-x)))

for x in samples do
    checkFloat (sprintf "sample.%O" x) x

// Exact 53-bit and tie-to-even boundaries across many bitOff values
for bits in [ 53; 54; 55; 63; 64; 65; 84; 85; 86; 95; 96; 97; 127; 128; 1022; 1023; 1024; 1025; 1026 ] do
    let basePow = BigInteger.One <<< (bits - 1)
    let half = if bits > 54 then BigInteger.One <<< (bits - 54) else BigInteger.Zero
    let ulp = if bits > 53 then BigInteger.One <<< (bits - 53) else BigInteger.One
    let cases =
        [ basePow
          basePow + ulp
          basePow + half
          basePow + half - BigInteger.One
          basePow + half + BigInteger.One
          basePow + ulp + half
          basePow + ulp + half - BigInteger.One
          basePow + ulp + half + BigInteger.One
          (BigInteger.One <<< bits) - BigInteger.One
          (BigInteger.One <<< bits) - half
          (BigInteger.One <<< bits) - half - BigInteger.One
          (BigInteger.One <<< bits) - half + BigInteger.One ]
    for c in cases do
        if c >= BigInteger.Zero then
            checkFloat (sprintf "bits%d" bits) c

// Powers of 10 including JS NumberFormat range and overflow
for e = 0 to 350 do
    checkFloat (sprintf "10^%d" e) (BigInteger.Pow(BigInteger 10, e))

// Specific fraction-rounding cases like JS NumberFormat / Dragon4 / Ryu
for num in [ "9007199254740993"; "9007199254740995"; "18014398509481986"; "18014398509481987"
             "17976931348623157" + String('0', 292)
             "17976931348623158" + String('0', 292)
             "17976931348623159" + String('0', 292) ] do
    checkFloat ("nf." + num) (BigInteger.Parse num)

// 9. Shifts across limb boundaries (positive, negative, zero, negative shift counts)
let shiftCounts = [ -65; -64; -63; -33; -32; -31; -1; 0; 1; 2; 31; 32; 33; 63; 64; 65; 96; 128; 200 ]
for x in samples do
    let bx = ofNet x
    for s in shiftCounts do
        let expectedL = if s >= 0 then x <<< s else x >>> (-s)
        let expectedR = if s >= 0 then x >>> s else x <<< (-s)
        checkEq (sprintf "shl(%O,%d)" x s) expectedL (shiftLeft bx s)
        checkEq (sprintf "shr(%O,%d)" x s) expectedR (shiftRight bx s)

// 10. Two's-complement bitwise operations
for a in samples do
    let ba = ofNet a
    checkEq (sprintf "bitNot(%O)" a) (BigInteger.op_OnesComplement a) (bitNot ba)
    for b in samples do
        let bb = ofNet b
        checkEq (sprintf "bitAnd(%O,%O)" a b) (a &&& b) (bitAnd ba bb)
        checkEq (sprintf "bitOr(%O,%O)" a b) (a ||| b) (bitOr ba bb)
        checkEq (sprintf "bitXor(%O,%O)" a b) (a ^^^ b) (bitXor ba bb)

// 11. Formatting & parsing across radix 2..36
checkRaises "toStringRadix 1" (fun () -> toStringRadix 1 one |> ignore)
checkRaises "toStringRadix 37" (fun () -> toStringRadix 37 one |> ignore)
checkRaises "tryParseRadix 1" (fun () -> tryParseRadix 1 "0" |> ignore)
checkRaises "tryParseRadix 37" (fun () -> tryParseRadix 37 "0" |> ignore)

let formatSamples =
    [ BigInteger.Zero; BigInteger.One; BigInteger.MinusOne
      BigInteger Int64.MaxValue; BigInteger Int64.MinValue; BigInteger UInt64.MaxValue
      (BigInteger.One <<< 200) - BigInteger.One
      -((BigInteger.One <<< 200) + BigInteger.One)
      BigInteger.Pow(BigInteger 10, 100)
      -BigInteger.Pow(BigInteger 10, 100) ]

for x in formatSamples do
    let bx = ofNet x
    check (sprintf "toString(%O)" x) (x.ToString()) (toString bx)
    for radix = 2 to 36 do
        let expected = netToRadix radix x
        let actual = toStringRadix radix bx
        check (sprintf "toStringRadix(%d,%O)" radix x) expected actual
        match tryParseRadix radix actual with
        | None -> failwithf "FAIL [tryParseRadix(%d,%s)]: returned None" radix actual
        | Some parsed -> checkEq (sprintf "roundTrip(%d,%O)" radix x) x parsed
        let upper = actual.ToUpperInvariant()
        match tryParseRadix radix upper with
        | None -> failwithf "FAIL [tryParseRadix upper(%d,%s)]: returned None" radix upper
        | Some parsed -> checkEq (sprintf "roundTripUpper(%d,%O)" radix x) x parsed
        let withPlus = if x.Sign >= 0 then "+" + actual else actual
        match tryParseRadix radix withPlus with
        | None -> failwithf "FAIL [tryParseRadix plus(%d,%s)]: returned None" radix withPlus
        | Some parsed -> checkEq (sprintf "roundTripPlus(%d,%O)" radix x) x parsed

// Parse edge cases
checkEq "parse +0" BigInteger.Zero (tryParseRadix 10 "+0" |> Option.get)
checkEq "parse -0" BigInteger.Zero (tryParseRadix 10 "-0" |> Option.get)
checkEq "parse 00042" (BigInteger 42) (tryParseRadix 10 "00042" |> Option.get)
checkEq "parse -00042" (BigInteger -42) (tryParseRadix 10 "-00042" |> Option.get)
checkEq "parse mixed hex" (BigInteger 0xabcdef) (tryParseRadix 16 "AbCdEf" |> Option.get)
checkEq "parse base36" (BigInteger 1295) (tryParseRadix 36 "Zz" |> Option.get)

for bad in [ null; ""; "+"; "-"; " 1"; "1 "; "1_0"; "0x10"; "1.0"; "1+2"; "--1"; "++1"; "1\n" ] do
    check (sprintf "reject10(%A)" bad) None (tryParseRadix 10 bad)
check "reject base2 '2'" None (tryParseRadix 2 "102")
check "reject base10 'a'" None (tryParseRadix 10 "12a")
check "reject base16 'g'" None (tryParseRadix 16 "1g")
check "reject base35 'z'" None (tryParseRadix 35 "1z")
check "reject base36 '['" None (tryParseRadix 36 "[")
check "reject base36 '`'" None (tryParseRadix 36 "`")
check "reject base36 '/'" None (tryParseRadix 36 "/")
check "reject base36 ':'" None (tryParseRadix 36 ":")

printfn "PASS: BigInt differential checks against System.Numerics.BigInteger (all sections passed)"
