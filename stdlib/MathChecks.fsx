#load "Math.fs"
#load "Trig.fs"

open System
module M = Rbt.Stdlib.Math

let mutable passed = 0
let mutable failed = 0

let private fail label msg =
    failed <- failed + 1
    eprintfn "FAIL: %s: %s" label msg

let private sameBits (a: float) (b: float) =
    if Double.IsNaN a && Double.IsNaN b then true
    else BitConverter.DoubleToInt64Bits a = BitConverter.DoubleToInt64Bits b

let private checkExact label expected actual =
    if sameBits expected actual then passed <- passed + 1
    else fail label (sprintf "expected=%.17g (0x%016X) actual=%.17g (0x%016X)" expected (BitConverter.DoubleToInt64Bits expected) actual (BitConverter.DoubleToInt64Bits actual))

let private checkRel label tol expected actual =
    if Double.IsNaN expected && Double.IsNaN actual then passed <- passed + 1
    elif Double.IsInfinity expected && Double.IsInfinity actual && (expected > 0.0) = (actual > 0.0) then passed <- passed + 1
    elif expected = 0.0 && actual = 0.0 then passed <- passed + 1
    elif not (Double.IsFinite expected) || not (Double.IsFinite actual) then
        fail label (sprintf "expected=%.17g actual=%.17g" expected actual)
    else
        let diff = abs (expected - actual)
        let scale = max 1.0 (max (abs expected) (abs actual))
        if diff <= tol * scale then passed <- passed + 1
        else fail label (sprintf "expected=%.17g actual=%.17g diff=%.3e tol=%.3e" expected actual diff tol)

let private checkRelStrict label tol expected actual =
    if Double.IsNaN expected && Double.IsNaN actual then passed <- passed + 1
    elif Double.IsInfinity expected && Double.IsInfinity actual && (expected > 0.0) = (actual > 0.0) then passed <- passed + 1
    elif expected = 0.0 && actual = 0.0 then passed <- passed + 1
    elif not (Double.IsFinite expected) || not (Double.IsFinite actual) then
        fail label (sprintf "expected=%.17g actual=%.17g" expected actual)
    else
        let diff = abs (expected - actual)
        let scale = max (abs expected) (abs actual)
        if diff <= tol * scale then passed <- passed + 1
        else fail label (sprintf "expected=%.17g actual=%.17g rel=%.3e tol=%.3e" expected actual (diff / scale) tol)

let private check1 name tol (refFn: float -> float) (fn: float -> float) (xs: float[]) =
    for x in xs do
        checkRel (sprintf "%s(%.17g)" name x) tol (refFn x) (fn x)

let private check1Strict name tol (refFn: float -> float) (fn: float -> float) (xs: float[]) =
    for x in xs do
        checkRelStrict (sprintf "%s(%.17g)" name x) tol (refFn x) (fn x)

let private check2 name tol (refFn: float -> float -> float) (fn: float -> float -> float) (pairs: (float * float)[]) =
    for (x, y) in pairs do
        checkRel (sprintf "%s(%.17g, %.17g)" name x y) tol (refFn x y) (fn x y)

let negZero = BitConverter.Int64BitsToDouble 0x8000000000000000L
let subnormal = 5e-324
let trigXs =
    [| 0.0; negZero; 1e-12; -1e-12; 1e-6; 0.1; -0.1; 0.5; 0.7853981633974483;
       1.0; -1.0; 1.5707963267948966; 2.0; 3.141592653589793; -3.141592653589793;
       6.283185307179586; 100.0; -100.0; 262143.5; 262144.5; 1e6; -1e8; 1e20;
       Double.PositiveInfinity; Double.NegativeInfinity; Double.NaN |]

check1 "sin" 1e-13 Math.Sin M.sin trigXs
check1 "cos" 1e-13 Math.Cos M.cos trigXs
check1 "tan" 1e-12 Math.Tan M.tan (trigXs |> Array.filter (fun x -> abs (Math.Cos x) > 1e-6 || not (Double.IsFinite x)))
checkExact "sin(-0)" negZero (M.sin negZero)
checkExact "tan(-0)" negZero (M.tan negZero)

let invTrigXs = [| -1.5; -1.0; -0.9999; -0.5; -1e-8; negZero; 0.0; 1e-8; 0.5; 0.9999; 1.0; 1.5; Double.NaN; Double.PositiveInfinity; Double.NegativeInfinity |]
check1 "asin" 1e-13 Math.Asin M.asin invTrigXs
check1 "acos" 1e-13 Math.Acos M.acos invTrigXs
check1 "atan" 1e-13 Math.Atan M.atan (Array.append invTrigXs [| -1e6; -2.0; 2.0; 1e6; 1e100; -1e100 |])

let atan2Pairs =
    [| (0.0, 0.0); (0.0, negZero); (negZero, 0.0); (negZero, negZero)
       (1.0, 0.0); (-1.0, 0.0); (0.0, 1.0); (0.0, -1.0)
       (1.0, 1.0); (1.0, -1.0); (-1.0, 1.0); (-1.0, -1.0)
       (3.0, 4.0); (4.0, 3.0); (-1e-10, -1.0); (1e10, 1e-10)
       (Double.PositiveInfinity, 1.0); (Double.PositiveInfinity, Double.PositiveInfinity)
       (Double.NegativeInfinity, Double.NegativeInfinity); (Double.NaN, 1.0); (1.0, Double.NaN) |]
check2 "atan2" 1e-13 (fun y x -> Math.Atan2(y, x)) M.atan2 atan2Pairs

let expXs = [| Double.NegativeInfinity; -1000.0; -745.0; -709.0; -50.0; -1.0; -0.5; -1e-6; -1e-12; negZero; 0.0; 1e-12; 1e-6; 0.5; 1.0; 2.0; 10.0; 50.0; 709.0; 709.78; 710.0; 1000.0; Double.PositiveInfinity; Double.NaN |]
check1Strict "exp" 1e-12 Math.Exp M.exp expXs
check1Strict "expm1" 1e-12 (fun x -> if abs x < 1e-4 then x + 0.5 * x * x + x * x * x / 6.0 else Math.Exp x - 1.0) M.expm1 [| -1e-10; -1e-6; 0.0; 1e-12; 1e-10; 1e-6; 0.1; 0.5; 1.0; 5.0; 20.0; 709.0; 710.0; Double.PositiveInfinity; Double.NegativeInfinity; Double.NaN |]

let logXs = [| Double.NegativeInfinity; -1.0; negZero; 0.0; subnormal; 1e-300; 1e-10; 0.5; 0.70710678; 0.9999; 1.0; 1.0001; 1.41421356; 2.0; Math.E; 10.0; 1e10; 1e300; Double.PositiveInfinity; Double.NaN |]
check1Strict "log" 1e-12 Math.Log M.log logXs
check1Strict "log2" 1e-12 Math.Log2 M.log2 logXs
check1Strict "log10" 1e-12 Math.Log10 M.log10 logXs
check1Strict "log1p" 1e-12 (fun x -> if abs x < 1e-4 then x - 0.5 * x * x + x * x * x / 3.0 else Math.Log(1.0 + x)) M.log1p [| -2.0; -1.0; -0.5; -0.25; -1e-10; -1e-6; negZero; 0.0; 1e-12; 1e-10; 1e-6; 0.25; 0.5; 1.0; 10.0; 1e10; Double.PositiveInfinity; Double.NaN |]

let powPairs =
    [| (2.0, 0.0); (2.0, negZero); (Double.NaN, 0.0); (Double.NaN, negZero); (Double.PositiveInfinity, 0.0)
       (0.0, 0.0); (negZero, 0.0); (0.0, 2.0); (negZero, 3.0); (negZero, 2.0); (negZero, -3.0); (negZero, -2.0)
       (2.0, Double.PositiveInfinity); (2.0, Double.NegativeInfinity); (0.5, Double.PositiveInfinity); (0.5, Double.NegativeInfinity)
       (Double.NegativeInfinity, 3.0); (Double.NegativeInfinity, 2.0); (Double.NegativeInfinity, -3.0); (Double.NegativeInfinity, -2.0)
       (-5.0, 2.0); (-2.0, 3.0); (-2.0, -2.0); (-2.0, -3.0); (-2.0, 0.5); (-2.0, 1.5); (-2.0, 4503599627370496.0)
       (2.0, 10.0); (3.0, 0.5); (10.0, -3.0); (2.0, 1000.0); (2.0, -1000.0); (1.0, 1.0); (Double.NaN, 2.0); (2.0, Double.NaN) |]
check2 "pow" 1e-12 (fun x y -> Math.Pow(x, y)) M.pow powPairs
// ECMA-262 §6.1.6.1.20: (±1) ** (±Infinity) is NaN.
checkExact "pow(1,Inf) ECMA" Double.NaN (M.pow 1.0 Double.PositiveInfinity)
checkExact "pow(-1,Inf) ECMA" Double.NaN (M.pow -1.0 Double.PositiveInfinity)
checkExact "pow(1,-Inf) ECMA" Double.NaN (M.pow 1.0 Double.NegativeInfinity)
checkExact "pow(-0,3)" negZero (M.pow negZero 3.0)
checkExact "pow(-0,2)" 0.0 (M.pow negZero 2.0)
checkExact "pow(-0,-3)" Double.NegativeInfinity (M.pow negZero -3.0)
checkExact "pow(-0,-2)" Double.PositiveInfinity (M.pow negZero -2.0)
checkExact "pow(-Inf,-3)" negZero (M.pow Double.NegativeInfinity -3.0)
checkExact "pow(-Inf,-2)" 0.0 (M.pow Double.NegativeInfinity -2.0)

let hypXs = [| Double.NegativeInfinity; -710.0; -709.0; -20.0; -1.0; -1e-6; negZero; 0.0; 1e-6; 1.0; 20.0; 709.0; 710.0; Double.PositiveInfinity; Double.NaN |]
check1Strict "sinh" 1e-12 Math.Sinh M.sinh hypXs
check1Strict "cosh" 1e-12 Math.Cosh M.cosh hypXs
check1Strict "tanh" 1e-12 Math.Tanh M.tanh hypXs
check1Strict "asinh" 1e-12 Math.Asinh M.asinh [| Double.NegativeInfinity; -1e100; -1e8; -5.0; -1.0; -1e-6; negZero; 0.0; 1e-6; 1.0; 5.0; 1e8; 1e100; Double.PositiveInfinity; Double.NaN |]
check1Strict "acosh" 1e-12 Math.Acosh M.acosh [| 0.5; 1.0; 1.0001; 2.0; 5.0; 1e8; 1e100; Double.PositiveInfinity; Double.NaN |]
check1Strict "atanh" 1e-12 Math.Atanh M.atanh [| -1.5; -1.0; -0.9999; -0.5; -1e-6; negZero; 0.0; 1e-6; 0.5; 0.9999; 1.0; 1.5; Double.NaN |]

check2 "hypot" 1e-13 (fun x y -> Math.Sqrt(x * x + y * y)) M.hypot [| (0.0, 0.0); (3.0, 4.0); (-3.0, 4.0); (5.0, 12.0); (1.0, 1.0) |]
checkExact "hypot(Inf,NaN)" Double.PositiveInfinity (M.hypot Double.PositiveInfinity Double.NaN)
checkExact "hypot(NaN,-Inf)" Double.PositiveInfinity (M.hypot Double.NaN Double.NegativeInfinity)
checkRelStrict "hypot(1e200,1e200)" 1e-13 (Math.Sqrt 2.0 * 1e200) (M.hypot 1e200 1e200)

check1Strict "cbrt" 1e-13 Math.Cbrt M.cbrt [| Double.NegativeInfinity; -1e150; -27.0; -8.0; -1.0; -0.125; negZero; 0.0; subnormal; 0.125; 1.0; 8.0; 27.0; 1e150; Double.PositiveInfinity; Double.NaN |]
check1 "sqrt" 0.0 Math.Sqrt M.sqrt [| 0.0; negZero; 1.0; 2.0; 9.0; 1e100; -1.0; Double.PositiveInfinity; Double.NaN |]
check1 "floor" 0.0 Math.Floor M.floor [| -2.7; -2.0; -0.1; negZero; 0.0; 0.1; 2.0; 2.7; Double.PositiveInfinity; Double.NegativeInfinity; Double.NaN |]
check1 "ceil" 0.0 Math.Ceiling M.ceil [| -2.7; -2.0; -0.1; negZero; 0.0; 0.1; 2.0; 2.7; Double.PositiveInfinity; Double.NegativeInfinity; Double.NaN |]
check1 "round" 0.0 Math.Round M.round [| -2.5; -1.5; -0.5; 0.5; 1.5; 2.5; 3.2; -3.2; Double.NaN |]

let fmodPairs = [| (5.3, 2.0); (-5.3, 2.0); (5.3, -2.0); (-5.3, -2.0); (1.0, 1.0); (0.0, 3.0); (negZero, 3.0); (10.5, 0.0); (Double.PositiveInfinity, 2.0); (2.0, Double.PositiveInfinity); (1e300, 3.0); (Double.NaN, 1.0) |]
check2 "fmod" 1e-13 (fun x y -> x % y) M.fmod fmodPairs

// Ensure Trig facade matches Math
checkExact "Trig.sin" (M.sin 0.7) (Rbt.Stdlib.Trig.sin 0.7)
checkExact "Trig.cos" (M.cos 0.7) (Rbt.Stdlib.Trig.cos 0.7)
checkExact "Trig.atan2" (M.atan2 3.0 4.0) (Rbt.Stdlib.Trig.atan2 3.0 4.0)
checkExact "Trig.acos" (M.acos 0.5) (Rbt.Stdlib.Trig.acos 0.5)
checkExact "Trig.pow" (M.pow -5.0 2.0) (Rbt.Stdlib.Trig.pow -5.0 2.0)

printfn "MathChecks: passed=%d failed=%d" passed failed
if failed > 0 then exit 1
