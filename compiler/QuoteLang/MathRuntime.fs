/// GC-mode QuoteLang Math surface.
///
/// The public Math object is constructed in JIT-owned runtime code. Managed
/// code does not allocate the object, install methods, or coerce JS values.
module Js.QuoteLang.MathRuntime

open Microsoft.FSharp.Quotations
module Float = Js.QuoteLang.Float
module JsArgs = Js.QuoteLang.JsArgs
module JsHeap = Js.QuoteLang.JsHeap
module JsObjectDef = Js.QuoteLang.JsObjectDef

type MathBrand = MathBrand

let mathGlobalsQuotation : Expr<JsHeap.Value> =
    <@
        // Functions, not values: a let-bound int64 captured by the escaping Math closures
        // would live in a traced environment slot (QuoteLang raw-capture rule).
        let nanBits () = 9221120237041090560L
        let posInfBits () = 9218868437227405312L
        let negInfBits () = -4503599627370496L

        let rec isNaNBits (bits: int64) =
            let expMask = 9218868437227405312L
            let mantissaMask = 4503599627370495L
            (bits &&& expMask) = expMask && (bits &&& mantissaMask) <> 0L

        and numberFromBits (bits: int64) =
            JsHeap.numberFromFloat64Bits bits

        and numberArg (value: JsHeap.Value) =
            numberFromBits (JsHeap.float64Bits value)

        and mathAbs (_thisArg: JsHeap.Value) (value: JsHeap.Value) =
            numberFromBits ((JsHeap.float64Bits value) &&& 9223372036854775807L)

        and mathFloor (_thisArg: JsHeap.Value) (value: JsHeap.Value) =
            JsHeap.mathFloor (numberArg value)

        and mathCeil (_thisArg: JsHeap.Value) (value: JsHeap.Value) =
            JsHeap.mathCeil (numberArg value)

        and mathRound (_thisArg: JsHeap.Value) (value: JsHeap.Value) =
            JsHeap.mathRound (numberArg value)

        and mathSqrt (_thisArg: JsHeap.Value) (value: JsHeap.Value) =
            numberFromBits (Float.sqrt (JsHeap.float64Bits value))

        and mathLog (_thisArg: JsHeap.Value) (value: JsHeap.Value) =
            numberFromBits (Float.log (JsHeap.float64Bits value))

        and mathLog2 (_thisArg: JsHeap.Value) (value: JsHeap.Value) =
            numberFromBits (Float.log2 (JsHeap.float64Bits value))

        and mathLog10 (_thisArg: JsHeap.Value) (value: JsHeap.Value) =
            numberFromBits (Float.log10 (JsHeap.float64Bits value))

        and mathExp (_thisArg: JsHeap.Value) (value: JsHeap.Value) =
            numberFromBits (Float.exp (JsHeap.float64Bits value))

        and mathSin (_thisArg: JsHeap.Value) (value: JsHeap.Value) =
            numberFromBits (Float.sin (JsHeap.float64Bits value))

        and mathCos (_thisArg: JsHeap.Value) (value: JsHeap.Value) =
            numberFromBits (Float.cos (JsHeap.float64Bits value))

        and mathTan (_thisArg: JsHeap.Value) (value: JsHeap.Value) =
            numberFromBits (Float.tan (JsHeap.float64Bits value))

        and mathCbrt (_thisArg: JsHeap.Value) (value: JsHeap.Value) =
            numberFromBits (Float.cbrt (JsHeap.float64Bits value))

        and mathAsin (_thisArg: JsHeap.Value) (value: JsHeap.Value) =
            numberFromBits (Float.asin (JsHeap.float64Bits value))

        and mathAcos (_thisArg: JsHeap.Value) (value: JsHeap.Value) =
            numberFromBits (Float.acos (JsHeap.float64Bits value))

        and mathAtan (_thisArg: JsHeap.Value) (value: JsHeap.Value) =
            numberFromBits (Float.atan (JsHeap.float64Bits value))

        and mathSinh (_thisArg: JsHeap.Value) (value: JsHeap.Value) =
            numberFromBits (Float.sinh (JsHeap.float64Bits value))

        and mathCosh (_thisArg: JsHeap.Value) (value: JsHeap.Value) =
            numberFromBits (Float.cosh (JsHeap.float64Bits value))

        and mathTanh (_thisArg: JsHeap.Value) (value: JsHeap.Value) =
            numberFromBits (Float.tanh (JsHeap.float64Bits value))

        and mathLog1p (_thisArg: JsHeap.Value) (value: JsHeap.Value) =
            numberFromBits (Float.log1p (JsHeap.float64Bits value))

        and mathExpm1 (_thisArg: JsHeap.Value) (value: JsHeap.Value) =
            numberFromBits (Float.expm1 (JsHeap.float64Bits value))

        and mathAsinh (_thisArg: JsHeap.Value) (value: JsHeap.Value) =
            numberFromBits (Float.asinh (JsHeap.float64Bits value))

        and mathAcosh (_thisArg: JsHeap.Value) (value: JsHeap.Value) =
            numberFromBits (Float.acosh (JsHeap.float64Bits value))

        and mathAtanh (_thisArg: JsHeap.Value) (value: JsHeap.Value) =
            numberFromBits (Float.atanh (JsHeap.float64Bits value))

        and mathPow (_thisArg: JsHeap.Value) (baseValue: JsHeap.Value) (exponentValue: JsHeap.Value) =
            numberFromBits (Float.pow (JsHeap.float64Bits baseValue) (JsHeap.float64Bits exponentValue))

        and mathAtan2 (_thisArg: JsHeap.Value) (yValue: JsHeap.Value) (xValue: JsHeap.Value) =
            numberFromBits (Float.atan2 (JsHeap.float64Bits yValue) (JsHeap.float64Bits xValue))

        and mathHypot (thisArg: JsHeap.Value) =
            let args = JsArgs.current()
            let argc = JsArgs.count args
            if argc = 0L then
                JsHeap.int 0L
            elif argc = 2L then
                numberFromBits (Float.hypot (JsHeap.float64Bits (JsArgs.at args 0L)) (JsHeap.float64Bits (JsArgs.at args 1L)))
            else
                let mutable i = 0L
                let mutable sum = Float.fromInt 0L
                while i < argc do
                    let bits = JsHeap.float64Bits (JsArgs.at args i)
                    sum <- Float.add sum (Float.mul bits bits)
                    i <- i + 1L
                numberFromBits (Float.sqrt sum)

        and mathTrunc (_thisArg: JsHeap.Value) (value: JsHeap.Value) =
            let bits = JsHeap.float64Bits value
            if isNaNBits bits || bits = (posInfBits ()) || bits = (negInfBits ()) then
                numberFromBits bits
            else
                numberFromBits (Float.fromInt (Float.toInt bits))

        and mathSign (_thisArg: JsHeap.Value) (value: JsHeap.Value) =
            let bits = JsHeap.float64Bits value
            if isNaNBits bits then
                numberFromBits bits
            else
                let cmp = Float.cmp bits (Float.fromInt 0L)
                if cmp > 0L then JsHeap.int 1L
                elif cmp < 0L then JsHeap.int -1L
                else JsHeap.int 0L

        and mathFround (_thisArg: JsHeap.Value) (value: JsHeap.Value) =
            numberArg value

        and mathMax (thisArg: JsHeap.Value) =
            let args = JsArgs.current()
            let argc = JsArgs.count args
            if argc = 0L then
                numberFromBits (negInfBits ())
            else
                let mutable i = 0L
                let mutable result = JsHeap.float64Bits (JsArgs.at args 0L)
                let mutable sawNaN = isNaNBits result
                i <- 1L
                while i < argc do
                    let bits = JsHeap.float64Bits (JsArgs.at args i)
                    if isNaNBits bits then
                        sawNaN <- true
                    elif not sawNaN && Float.cmp bits result > 0L then
                        result <- bits
                    elif not sawNaN && bits = 0L && result = -9223372036854775807L - 1L then
                        result <- bits  // +0 is larger than -0
                    i <- i + 1L
                if sawNaN then numberFromBits (nanBits ()) else numberFromBits result

        and mathMin (thisArg: JsHeap.Value) =
            let args = JsArgs.current()
            let argc = JsArgs.count args
            if argc = 0L then
                numberFromBits (posInfBits ())
            else
                let mutable i = 0L
                let mutable result = JsHeap.float64Bits (JsArgs.at args 0L)
                let mutable sawNaN = isNaNBits result
                i <- 1L
                while i < argc do
                    let bits = JsHeap.float64Bits (JsArgs.at args i)
                    if isNaNBits bits then
                        sawNaN <- true
                    elif not sawNaN && Float.cmp bits result < 0L then
                        result <- bits
                    elif not sawNaN && bits = -9223372036854775807L - 1L && result = 0L then
                        result <- bits  // -0 is smaller than +0
                    i <- i + 1L
                if sawNaN then numberFromBits (nanBits ()) else numberFromBits result

        and mathRandom (_thisArg: JsHeap.Value) =
            JsHeap.mathRandom()

        and mathClz32 (_thisArg: JsHeap.Value) (value: JsHeap.Value) =
            JsHeap.mathClz32 (numberArg value)

        and mathImul (_thisArg: JsHeap.Value) (left: JsHeap.Value) (right: JsHeap.Value) =
            JsHeap.mathImul (numberArg left) (numberArg right)

        and publishValue (globalObj: JsHeap.Value) (name: JsHeap.Name) (value: JsHeap.Value) =
            JsHeap.defineOwnData globalObj name value |> ignore
            JsHeap.setGlobal name value |> ignore
            value

        let globalObj = JsHeap.globalThis()
        let mathObj =
            JsObjectDef.createDefault<MathBrand>()
            |> JsObjectDef.defineFrozen (JsHeap.nameLiteral "PI") (numberFromBits 4614256656552045848L)
            |> JsObjectDef.defineFrozen (JsHeap.nameLiteral "E") (numberFromBits 4613303445314885481L)
            |> JsObjectDef.defineFrozen (JsHeap.nameLiteral "LN2") (numberFromBits 4604418534313441775L)
            |> JsObjectDef.defineFrozen (JsHeap.nameLiteral "LN10") (numberFromBits 4612367379483415830L)
            |> JsObjectDef.defineFrozen (JsHeap.nameLiteral "LOG2E") (numberFromBits 4609176140021203710L)
            |> JsObjectDef.defineFrozen (JsHeap.nameLiteral "LOG10E") (numberFromBits 4601495173785380109L)
            |> JsObjectDef.defineFrozen (JsHeap.nameLiteral "SQRT2") (numberFromBits 4609047870845172685L)
            |> JsObjectDef.defineFrozen (JsHeap.nameLiteral "SQRT1_2") (numberFromBits 4604544271217802189L)
            |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "abs") (JsHeap.nameLiteral "Math.abs") mathAbs
            |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "floor") (JsHeap.nameLiteral "Math.floor") mathFloor
            |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "ceil") (JsHeap.nameLiteral "Math.ceil") mathCeil
            |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "round") (JsHeap.nameLiteral "Math.round") mathRound
            |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "max") (JsHeap.nameLiteral "Math.max") mathMax
            |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "min") (JsHeap.nameLiteral "Math.min") mathMin
            |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "pow") (JsHeap.nameLiteral "Math.pow") mathPow
            |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "sqrt") (JsHeap.nameLiteral "Math.sqrt") mathSqrt
            |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "log") (JsHeap.nameLiteral "Math.log") mathLog
            |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "log2") (JsHeap.nameLiteral "Math.log2") mathLog2
            |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "log10") (JsHeap.nameLiteral "Math.log10") mathLog10
            |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "exp") (JsHeap.nameLiteral "Math.exp") mathExp
            |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "sin") (JsHeap.nameLiteral "Math.sin") mathSin
            |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "cos") (JsHeap.nameLiteral "Math.cos") mathCos
            |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "tan") (JsHeap.nameLiteral "Math.tan") mathTan
            |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "cbrt") (JsHeap.nameLiteral "Math.cbrt") mathCbrt
            |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "atan2") (JsHeap.nameLiteral "Math.atan2") mathAtan2
            |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "hypot") (JsHeap.nameLiteral "Math.hypot") mathHypot
            |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "asin") (JsHeap.nameLiteral "Math.asin") mathAsin
            |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "acos") (JsHeap.nameLiteral "Math.acos") mathAcos
            |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "atan") (JsHeap.nameLiteral "Math.atan") mathAtan
            |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "sinh") (JsHeap.nameLiteral "Math.sinh") mathSinh
            |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "cosh") (JsHeap.nameLiteral "Math.cosh") mathCosh
            |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "tanh") (JsHeap.nameLiteral "Math.tanh") mathTanh
            |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "log1p") (JsHeap.nameLiteral "Math.log1p") mathLog1p
            |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "expm1") (JsHeap.nameLiteral "Math.expm1") mathExpm1
            |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "asinh") (JsHeap.nameLiteral "Math.asinh") mathAsinh
            |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "acosh") (JsHeap.nameLiteral "Math.acosh") mathAcosh
            |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "atanh") (JsHeap.nameLiteral "Math.atanh") mathAtanh
            |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "trunc") (JsHeap.nameLiteral "Math.trunc") mathTrunc
            |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "sign") (JsHeap.nameLiteral "Math.sign") mathSign
            |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "fround") (JsHeap.nameLiteral "Math.fround") mathFround
            |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "random") (JsHeap.nameLiteral "Math.random") mathRandom
            |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "clz32") (JsHeap.nameLiteral "Math.clz32") mathClz32
            |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "imul") (JsHeap.nameLiteral "Math.imul") mathImul
            |> JsObjectDef.value

        publishValue globalObj (JsHeap.nameLiteral "Math") mathObj |> ignore
        JsHeap.undefined()
    @>
