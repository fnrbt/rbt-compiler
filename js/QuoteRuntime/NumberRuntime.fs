/// GC-mode QuoteLang Number/global numeric surface.
///
/// Numeric conversion and parsing stay inside JIT code; formatting a number that is
/// not a small integer goes to the one managed formatting core
/// (Js.Runtime.NumberFormat, reached through JsHeap.numberFormat / `num_to_str`).
/// Managed bootstrap may still create the initial prototype scaffold during the
/// transition, but the JS-visible Number methods and parse globals are replaced
/// here with ordinary heap functions.
module Js.QuoteLang.NumberRuntime

open Microsoft.FSharp.Quotations
module Float = Js.QuoteLang.Float
module JsArgs = Js.QuoteLang.JsArgs
module JsHeap = Js.QuoteLang.JsHeap
module JsObjectDef = Js.QuoteLang.JsObjectDef

type NumberConstructorBrand = NumberConstructorBrand
type NumberPrototypeBrand = NumberPrototypeBrand
type BigIntConstructorBrand = BigIntConstructorBrand
type BigIntPrototypeBrand = BigIntPrototypeBrand
type GlobalNumericBrand = GlobalNumericBrand

let numberGlobalsQuotation : Expr<JsHeap.Value> =
    <@
        let rec isUndefinedOrNull (value: JsHeap.Value) =
            let kind = JsHeap.kind value
            kind = JsHeap.ValueKind.undefined || kind = JsHeap.ValueKind.null_

        and isUndefined (value: JsHeap.Value) =
            JsHeap.kind value = JsHeap.ValueKind.undefined

        and isNaNBits (bits: int64) =
            let expMask = 9218868437227405312L
            let mantissaMask = 4503599627370495L
            (bits &&& expMask) = expMask && (bits &&& mantissaMask) <> 0L

        and isFiniteBits (bits: int64) =
            let expMask = 9218868437227405312L
            (bits &&& expMask) <> expMask

        and isIntegerBits (bits: int64) =
            if not (isFiniteBits bits) then
                false
            else
                let asInt = Float.toInt bits
                Float.cmp bits (Float.fromInt asInt) = 0L

        and isSafeIntegerBits (bits: int64) =
            if not (isIntegerBits bits) then
                false
            else
                let asInt = Float.toInt bits
                let absInt = if asInt < 0L then -asInt else asInt
                absInt <= 9007199254740991L

        and numberConstructor (thisArg: JsHeap.Value) (_value: JsHeap.Value) =
            let args = JsArgs.current()
            let number =
                if JsArgs.count args = 0L then
                    JsHeap.int 0L
                else
                    let value = JsHeap.coerce_toPrimitive (JsArgs.at args 0L) 1L
                    if JsHeap.kind value = JsHeap.ValueKind.bigint then
                        JsHeap.numberFromFloat64Bits (JsHeap.bi_float_bits value)
                    else JsHeap.numberFromFloat64Bits (JsHeap.float64Bits value)
            // `new Number(x)`: the receiver is the fresh object `new` made with
            // Number.prototype; it becomes the wrapper (as Date's constructor does).
            if JsHeap.kind thisArg = JsHeap.ValueKind.object
               && JsHeap.prototypeOf thisArg = JsHeap.get (JsHeap.get (JsHeap.globalThis()) (JsHeap.nameLiteral "Number")) (JsHeap.nameLiteral "prototype")
               && JsHeap.kind (JsHeap.hiddenGet thisArg JsHeap.HiddenSlot.primitiveValue) = JsHeap.ValueKind.undefined then
                JsHeap.hiddenSet thisArg JsHeap.HiddenSlot.primitiveValue number |> ignore
                thisArg
            else number

        and numberIsNaN (_thisArg: JsHeap.Value) (value: JsHeap.Value) =
            if JsHeap.kind value = JsHeap.ValueKind.number then
                JsHeap.bool (isNaNBits (JsHeap.float64Bits value))
            else
                JsHeap.bool false

        and numberIsFinite (_thisArg: JsHeap.Value) (value: JsHeap.Value) =
            if JsHeap.kind value = JsHeap.ValueKind.number then
                JsHeap.bool (isFiniteBits (JsHeap.float64Bits value))
            else
                JsHeap.bool false

        and numberIsInteger (_thisArg: JsHeap.Value) (value: JsHeap.Value) =
            if JsHeap.kind value = JsHeap.ValueKind.number then
                JsHeap.bool (isIntegerBits (JsHeap.float64Bits value))
            else
                JsHeap.bool false

        and numberIsSafeInteger (_thisArg: JsHeap.Value) (value: JsHeap.Value) =
            if JsHeap.kind value = JsHeap.ValueKind.number then
                JsHeap.bool (isSafeIntegerBits (JsHeap.float64Bits value))
            else
                JsHeap.bool false

        and rangeError (message: JsHeap.Value) =
            let ctor = JsHeap.get (JsHeap.globalThis()) (JsHeap.nameLiteral "RangeError")
            JsHeap.call1 ctor (JsHeap.undefined()) message

        /// ToIntegerOrInfinity of a method argument, as far as the range checks need it:
        /// undefined and NaN are 0, an infinity is far outside every valid range.
        and integerArgument (value: JsHeap.Value) =
            if isUndefined value then 0L
            else
                let bits = JsHeap.float64Bits value
                if isNaNBits bits then 0L
                elif not (isFiniteBits bits) then -1000000L
                else Float.toInt bits

        /// thisNumberValue: a number, or a Number wrapper's [[NumberData]]; anything else
        /// is a TypeError (converting it would call valueOf, which comes back here).
        and thisNumber (thisArg: JsHeap.Value) =
            if JsHeap.kind thisArg = JsHeap.ValueKind.number then
                thisArg
            else
                let stored =
                    if JsHeap.kind thisArg = JsHeap.ValueKind.object then
                        JsHeap.hiddenGet thisArg JsHeap.HiddenSlot.primitiveValue
                    else JsHeap.undefined()
                if JsHeap.kind stored = JsHeap.ValueKind.number then stored
                else
                    let ctor = JsHeap.get (JsHeap.globalThis()) (JsHeap.nameLiteral "TypeError")
                    JsHeap.throwValue
                        (JsHeap.call1 ctor (JsHeap.undefined())
                            (JsHeap.stringLiteral "Number.prototype method requires that 'this' be a Number"))

        and numberToString (thisArg: JsHeap.Value) (radix: JsHeap.Value) =
            if isUndefined radix then
                JsHeap.toString (thisNumber thisArg)
            else
                let r = integerArgument radix
                if r < 2L || r > 36L then
                    JsHeap.throwValue (rangeError (JsHeap.stringLiteral "toString() radix must be between 2 and 36"))
                elif r = 10L then
                    JsHeap.toString (thisNumber thisArg)
                else
                    JsHeap.numberToStringRadix (thisNumber thisArg) (JsHeap.int r)

        and numberToLocaleString (thisArg: JsHeap.Value) (locales: JsHeap.Value) (options: JsHeap.Value) =
            let num = thisNumber thisArg
            let intl = JsHeap.get (JsHeap.globalThis()) (JsHeap.nameLiteral "Intl")
            let intlKind = JsHeap.kind intl
            let nfCtor =
                if intlKind <> JsHeap.ValueKind.undefined && intlKind <> JsHeap.ValueKind.null_ then
                    JsHeap.get intl (JsHeap.nameLiteral "NumberFormat")
                else JsHeap.undefined()
            if JsHeap.kind nfCtor = JsHeap.ValueKind.function_ then
                let fmt = JsHeap.call2 nfCtor intl locales options
                let fmtFn = JsHeap.get fmt (JsHeap.nameLiteral "format")
                if JsHeap.kind fmtFn = JsHeap.ValueKind.function_ then JsHeap.call1 fmtFn fmt num
                else JsHeap.toString num
            else
                JsHeap.toString num

        and numberToFixed (thisArg: JsHeap.Value) (digits: JsHeap.Value) =
            let fractionDigits = integerArgument digits
            if fractionDigits < 0L || fractionDigits > 100L then
                JsHeap.throwValue (rangeError (JsHeap.stringLiteral "toFixed() digits argument must be between 0 and 100"))
            else
                JsHeap.numberFormat (thisNumber thisArg) JsHeap.NumFormatMode.fixed_ fractionDigits

        and numberToPrecision (thisArg: JsHeap.Value) (precision: JsHeap.Value) =
            let number = thisNumber thisArg
            if isUndefined precision then
                JsHeap.toString number
            else
                let p = integerArgument precision
                if not (isFiniteBits (JsHeap.float64Bits number)) then
                    JsHeap.toString number
                elif p < 1L || p > 100L then
                    JsHeap.throwValue (rangeError (JsHeap.stringLiteral "toPrecision() argument must be between 1 and 100"))
                else
                    JsHeap.numberFormat number JsHeap.NumFormatMode.precision p

        and numberToExponential (thisArg: JsHeap.Value) (fractionDigits: JsHeap.Value) =
            let number = thisNumber thisArg
            let f = integerArgument fractionDigits
            if not (isFiniteBits (JsHeap.float64Bits number)) then
                JsHeap.toString number
            elif f < 0L || f > 100L then
                JsHeap.throwValue (rangeError (JsHeap.stringLiteral "toExponential() argument must be between 0 and 100"))
            elif isUndefined fractionDigits then
                JsHeap.numberFormat number JsHeap.NumFormatMode.exponentialShortest 0L
            else
                JsHeap.numberFormat number JsHeap.NumFormatMode.exponential f

        and numberValueOf (thisArg: JsHeap.Value) =
            thisNumber thisArg

        and bigIntError (prototypeSlot: int64) (message: JsHeap.Value) =
            let intrinsics = JsHeap.runtimeContextGet JsHeap.RuntimeContextSlot.iteratorIntrinsics
            let error = JsHeap.newObjectWithPrototype (JsHeap.arrayGet intrinsics prototypeSlot)
            JsHeap.defineOwnData error (JsHeap.nameLiteral "message") message |> ignore
            JsHeap.throwValue error

        and toBigInt (value: JsHeap.Value) (allowNumber: bool) =
            let p = JsHeap.coerce_toPrimitive value 1L
            let kind = JsHeap.kind p
            if kind = JsHeap.ValueKind.bigint then p
            elif kind = JsHeap.ValueKind.true_ then JsHeap.bi_from_i64 1L
            elif kind = JsHeap.ValueKind.false_ then JsHeap.bi_from_i64 0L
            elif kind = JsHeap.ValueKind.string then
                let parsed = JsHeap.js_bigint_from_string p
                if isUndefined parsed then
                    bigIntError JsHeap.IteratorIntrinsic.errorSyntaxPrototype (JsHeap.stringLiteral "Invalid BigInt string")
                else parsed
            elif allowNumber && kind = JsHeap.ValueKind.number then
                let integer = JsHeap.bi_from_float (JsHeap.float64Bits p)
                if isUndefined integer then
                    JsHeap.throwValue (rangeError (JsHeap.stringLiteral "BigInt requires an integral Number"))
                else integer
            else bigIntError JsHeap.IteratorIntrinsic.errorTypePrototype (JsHeap.stringLiteral "Cannot convert value to BigInt")

        and bigIntConstructor (_thisArg: JsHeap.Value) (value: JsHeap.Value) =
            toBigInt value true

        and bigIntWidth (bits: JsHeap.Value) =
            let f = JsHeap.float64Bits bits
            if isNaNBits f then 0L
            elif not (isFiniteBits f) || Float.cmp f (Float.fromInt 9007199254740992L) >= 0L || Float.cmp f (Float.fromInt -1L) <= 0L then
                JsHeap.throwValue (rangeError (JsHeap.stringLiteral "Invalid BigInt bit count")) |> ignore
                0L
            else Float.toInt f

        and bigIntAsIntN (_thisArg: JsHeap.Value) (bits: JsHeap.Value) (value: JsHeap.Value) =
            let n = bigIntWidth bits
            JsHeap.bi_truncate (toBigInt value false) n true

        and bigIntAsUintN (_thisArg: JsHeap.Value) (bits: JsHeap.Value) (value: JsHeap.Value) =
            let n = bigIntWidth bits
            JsHeap.bi_truncate (toBigInt value false) n false

        and bigIntValueOf (thisArg: JsHeap.Value) =
            if JsHeap.kind thisArg = JsHeap.ValueKind.bigint then thisArg
            else bigIntError JsHeap.IteratorIntrinsic.errorTypePrototype (JsHeap.stringLiteral "Expected a BigInt receiver")

        and bigIntToString (thisArg: JsHeap.Value) (radix: JsHeap.Value) =
            let v = bigIntValueOf thisArg
            let r = if isUndefined radix then 10L else integerArgument radix
            if r < 2L || r > 36L then
                JsHeap.throwValue (rangeError (JsHeap.stringLiteral "BigInt radix must be between 2 and 36"))
            else JsHeap.bi_string v r

        /// WhiteSpace and LineTerminator code units (StrWhiteSpaceChar).
        and isWhitespace (code: int64) =
            code = 32L || (code >= 9L && code <= 13L) || code = 160L || code = 5760L
            || (code >= 8192L && code <= 8202L) || code = 8232L || code = 8233L
            || code = 8239L || code = 8287L || code = 12288L || code = 65279L

        and digitValue (code: int64) =
            if code >= 48L && code <= 57L then code - 48L else -1L

        and hasInfinityAt (text: JsHeap.Value) (len: int64) (pos: int64) =
            pos + 7L < len
            && JsHeap.stringCharCodeAt text pos = 73L
            && JsHeap.stringCharCodeAt text (pos + 1L) = 110L
            && JsHeap.stringCharCodeAt text (pos + 2L) = 102L
            && JsHeap.stringCharCodeAt text (pos + 3L) = 105L
            && JsHeap.stringCharCodeAt text (pos + 4L) = 110L
            && JsHeap.stringCharCodeAt text (pos + 5L) = 105L
            && JsHeap.stringCharCodeAt text (pos + 6L) = 116L
            && JsHeap.stringCharCodeAt text (pos + 7L) = 121L

        and parseFloatValue (_thisArg: JsHeap.Value) (value: JsHeap.Value) =
            let text = JsHeap.toString value
            let len = JsHeap.stringLength text
            let mutable i = 0L
            while i < len && isWhitespace (JsHeap.stringCharCodeAt text i) do
                i <- i + 1L

            let mutable sign = 1L
            if i < len then
                let c = JsHeap.stringCharCodeAt text i
                if c = 45L then
                    sign <- -1L
                    i <- i + 1L
                elif c = 43L then
                    i <- i + 1L

            if hasInfinityAt text len i then
                if sign < 0L then
                    JsHeap.numberFromFloat64Bits -4503599627370496L
                else
                    JsHeap.numberFromFloat64Bits 9218868437227405312L
            else
                // Collect up to 18 significant decimal digits so values like
                // "0.30000000000000004" round-trip without truncating past 15 digits.
                let mutable sigVal = 0L
                let mutable sigDigits = 0L
                let mutable sawNonZero = false
                let mutable expAdj = 0L
                let mutable valid = false
                while i < len do
                    let d = digitValue (JsHeap.stringCharCodeAt text i)
                    if d >= 0L then
                        valid <- true
                        if not sawNonZero then
                            if d > 0L then
                                sawNonZero <- true
                                sigVal <- d
                                sigDigits <- 1L
                        elif sigDigits < 18L then
                            sigVal <- sigVal * 10L + d
                            sigDigits <- sigDigits + 1L
                        else
                            expAdj <- expAdj + 1L
                        i <- i + 1L
                    else
                        i <- i + len + 1L
                if i > len then
                    i <- i - len - 1L

                if i < len && JsHeap.stringCharCodeAt text i = 46L then
                    i <- i + 1L
                    while i < len do
                        let d = digitValue (JsHeap.stringCharCodeAt text i)
                        if d >= 0L then
                            valid <- true
                            if not sawNonZero then
                                expAdj <- expAdj - 1L
                                if d > 0L then
                                    sawNonZero <- true
                                    sigVal <- d
                                    sigDigits <- 1L
                            elif sigDigits < 18L then
                                sigVal <- sigVal * 10L + d
                                sigDigits <- sigDigits + 1L
                                expAdj <- expAdj - 1L
                            i <- i + 1L
                        else
                            i <- i + len + 1L
                    if i > len then
                        i <- i - len - 1L

                if not valid then
                    JsHeap.numberFromFloat64Bits 9221120237041090560L
                else
                    let mutable expTotal = expAdj
                    if i < len then
                        let marker = JsHeap.stringCharCodeAt text i
                        if marker = 101L || marker = 69L then
                            let expStart = i
                            let mutable j = i + 1L
                            let mutable expSign = 1L
                            if j < len then
                                let sc = JsHeap.stringCharCodeAt text j
                                if sc = 45L then
                                    expSign <- -1L
                                    j <- j + 1L
                                elif sc = 43L then
                                    j <- j + 1L
                            let mutable expValid = false
                            let mutable expValue = 0L
                            while j < len do
                                let d = digitValue (JsHeap.stringCharCodeAt text j)
                                if d >= 0L then
                                    if expValue < 10000L then
                                        expValue <- expValue * 10L + d
                                    expValid <- true
                                    j <- j + 1L
                                else
                                    j <- len
                            if expValid then
                                i <- j
                                if expSign > 0L then
                                    expTotal <- expTotal + expValue
                                else
                                    expTotal <- expTotal - expValue
                            else
                                i <- expStart

                    let mutable result = 0L
                    if sigVal = 0L then
                        result <- 0L
                    elif expTotal > 325L then
                        result <- 9218868437227405312L
                    elif expTotal < -345L then
                        result <- 0L
                    else
                        let mutable r = Float.fromInt sigVal
                        let absExp = if expTotal < 0L then -expTotal else expTotal
                        // Apply powers of 10 via exponentiation by squaring (single
                        // exact division/multiplication for |exp| <= 22).
                        let mutable p10 = Float.fromInt 1L
                        let mutable base10 = Float.fromInt 10L
                        let mutable rem = absExp
                        while rem > 0L do
                            if (rem &&& 1L) <> 0L then
                                p10 <- Float.mul p10 base10
                            rem <- rem >>> 1
                            if rem > 0L then
                                base10 <- Float.mul base10 base10
                        if expTotal > 0L then
                            result <- Float.mul r p10
                        elif expTotal < 0L then
                            result <- Float.div r p10
                        else
                            result <- r

                    if sign < 0L then
                        // Flip the sign bit: 0 - result would lose the sign of a zero.
                        result <- result ^^^ 0x8000000000000000L
                    JsHeap.numberFromFloat64Bits result

        and parseIntValue (_thisArg: JsHeap.Value) (value: JsHeap.Value) (radix: JsHeap.Value) =
            // Leading StrWhiteSpaceChar (the full Unicode set) is skipped here; the digit
            // parser below only knows the ASCII ones.
            let input = JsHeap.toString value
            let inputLength = JsHeap.stringLength input
            let mutable start = 0L
            while start < inputLength && isWhitespace (JsHeap.stringCharCodeAt input start) do
                start <- start + 1L
            let text = if start = 0L then input else JsHeap.stringSlice input start (inputLength - start)
            if isUndefined radix then
                JsHeap.parseIntValue text
            else
                let r = Float.toInt (JsHeap.float64Bits radix)
                if r = 0L then
                    JsHeap.parseIntValue text
                else
                    JsHeap.parseIntRadixValue text (JsHeap.int r)

        and globalIsNaN (_thisArg: JsHeap.Value) (value: JsHeap.Value) =
            JsHeap.bool (isNaNBits (JsHeap.float64Bits value))

        and globalIsFinite (_thisArg: JsHeap.Value) (value: JsHeap.Value) =
            JsHeap.bool (isFiniteBits (JsHeap.float64Bits value))

        and publishValue (globalObj: JsHeap.Value) (name: JsHeap.Name) (value: JsHeap.Value) =
            JsHeap.defineOwnData globalObj name value |> ignore
            JsHeap.setGlobal name value |> ignore
            value

        let globalObj = JsHeap.globalThis()
        let oldNumberCtor = JsHeap.get globalObj (JsHeap.nameLiteral "Number")
        let numberProto = JsHeap.get oldNumberCtor (JsHeap.nameLiteral "prototype")

        let parseFloatFn = JsHeap.functionValue parseFloatValue (JsHeap.nameLiteral "parseFloat")
        let parseIntFn = JsHeap.functionValue parseIntValue (JsHeap.nameLiteral "parseInt")
        let globalIsNaNFn = JsHeap.functionValue globalIsNaN (JsHeap.nameLiteral "isNaN")
        let globalIsFiniteFn = JsHeap.functionValue globalIsFinite (JsHeap.nameLiteral "isFinite")

        publishValue globalObj (JsHeap.nameLiteral "parseFloat") parseFloatFn |> ignore
        publishValue globalObj (JsHeap.nameLiteral "parseInt") parseIntFn |> ignore
        publishValue globalObj (JsHeap.nameLiteral "isNaN") globalIsNaNFn |> ignore
        publishValue globalObj (JsHeap.nameLiteral "isFinite") globalIsFiniteFn |> ignore

        let numberCtor = JsHeap.constructorValue numberConstructor (JsHeap.nameLiteral "Number")
        if not (isUndefinedOrNull numberProto) then
            JsObjectDef.ofValue<NumberConstructorBrand> numberCtor
            |> JsObjectDef.defineProperty
                (JsHeap.nameLiteral "prototype")
                numberProto
                false
                false
                false
            |> JsObjectDef.defineFrozen (JsHeap.nameLiteral "NaN") (JsHeap.numberFromFloat64Bits 9221120237041090560L)
            |> JsObjectDef.defineFrozen (JsHeap.nameLiteral "POSITIVE_INFINITY") (JsHeap.numberFromFloat64Bits 9218868437227405312L)
            |> JsObjectDef.defineFrozen (JsHeap.nameLiteral "NEGATIVE_INFINITY") (JsHeap.numberFromFloat64Bits -4503599627370496L)
            |> JsObjectDef.defineFrozen (JsHeap.nameLiteral "MAX_VALUE") (JsHeap.numberFromFloat64Bits 9218868437227405311L)
            |> JsObjectDef.defineFrozen (JsHeap.nameLiteral "MIN_VALUE") (JsHeap.numberFromFloat64Bits 1L)
            |> JsObjectDef.defineFrozen (JsHeap.nameLiteral "MAX_SAFE_INTEGER") (JsHeap.numberFromFloat64Bits 4845873199050653695L)
            |> JsObjectDef.defineFrozen (JsHeap.nameLiteral "MIN_SAFE_INTEGER") (JsHeap.numberFromFloat64Bits -4377498837804122113L)
            |> JsObjectDef.defineFrozen (JsHeap.nameLiteral "EPSILON") (JsHeap.numberFromFloat64Bits 4372995238176751616L)
            |> JsObjectDef.defineProperty (JsHeap.nameLiteral "parseFloat") parseFloatFn true false true
            |> JsObjectDef.defineProperty (JsHeap.nameLiteral "parseInt") parseIntFn true false true
            |> JsObjectDef.defineNamedMethod
                (JsHeap.nameLiteral "isNaN")
                (JsHeap.nameLiteral "Number.isNaN")
                numberIsNaN
            |> JsObjectDef.defineNamedMethod
                (JsHeap.nameLiteral "isFinite")
                (JsHeap.nameLiteral "Number.isFinite")
                numberIsFinite
            |> JsObjectDef.defineNamedMethod
                (JsHeap.nameLiteral "isInteger")
                (JsHeap.nameLiteral "Number.isInteger")
                numberIsInteger
            |> JsObjectDef.defineNamedMethod
                (JsHeap.nameLiteral "isSafeInteger")
                (JsHeap.nameLiteral "Number.isSafeInteger")
                numberIsSafeInteger
            |> JsObjectDef.value
            |> ignore

            JsObjectDef.ofValue<NumberPrototypeBrand> numberProto
            |> JsObjectDef.defineProperty
                (JsHeap.nameLiteral "constructor")
                numberCtor
                true
                false
                true
            |> JsObjectDef.defineNamedMethod
                (JsHeap.nameLiteral "toString")
                (JsHeap.nameLiteral "Number.prototype.toString")
                numberToString
            |> JsObjectDef.defineNamedMethod
                (JsHeap.nameLiteral "toLocaleString")
                (JsHeap.nameLiteral "Number.prototype.toLocaleString")
                numberToLocaleString
            |> JsObjectDef.defineNamedMethod
                (JsHeap.nameLiteral "toFixed")
                (JsHeap.nameLiteral "Number.prototype.toFixed")
                numberToFixed
            |> JsObjectDef.defineNamedMethod
                (JsHeap.nameLiteral "toPrecision")
                (JsHeap.nameLiteral "Number.prototype.toPrecision")
                numberToPrecision
            |> JsObjectDef.defineNamedMethod
                (JsHeap.nameLiteral "toExponential")
                (JsHeap.nameLiteral "Number.prototype.toExponential")
                numberToExponential
            |> JsObjectDef.defineNamedMethod
                (JsHeap.nameLiteral "valueOf")
                (JsHeap.nameLiteral "Number.prototype.valueOf")
                numberValueOf
            |> JsObjectDef.value
            |> ignore

            publishValue globalObj (JsHeap.nameLiteral "Number") numberCtor |> ignore

        let objectCtor = JsHeap.get globalObj (JsHeap.nameLiteral "Object")
        let objectProto = JsHeap.get objectCtor (JsHeap.nameLiteral "prototype")
        let bigIntProto =
            if isUndefinedOrNull objectProto then
                JsHeap.newObject()
            else
                JsHeap.newObjectWithPrototype objectProto
        JsHeap.runtimeContextSet JsHeap.RuntimeContextSlot.bigIntPrototype bigIntProto |> ignore
        let bigIntCtor = JsHeap.functionValue bigIntConstructor (JsHeap.nameLiteral "BigInt")
        JsObjectDef.ofValue<BigIntConstructorBrand> bigIntCtor
        |> JsObjectDef.defineProperty
            (JsHeap.nameLiteral "prototype")
            bigIntProto
            false
            false
            false
        |> JsObjectDef.defineNamedMethod
            (JsHeap.nameLiteral "asIntN")
            (JsHeap.nameLiteral "BigInt.asIntN")
            bigIntAsIntN
        |> JsObjectDef.defineNamedMethod
            (JsHeap.nameLiteral "asUintN")
            (JsHeap.nameLiteral "BigInt.asUintN")
            bigIntAsUintN
        |> JsObjectDef.value
        |> ignore

        JsObjectDef.ofValue<BigIntPrototypeBrand> bigIntProto
        |> JsObjectDef.defineProperty
            (JsHeap.nameLiteral "constructor")
            bigIntCtor
            true
            false
            true
        |> JsObjectDef.defineNamedMethod
            (JsHeap.nameLiteral "toString")
            (JsHeap.nameLiteral "BigInt.prototype.toString")
            bigIntToString
        |> JsObjectDef.defineNamedMethod
            (JsHeap.nameLiteral "valueOf")
            (JsHeap.nameLiteral "BigInt.prototype.valueOf")
            bigIntValueOf
        // BigInt.prototype[@@toStringTag]: "BigInt", configurable.
        |> JsObjectDef.defineProperty (JsHeap.nameLiteral "@@3") (JsHeap.stringLiteral "BigInt") false false true
        |> JsObjectDef.value
        |> ignore

        publishValue globalObj (JsHeap.nameLiteral "BigInt") bigIntCtor |> ignore

        publishValue globalObj (JsHeap.nameLiteral "NaN") (JsHeap.numberFromFloat64Bits 9221120237041090560L) |> ignore
        publishValue globalObj (JsHeap.nameLiteral "Infinity") (JsHeap.numberFromFloat64Bits 9218868437227405312L) |> ignore

        JsHeap.undefined()
    @>
