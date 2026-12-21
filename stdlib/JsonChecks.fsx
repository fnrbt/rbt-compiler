#load "Json.fs"

open System
open System.Text
open System.Text.Json
open Rbt.Stdlib.Json

let mutable passed = 0

let fail msg = failwithf "FAIL: %s" msg

let assertTrue cond msg =
    if not cond then fail msg
    passed <- passed + 1

let assertEq expected actual msg =
    if expected <> actual then
        fail (sprintf "%s: expected %A, got %A" msg expected actual)
    passed <- passed + 1

let assertDoubleBits expected actual msg =
    let eb = BitConverter.DoubleToInt64Bits expected
    let ab = BitConverter.DoubleToInt64Bits actual
    if eb <> ab then
        fail (sprintf "%s: expected %g (0x%016x), got %g (0x%016x)" msg expected eb actual ab)
    passed <- passed + 1

// Compare a parsed JsonValue deeply against a System.Text.Json.JsonElement.
let rec assertMatchesElement (path: string) (el: JsonElement) (jv: JsonValue) =
    match el.ValueKind, jv with
    | JsonValueKind.Null, Null -> passed <- passed + 1
    | JsonValueKind.True, Bool true -> passed <- passed + 1
    | JsonValueKind.False, Bool false -> passed <- passed + 1
    | JsonValueKind.Number, Number f ->
        let expected = el.GetDouble()
        assertDoubleBits expected f (path + " number")
    | JsonValueKind.String, String s ->
        assertEq (el.GetString()) s (path + " string")
    | JsonValueKind.Array, Array items ->
        let arr = [| for x in el.EnumerateArray() -> x |]
        assertEq arr.Length items.Length (path + " array length")
        for i = 0 to arr.Length - 1 do
            assertMatchesElement (sprintf "%s[%d]" path i) arr.[i] items.[i]
    | JsonValueKind.Object, Object fields ->
        let props = [| for p in el.EnumerateObject() -> (p.Name, p.Value) |]
        assertEq props.Length fields.Length (path + " object length")
        let fieldArr = List.toArray fields
        for i = 0 to props.Length - 1 do
            let (ek, ev) = props.[i]
            let (ak, av) = fieldArr.[i]
            assertEq ek ak (sprintf "%s.%s key" path ek)
            assertMatchesElement (sprintf "%s.%s" path ek) ev av
    | kind, other ->
        fail (sprintf "%s: mismatch between JsonValueKind.%A and %A" path kind other)

let private stjOpts =
    let mutable o = JsonDocumentOptions()
    o.MaxDepth <- 128
    o

let assertMatchesStj (json: string) =
    use doc = JsonDocument.Parse(json, stjOpts)
    match parse json with
    | Error e -> fail (sprintf "parse failed on valid JSON %A: %s" json e)
    | Ok jv ->
        assertMatchesElement "$" doc.RootElement jv
        // Also verify UTF-8 path matches.
        let utf8 = Encoding.UTF8.GetBytes(json)
        match parseUtf8 utf8 with
        | Error e -> fail (sprintf "parseUtf8 failed on valid JSON %A: %s" json e)
        | Ok jv2 ->
            assertMatchesElement "$utf8" doc.RootElement jv2
            // Verify stringify -> parse round-trip matches System.Text.Json.
            let serialized = stringify jv
            use doc2 = JsonDocument.Parse(serialized, stjOpts)
            assertMatchesElement "$roundtrip" doc2.RootElement jv
            match parse serialized with
            | Error e -> fail (sprintf "re-parse failed on %A (from %A): %s" serialized json e)
            | Ok jv3 ->
                assertMatchesElement "$roundtrip-self" doc.RootElement jv3
            // Verify toUtf8 -> parseUtf8 round-trip.
            let encoded = toUtf8 jv
            match parseUtf8 encoded with
            | Error e -> fail (sprintf "parseUtf8(toUtf8) failed on %A: %s" json e)
            | Ok jv4 ->
                assertMatchesElement "$utf8-roundtrip" doc.RootElement jv4

let assertParseError (json: string) (label: string) =
    match parse json with
    | Ok v -> fail (sprintf "expected parse Error for %s (%A), got Ok %A" label json v)
    | Error _ -> passed <- passed + 1

let assertUtf8Error (bytes: byte[]) (label: string) =
    match parseUtf8 bytes with
    | Ok v -> fail (sprintf "expected parseUtf8 Error for %s, got Ok %A" label v)
    | Error _ -> passed <- passed + 1

// ---------------------------------------------------------------------------
// 1. Valid JSON differential tests against System.Text.Json
// ---------------------------------------------------------------------------

let validSamples = [
    "null"
    "true"
    "false"
    " \t\r\n null \r\n\t "
    "\"\""
    "\"hello world\""
    "\"a\\\"b\\\\c\\/d\\be\\ff\\ng\\rh\\ti\""
    "\"\\u0041\\u0042\\u0043\\u00e9\\u4e2d\\u0000\\u001f\\u007f\""
    "\"\\u00aB\\u00Cd\\u00Ef\""
    "\"\\uD83D\\uDE00\""             // grinning face emoji via escape
    "\"\\ud83d\\ude80 rocket\""      // lowercase surrogate escape
    "\"😀🎉🚀🌍\""                   // raw UTF-8 emoji
    "\"café naïve 日本語 한국어 العربية\""
    "\"\\uD800\\uDC00\""             // min supplementary code point U+10000
    "\"\\uDBFF\\uDFFF\""             // max Unicode code point U+10FFFF
    "[]"
    "{}"
    "[1, 2, 3, null, true, false, \"x\", {}, []]"
    "[[[]]]"
    """{"a":1,"b":[true,false,null],"c":{"d":"e\nf\t\"g\\h"},"empty":{},"arr":[]}"""
    """{"unicode_key_\u00e9": "\uD83D\uDCBB", "nested": [{"k": [1,2,3]}]}"""
    // Numbers
    "0"
    "-0"
    "0.0"
    "-0.0"
    "1"
    "-1"
    "42"
    "-42"
    "1234567890"
    "9007199254740991"    // 2^53 - 1
    "-9007199254740991"
    "9007199254740992"    // 2^53
    "9007199254740993"    // 2^53 + 1 (ties to even -> 2^53)
    "9007199254740994"    // 2^53 + 2
    "9007199254740995"    // 2^53 + 3 (ties to even -> 2^53 + 4)
    "3.141592653589793"
    "-2.718281828459045"
    "0.1"
    "0.2"
    "0.3"
    "0.0001"
    "0.00001"
    "1e0"
    "1E0"
    "1e+0"
    "1e-0"
    "-0e0"
    "-0e-10"
    "0.0e100"
    "1e20"
    "1e21"
    "1e22"
    "1e23"
    "1e-5"
    "1e-6"
    "1e-7"
    "1e-22"
    "1e-23"
    "1e-100"
    "1e100"
    "1e308"
    "-1e308"
    "1.7976931348623157e+308"        // Double.MaxValue
    "-1.7976931348623157e+308"       // Double.MinValue
    "2.2250738585072014e-308"        // Min positive normal
    "2.225073858507201e-308"         // Max subnormal
    "5e-324"                         // Double.Epsilon (min positive subnormal)
    "4.9406564584124654e-324"
    "2.4703282292062327e-324"        // just below half of min subnormal -> 0
    "2.4703282292062328e-324"        // just above half of min subnormal -> 5e-324
    "1e-325"
    "-1e-325"
    "1e-400"
    "-1e-400"
    "1e-999999999999"
    "-1e-999999999999"
    "1234567890123456789012345678901234567890"
    "0.000000000000000000000000000000000123456789"
    ("1." + String.replicate 800 "0" + "1")
    ("0." + String.replicate 800 "0" + "5")
    ("1" + String.replicate 300 "0" + "." + String.replicate 50 "0" + "1")
    ("0." + String.replicate 50 "9" + "e1")
    "9.999999999999998"
    "9.999999999999999"
    "10.0"
    "100.0"
]

for sample in validSamples do
    assertMatchesStj sample

// Overflowing exponents parse to ±Infinity matching System.Text.Json, and serialize as null
for ovf in [ "1e309"; "-1e309"; "1e999999999999"; "-1e999999999999" ] do
    use doc = JsonDocument.Parse(ovf)
    match parse ovf with
    | Ok (Number f) ->
        assertDoubleBits (doc.RootElement.GetDouble()) f ("overflow " + ovf)
        assertEq "null" (stringify (Number f)) ("overflow stringify " + ovf)
    | other -> fail (sprintf "overflow %s got %A" ovf other)

// ---------------------------------------------------------------------------
// 2. Round-trip bit-exactness for interesting IEEE-754 double bit patterns
// ---------------------------------------------------------------------------

let specialDoubles = [
    0.0
    -0.0
    1.0
    -1.0
    Double.Epsilon
    -Double.Epsilon
    Double.MaxValue
    Double.MinValue
    BitConverter.Int64BitsToDouble 0x000FFFFFFFFFFFFFL  // max subnormal
    BitConverter.Int64BitsToDouble 0x0010000000000000L  // min normal
    BitConverter.Int64BitsToDouble 0x0010000000000001L  // min normal + 1 ulp
    BitConverter.Int64BitsToDouble 0x001FFFFFFFFFFFFFL  // max rawExp=1 normal
    BitConverter.Int64BitsToDouble 0x0020000000000000L  // min rawExp=2 normal
    BitConverter.Int64BitsToDouble 0x801BD101AFDF38E9L  // regression: rawExp=1 negative
    BitConverter.Int64BitsToDouble 0x3FEFFFFFFFFFFFFFL  // largest < 1.0
    BitConverter.Int64BitsToDouble 0x3FF0000000000001L  // smallest > 1.0
    BitConverter.Int64BitsToDouble 0x7FEFFFFFFFFFFFFEL  // MaxValue - 1 ulp
    Math.PI
    Math.E
    1.0 / 3.0
    1.0 / 7.0
    1.0 / 49.0
    1e-307
    1e-320
    1e-322
    1e-323
    1e307
    1e20
    1e21
    1e-4
    1e-5
    1e-6
    1e-7
    9999999999999999.0
    12345678901234568.0
]

for d in specialDoubles do
    let s = stringify (Number d)
    match parse s with
    | Error e -> fail (sprintf "round-trip parse failed for %g (%s): %s" d s e)
    | Ok (Number d2) -> assertDoubleBits d d2 (sprintf "double round-trip %g -> %s" d s)
    | Ok other -> fail (sprintf "expected Number, got %A" other)

// Deterministic PRNG sweep of random doubles across full exponent range
let rng = Random(20261220)
for _ = 1 to 2000 do
    let buf = Array.zeroCreate<byte> 8
    rng.NextBytes(buf)
    let raw = BitConverter.ToInt64(buf, 0)
    let d = BitConverter.Int64BitsToDouble(raw)
    if Double.IsFinite(d) then
        let s = stringify (Number d)
        match parse s with
        | Error e -> fail (sprintf "random double parse failed: %s (0x%016x)" e raw)
        | Ok (Number d2) -> assertDoubleBits d d2 (sprintf "random double %s" s)
        | Ok other -> fail (sprintf "expected Number, got %A" other)
        // Also verify against System.Text.Json
        use doc = JsonDocument.Parse(s)
        assertDoubleBits d (doc.RootElement.GetDouble()) (sprintf "random double STJ %s" s)

// NaN / Infinity / -Infinity serialize as null
assertEq "null" (stringify (Number Double.NaN)) "NaN -> null"
assertEq "null" (stringify (Number Double.PositiveInfinity)) "+Inf -> null"
assertEq "null" (stringify (Number Double.NegativeInfinity)) "-Inf -> null"

// Negative zero serializes as -0 and positive zero as 0
assertEq "-0" (stringify (Number -0.0)) "-0.0 -> -0"
assertEq "0" (stringify (Number 0.0)) "0.0 -> 0"

// ---------------------------------------------------------------------------
// 3. String escaping checks
// ---------------------------------------------------------------------------

let allControls = System.String([| for i in 0 .. 0x1F -> char i |])
let escapedControls = stringify (String allControls)
assertEq "\"\\u0000\\u0001\\u0002\\u0003\\u0004\\u0005\\u0006\\u0007\\b\\t\\n\\u000b\\f\\r\\u000e\\u000f\\u0010\\u0011\\u0012\\u0013\\u0014\\u0015\\u0016\\u0017\\u0018\\u0019\\u001a\\u001b\\u001c\\u001d\\u001e\\u001f\"" escapedControls "control chars escaping"
match parse escapedControls with
| Ok (String s) -> assertEq allControls s "control chars round-trip"
| other -> fail (sprintf "control chars round-trip got %A" other)

// Verify toUtf8 encodes surrogate pair 😀 (U+1F600) as exact UTF-8 F0 9F 98 80
let emojiBytes = toUtf8 (String "😀")
assertEq [| byte '"'; 0xF0uy; 0x9Fuy; 0x98uy; 0x80uy; byte '"' |] emojiBytes "emoji UTF-8 bytes"
assertEq (Ok (String "😀")) (parseUtf8 emojiBytes) "emoji UTF-8 round-trip"

// ---------------------------------------------------------------------------
// 4. Strict RFC 8259 rejection cases
// ---------------------------------------------------------------------------

let invalidCases = [
    null, "null input"
    "", "empty string"
    "   \t\r\n", "whitespace only"
    "undefined", "undefined"
    "NaN", "NaN"
    "Infinity", "Infinity"
    "-Infinity", "-Infinity"
    "tru", "truncated true"
    "fals", "truncated false"
    "nul", "truncated null"
    "True", "capitalized True"
    "FALSE", "uppercase FALSE"
    "NULL", "uppercase NULL"
    // Numbers
    "+1", "leading plus"
    "01", "leading zero"
    "00", "double zero"
    "-01", "negative leading zero"
    "-00", "negative double zero"
    "00.5", "leading zero with frac"
    ".5", "leading dot"
    "-.5", "negative leading dot"
    "1.", "trailing dot"
    "0.", "zero trailing dot"
    "1e", "empty exponent"
    "1E", "empty upper exponent"
    "1e+", "empty + exponent"
    "1e-", "empty - exponent"
    "1.e2", "dot before exponent"
    "-", "lone minus"
    "1_000", "underscore in number"
    "0x10", "hex number"
    // Trailing tokens
    "1 2", "trailing number"
    "true false", "trailing bool"
    "{} []", "trailing array"
    "\"a\"\"b\"", "trailing string"
    "1,", "trailing comma root"
    // Trailing commas
    "[1,]", "array trailing comma"
    "[1,2,]", "array trailing comma 2"
    "[,]", "array only comma"
    "[1,,2]", "array double comma"
    "{\"a\":1,}", "object trailing comma"
    "{,}", "object only comma"
    "{\"a\":1,,\"b\":2}", "object double comma"
    // Single quotes & unquoted keys
    "'hello'", "single quoted string"
    "{'a':1}", "single quoted key"
    "{a:1}", "unquoted key"
    // Comments
    "// comment\n1", "line comment before"
    "1 // comment", "line comment after"
    "/* comment */ 1", "block comment before"
    "{\"a\": /* c */ 1}", "block comment inside"
    // Non-RFC8259 whitespace
    "\u000b1", "vertical tab ws"
    "\u000c1", "form feed ws"
    "\u00A01", "nbsp ws"
    // Strings & escapes
    "\"unterminated", "unterminated string"
    "\"bad\\a\"", "invalid escape \\a"
    "\"bad\\x41\"", "invalid escape \\x41"
    "\"bad\\'\"", "invalid escape \\'"
    "\"bad\\0\"", "invalid escape \\0"
    "\"bad\\u123\"", "short unicode escape"
    "\"bad\\u123g\"", "non-hex unicode escape"
    "\"bad\\uD800\"", "lone high surrogate escape"
    "\"bad\\uDBFF\"", "lone high surrogate max escape"
    "\"bad\\uDC00\"", "lone low surrogate escape"
    "\"bad\\uDFFF\"", "lone low surrogate max escape"
    "\"bad\\uD800a\"", "high surrogate followed by char"
    "\"bad\\uD800\\u0041\"", "high surrogate followed by BMP escape"
    "\"bad\\uD800\\uD800\"", "two high surrogates"
    "\"bad\\uDC00\\uD800\"", "reversed surrogate pair"
    "\"a\u0000b\"", "unescaped NUL"
    "\"a\nb\"", "unescaped LF"
    "\"a\rb\"", "unescaped CR"
    "\"a\tb\"", "unescaped TAB"
    "\"a\u001fb\"", "unescaped 0x1F"
    // Raw lone surrogates
    ("\"" + string (char 0xD800) + "\""), "raw lone high surrogate"
    ("\"" + string (char 0xDC00) + "\""), "raw lone low surrogate"
    ("\"" + string (char 0xD800) + "x\""), "raw high surrogate before ascii"
    // Structural errors
    "[1 2]", "missing comma in array"
    "{\"a\" 1}", "missing colon in object"
    "{\"a\":1 \"b\":2}", "missing comma in object"
    "{\"a\":}", "missing object value"
    "[:1]", "colon in array"
    "{1:2}", "numeric object key"
    "[1,2", "unterminated array"
    "{\"a\":1", "unterminated object"
    "]", "stray ]"
    "}", "stray }"
]

for (bad, label) in invalidCases do
    assertParseError bad label

// ---------------------------------------------------------------------------
// 5. Max nesting depth 128 boundary (arrays and objects)
// ---------------------------------------------------------------------------

let nestArr n = String.replicate n "[" + String.replicate n "]"
let nestObj n = String.replicate n "{\"a\":" + "0" + String.replicate n "}"

assertMatchesStj (nestArr 127)
assertMatchesStj (nestArr 128)
assertParseError (nestArr 129) "array depth 129"
assertParseError (nestArr 500) "array depth 500"

assertMatchesStj (nestObj 127)
assertMatchesStj (nestObj 128)
assertParseError (nestObj 129) "object depth 129"

// Cross-check System.Text.Json agrees on depth 128 OK / 129 ERR
let mutable opts = JsonDocumentOptions()
opts.MaxDepth <- 128
do
    use _ = JsonDocument.Parse(nestArr 128, opts)
    passed <- passed + 1
let mutable stjRejected129 = false
try
    use _ = JsonDocument.Parse(nestArr 129, opts)
    ()
with :? JsonException ->
    stjRejected129 <- true
assertTrue stjRejected129 "STJ also rejects depth 129"

// ---------------------------------------------------------------------------
// 6. Strict UTF-8 decoding rejection cases
// ---------------------------------------------------------------------------

let utf8Invalid : (byte[] * string) list = [
    null, "null byte array"
    [| 0xEFuy; 0xBBuy; 0xBFuy; byte '1' |], "UTF-8 BOM"
    [| 0xEFuy; 0xBBuy; 0xBFuy |], "UTF-8 BOM only"
    [| byte '"'; 0x80uy; byte '"' |], "stray continuation byte"
    [| byte '"'; 0xC0uy; 0xAFuy; byte '"' |], "overlong 2-byte '/'"
    [| byte '"'; 0xC1uy; 0xBFuy; byte '"' |], "overlong 2-byte 0x7F"
    [| byte '"'; 0xE0uy; 0x80uy; 0xAFuy; byte '"' |], "overlong 3-byte '/'"
    [| byte '"'; 0xE0uy; 0x9Fuy; 0xBFuy; byte '"' |], "overlong 3-byte 0x7FF"
    [| byte '"'; 0xF0uy; 0x80uy; 0x80uy; 0xAFuy; byte '"' |], "overlong 4-byte '/'"
    [| byte '"'; 0xF0uy; 0x8Fuy; 0xBFuy; 0xBFuy; byte '"' |], "overlong 4-byte 0xFFFF"
    [| byte '"'; 0xEDuy; 0xA0uy; 0x80uy; byte '"' |], "UTF-8 encoded U+D800"
    [| byte '"'; 0xEDuy; 0xBFuy; 0xBFuy; byte '"' |], "UTF-8 encoded U+DFFF"
    [| byte '"'; 0xF4uy; 0x90uy; 0x80uy; 0x80uy; byte '"' |], "UTF-8 U+110000"
    [| byte '"'; 0xF5uy; 0x80uy; 0x80uy; 0x80uy; byte '"' |], "UTF-8 lead 0xF5"
    [| byte '"'; 0xFFuy; byte '"' |], "UTF-8 byte 0xFF"
    [| byte '"'; 0xC2uy |], "truncated 2-byte at EOF"
    [| byte '"'; 0xE2uy; 0x82uy |], "truncated 3-byte at EOF"
    [| byte '"'; 0xF0uy; 0x9Fuy; 0x98uy |], "truncated 4-byte at EOF"
    [| byte '"'; 0xC2uy; byte 'a'; byte '"' |], "invalid 2-byte continuation"
    [| byte '"'; 0xE2uy; 0x82uy; byte 'a'; byte '"' |], "invalid 3-byte continuation"
    [| byte '"'; 0xF0uy; 0x9Fuy; 0x98uy; byte 'a'; byte '"' |], "invalid 4-byte continuation"
]

for (bytes, label) in utf8Invalid do
    assertUtf8Error bytes label

// Valid boundary UTF-8 sequences: U+0080, U+07FF, U+0800, U+D7FF, U+E000, U+FFFF, U+10000, U+10FFFF
let validUtf8Bounds : (byte[] * string) list = [
    [| byte '"'; 0xC2uy; 0x80uy; byte '"' |], "\u0080"
    [| byte '"'; 0xDFuy; 0xBFuy; byte '"' |], "\u07FF"
    [| byte '"'; 0xE0uy; 0xA0uy; 0x80uy; byte '"' |], "\u0800"
    [| byte '"'; 0xEDuy; 0x9Fuy; 0xBFuy; byte '"' |], "\uD7FF"
    [| byte '"'; 0xEEuy; 0x80uy; 0x80uy; byte '"' |], "\uE000"
    [| byte '"'; 0xEFuy; 0xBFuy; 0xBFuy; byte '"' |], "\uFFFF"
    [| byte '"'; 0xF0uy; 0x90uy; 0x80uy; 0x80uy; byte '"' |], "\U00010000"
    [| byte '"'; 0xF4uy; 0x8Fuy; 0xBFuy; 0xBFuy; byte '"' |], "\U0010FFFF"
]

for (bytes, expected) in validUtf8Bounds do
    assertEq (Ok (String expected)) (parseUtf8 bytes) (sprintf "valid UTF-8 bound %A" expected)
    assertEq bytes (toUtf8 (String expected)) (sprintf "toUtf8 bound %A" expected)

// ---------------------------------------------------------------------------
// 7. Accessors
// ---------------------------------------------------------------------------

let sampleObj =
    match parse """{"s":"hi","b":true,"i":42,"neg":-7,"frac":3.5,"big":9007199254740992,"tooBig32":2147483648,"maxInt64Edge":9223372036854775808,"arr":[1,2],"strs":["a","b"],"mix":["a",1],"obj":{"x":1}}""" with
    | Ok v -> v
    | Error e -> fail e

assertEq (Some (String "hi")) (tryProp "s" sampleObj) "tryProp hit"
assertEq None (tryProp "missing" sampleObj) "tryProp miss"
assertEq None (tryProp "s" (Array [])) "tryProp non-object"
assertEq (Some "hi") (tryProp "s" sampleObj |> Option.bind tryString) "tryString"
assertEq None (tryString Null) "tryString non-string"
assertEq (Some true) (tryProp "b" sampleObj |> Option.bind tryBool) "tryBool"
assertEq None (tryBool (Number 1.0)) "tryBool non-bool"
assertEq (Some 42) (tryProp "i" sampleObj |> Option.bind tryInt) "tryInt"
assertEq (Some -7) (tryProp "neg" sampleObj |> Option.bind tryInt) "tryInt neg"
assertEq (Some 0) (tryInt (Number -0.0)) "tryInt -0.0"
assertEq (Some Int32.MinValue) (tryInt (Number (float Int32.MinValue))) "tryInt MinValue"
assertEq (Some Int32.MaxValue) (tryInt (Number (float Int32.MaxValue))) "tryInt MaxValue"
assertEq None (tryInt (Number 3.5)) "tryInt frac"
assertEq None (tryInt (Number 2147483648.0)) "tryInt > MaxValue"
assertEq None (tryInt (Number -2147483649.0)) "tryInt < MinValue"
assertEq None (tryInt (Number Double.NaN)) "tryInt NaN"
assertEq None (tryInt (Number Double.PositiveInfinity)) "tryInt +Inf"
assertEq (Some 9007199254740992L) (tryProp "big" sampleObj |> Option.bind tryInt64) "tryInt64 2^53"
assertEq (Some Int64.MinValue) (tryInt64 (Number -9223372036854775808.0)) "tryInt64 MinValue"
assertEq None (tryInt64 (Number 9223372036854775808.0)) "tryInt64 2^63 rejected"
assertEq None (tryInt64 (Number 1.5)) "tryInt64 frac"
assertEq None (tryInt64 (Number Double.NegativeInfinity)) "tryInt64 -Inf"
assertEq (Some 3.5) (tryProp "frac" sampleObj |> Option.bind tryFloat) "tryFloat"
assertEq None (tryFloat (String "3.5")) "tryFloat non-number"
assertEq (Some [Number 1.0; Number 2.0]) (tryProp "arr" sampleObj |> Option.bind tryArray) "tryArray"
assertEq None (tryArray Null) "tryArray non-array"
assertEq (Some [("x", Number 1.0)]) (tryProp "obj" sampleObj |> Option.bind tryObject) "tryObject"
assertEq None (tryObject (Array [])) "tryObject non-object"
assertEq (Some ["a"; "b"]) (tryProp "strs" sampleObj |> Option.bind tryStringList) "tryStringList valid"
assertEq (Some []) (tryStringList (Array [])) "tryStringList empty"
assertEq None (tryProp "mix" sampleObj |> Option.bind tryStringList) "tryStringList mixed"
assertEq None (tryStringList Null) "tryStringList non-array"

printfn "PASS: %d JSON differential checks passed against System.Text.Json" passed
