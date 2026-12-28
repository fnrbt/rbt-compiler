/// Front-end language features run natively (front end -> HighLang -> LowIR -> native code, in
/// SemispaceRuntime with a NativeFuncTable; no JS runtime): conditional compilation symbols
/// (TypedFrontend.defines), exceptions, units of measure and string literals.
///
/// A handler that matches an exception by TYPE (`| Bad code ->`, `:? T`) tests the exception's type
/// chain with `fsharp_string_contains` (a native runtime builtin, NativeBuiltins) against a string
/// literal (a literal area at heap offset 8, SemispaceRuntime.compileAndRunNativeWithLiterals).
module TestNative.FrontendLanguageTests

open System
open System.IO
open Js.IR
open Js.IR.Types
open Js.Runtime

module HL = Js.IR.HighLang
module TL = Rbt.Compiler.FSharpFrontend.TypedLower
module TF = Rbt.Compiler.FSharpFrontend.TypedFrontend

/// name, defines, source lines (after `module`), argument, expected `main` result.
let private cases : (string * string list * string list * int64 * int64) list =
    [ "#if with the symbol defined",
      [ "WIDE"; "OTHER" ],
      [ "#if WIDE"
        "type Addr = int64"
        "let width = 8"
        "#else"
        "type Addr = int"
        "let width = 4"
        "#endif"
        "let main (x: int) : int = width * 10 + int (Unchecked.defaultof<Addr>) + 1" ],
      0L, 81L
      "#if with the symbol not defined",
      [],
      [ "#if WIDE"
        "let width = 8"
        "#else"
        "let width = 4"
        "#endif"
        "let main (x: int) : int = width" ],
      0L, 4L
      "large shared match target receives each edge's binding and preserves guards and mutable captures",
      [],
      [ yield "let make seed ="
        yield "    let mutable checks = 0"
        yield "    let mutable total = seed"
        yield "    let dispatch (a:int) (b:int) ="
        yield "        match a,b with"
        yield "        | (x,0) | (0,x) when (checks <- checks + 1; x > 0) ->"
        yield "            let mutable s = 0"
        for _ in 1..100 do yield "            s <- s + x"
        yield "            total <- total + s"
        yield "            total + checks"
        for i in 1..8 do yield sprintf "        | %d, _ -> -%d" i i
        yield "        | _ -> checks"
        yield "    dispatch"
        yield "let main (seed:int) ="
        yield "    let f = make seed"
        yield "    f 2 0 + f 0 3 + f 0 (-1) + f 9 9" ],
      5L, 719L
      "interface dispatch through mixed generic objects preserves identity, fields and globals",
      [],
      [ "type ICounter ="
        "    abstract Add: int -> unit"
        "    abstract Read: unit -> int"
        "let mutable calls = 0"
        "type Counter<'T>(v: 'T, f: 'T -> int) ="
        "    let mutable offset = 0"
        "    interface ICounter with"
        "        member _.Add n = calls <- calls + 1; offset <- offset + n"
        "        member _.Read() = f v + offset"
        "let main (x: int) ="
        "    let a = Counter(x, fun v -> v)"
        "    let b = Counter(\"abc\", fun v -> v.Length)"
        "    let counters = [| a :> ICounter; b :> ICounter |]"
        "    for c in counters do c.Add 2"
        "    calls * 100 + (a :> ICounter).Read() * 10 + counters.[1].Read()" ],
      4L, 265L
      "constructor callback captures recursive self without overwriting its interface tag",
      [],
      [ "type Sink = abstract Fire: int -> int"
        "type Target(value: int, register: (unit -> Sink) -> unit) as self ="
        "    do register (fun () -> self :> Sink)"
        "    member this.Focus() = this :> Sink"
        "    interface Sink with"
        "        member _.Fire key = value + key"
        "let main (x: int) ="
        "    let get: (unit -> Sink) ref = ref (fun () -> failwith \"not set\")"
        "    let target = Target(x, fun f -> get.Value <- f)"
        "    let saved = get.Value"
        "    try target.Focus().Fire(38) * 10 + (saved ()).Fire(2)"
        "    with :? System.NotSupportedException -> -1" ],
      4L, 426L
      "default equality comparer: scalar, NaN, record and reference array",
      [],
      [ "open System.Collections.Generic"
        "type Pair = { A: int; B: int }"
        "let same (a: 'T) b = EqualityComparer<'T>.Default.Equals(a, b)"
        "let main (x: int) ="
        "    let a = { A = x; B = 42 }"
        "    if same a { A = x; B = 42 } && same nan nan && not (same x 0)"
        "       && not (same [| x |] [| x |]) then 1 else 0" ],
      1L, 1L
      "ordered keys: projection effects, equal arrays and first representative",
      [],
      [ "let main (x: int) ="
        "    let mutable visits = 0"
        "    let project i = visits <- visits * 10 + i; [| i % 3 |]"
        "    let keys = [| [| x |]; [| 1 |]; [| x |] |]"
        "    let unique = Array.distinct keys"
        "    let counts = List.countBy project [2; 1; 5; 3; 4]"
        "    keys.[0].[0] <- 7"
        "    if unique = [| [| 7 |]; [| 1 |] |] && counts = [([| 2 |],2); ([| 1 |],2); ([| 0 |],1)]"
        "    then visits else -1" ],
      2L, 21534L
      "ordered keys: wide hash collisions, float NaNs and signed zero",
      [],
      [ "let main (x: int) ="
        "    let a = int64 x"
        "    let b = a + 4294967297L"
        "    let keys = [| b; a; b; b; a |]"
        "    let floats = [nan; 0.; nan; -0.]"
        "    if Array.distinct keys = [| b; a |] && List.countBy id (Array.toList keys) = [(b,3); (a,2)]"
        "       && List.length (List.distinct floats) = 3"
        "       && (Array.countBy id (List.toArray floats) |> Array.map snd) = [| 1; 2; 1 |]"
        "    then 1 else 0" ],
      2L, 1L
      "ordered keys: colliding custom equality keeps the first key",
      [],
      [ "[<CustomEquality; NoComparison>]"
        "type Key ="
        "    { Id: int; Index: int }"
        "    override a.GetHashCode() = 5"
        "    override a.Equals(b:obj) = match b with | :? Key as k -> a.Id = k.Id | _ -> false"
        "let main (x: int) ="
        "    let keys = Array.init (3*x) (fun i -> { Id = i % x; Index = i })"
        "    let distinct = Array.distinct keys"
        "    let counts = List.countBy id (Array.toList keys)"
        "    let mutable i = 0"
        "    for (key,count) in counts do"
        "        if key.Index = i && distinct.[i].Index = i && count = 3 then i <- i + 1"
        "    i" ],
      23L, 23L
      "ordered keys: rehash and collect while projecting record keys",
      [],
      [ "type Key = { Value: int; Prefix: string }"
        "let main (x: int) ="
        "    let project i = { Value = i % x; Prefix = System.String(Array.create 100 'k') }"
        "    let items = Array.init (x * 40) id |> Array.toList"
        "    let counts = List.countBy project items"
        "    let mutable i = 0"
        "    for (key,count) in counts do"
        "        if key.Value = i && count = 40 && key.Prefix.Length = 100 then i <- i + 1"
        "    i" ],
      257L, 257L
      "unit callback property is invoked and reads constructor globals",
      [],
      [ "let seed = ref 7"
        "type Node() ="
        "    let initial = seed.Value"
        "    member val Run: unit -> unit = ignore with get, set"
        "    member _.Initial = initial"
        "let main (x: int) ="
        "    let node = Node()"
        "    let answer = ref 1"
        "    node.Run <- fun () -> answer.Value <- node.Initial + x"
        "    node.Run ()"
        "    answer.Value" ],
      5L, 12L
      "resize array grows, shifts and clears without losing aliases or boxed values",
      [],
      [ "let main (x: int) ="
        "    let a = ResizeArray<float>()"
        "    let b = a"
        "    for i = 0 to x do a.Add(float i + 0.25)"
        "    b.RemoveRange(2, 5)"
        "    b.[0] <- b.[2]"
        "    let answer = b.Count + int (a.[0] * 4.0)"
        "    a.Clear()"
        "    b.Add(0.5)"
        "    answer + a.Count" ],
      30L, 56L
      "floating remainder keeps the dividend sign and handles a very large quotient",
      [],
      [ "let main (x: int) ="
        "    let d = float x"
        "    let a = -7.25 % d"
        "    let b = 1.2676506002282294e30 % d"
        "    if a = -1.25 && b = 1.0 then 42 else 0" ],
      3L, 42L
      "class keys in a hash set survive collection and removed keys do not pin objects",
      [],
      [ "type Node(value: int) = member _.Value = value"
        "let main (x: int) ="
        "    let nodes = System.Collections.Generic.HashSet<Node>()"
        "    let keep = Node(x)"
        "    nodes.Add keep |> ignore"
        "    let mutable found = 0"
        "    for i = 0 to 14999 do"
        "        let other = Node(i)"
        "        if nodes.Add other && nodes.Remove other && nodes.Contains keep then found <- found + 1"
        "    found + nodes.Count" ],
      3L, 15001L
      "struct record update retains unmodified fields and leaves source unchanged",
      [],
      [ "[<Struct>]"
        "type Point = { X: float; Y: float }"
        "let main (x: int) ="
        "    let p = { X = float x; Y = 2.5 }"
        "    let q = { p with X = p.X + 10.0 }"
        "    int (q.X + q.Y + p.X + p.Y)" ],
      3L, 21L
      "StringBuilder indexes and joins mixed chunks after growing",
      [],
      [ "let main (x: int) ="
        "    let sb = System.Text.StringBuilder()"
        "    sb.Append(\"Åb\").Append('c').Append(\"def\").Append('g').Append(\"hi\") |> ignore"
        "    if sb.Length = 9 && sb.[4] = 'e' && sb.[6] = 'g' && sb.ToString() = \"Åbcdefghi\" then x else 0" ],
      11L, 11L
      "Unicode category, invariant case and non-overlapping replacement",
      [],
      [ "let main (x: int) ="
        "    let s = \"abé𐐨aaaa\".Replace(\"aa\", \"ø\").Replace('b', 'Z')"
        "    let u = s.ToUpperInvariant()"
        "    if System.Char.IsWhiteSpace '\\u2003' && System.Char.IsDigit '٣'"
        "       && System.Char.ToUpperInvariant 'ø' = 'Ø' && u = \"AZÉ𐐀ØØ\""
        "       && u.ToLowerInvariant() = \"azé𐐨øø\" then x else 0" ],
      42L, 42L
      "Replace removes with null and rejects empty or null searches",
      [],
      [ "let main (x: int) ="
        "    let removed = \"abcabc\".Replace(\"ab\", null)"
        "    let fails (s: string) ="
        "        try \"test\".Replace(s, \"x\").Length"
        "        with"
        "        | :? System.ArgumentNullException -> 2"
        "        | :? System.ArgumentException -> 3"
        "    if removed = \"cc\" then fails null * 10 + fails \"\" else x" ],
      42L, 23L
      "a match returns a six-argument partial for a three-argument call",
      [],
      [ "type Parent = { Pixels: int64 }"
        "type State = { Parent: Parent option; Width: int }"
        "type Frame = { mutable Pixel: int }"
        "let blit (target: int64) stride bx0 by0 bx1 by1 x y (frame: Frame) ="
        "    frame.Pixel <- int target + stride + bx0 + by0 + bx1 + by1 + x + y"
        "let layer state bx0 by0 bx1 by1 ="
        "    match state.Parent with"
        "    | Some p -> blit p.Pixels (state.Width * 4) bx0 by0 bx1 by1"
        "    | None -> blit 7L 16 bx0 by0 bx1 by1"
        "let draw state x y frame = layer state 1 2 3 4 x y frame"
        "let main (x: int) ="
        "    let frame = { Pixel = 0 }"
        "    draw { Parent = Some { Pixels = 6L }; Width = x } 5 6 frame"
        "    let a = frame.Pixel"
        "    draw { Parent = None; Width = 3 } 7 8 frame"
        "    a * 100 + frame.Pixel" ],
      4L, 4348L
      "function array: saturated and staged calls preserve physical arity",
      [],
      [ "let invoke (fs: (int64 -> int -> int)[]) i = fs.[i] 5L 3"
        "let main (x: int) : int ="
        "    let mutable calls = 0"
        "    let fs = [| (fun a b -> int a * x + b); (fun a -> calls <- calls + 1; fun b -> int a - b) |]"
        "    let first = invoke fs 0"
        "    let second = invoke fs 1"
        "    first * 100 + second * 10 + calls" ],
      4L, 2321L
      "unknown applications snapshot arguments before invoking a staged closure",
      [],
      [ "let main (x: int) ="
        "    let mutable trace = 0"
        "    let mark n = trace <- trace * 10 + n; n"
        "    let fs = [| (fun a -> mark 4 |> ignore; fun b c -> a + b + c); (fun a b c -> a * b + c) |]"
        "    let a = fs.[mark 0] (mark 1) (mark 2) (mark 3)"
        "    let b = fs.[x] a 2 3"
        "    trace * 100 + b" ],
      1L, 123415L
      "parenthesized partial application enters the first closure before later arguments",
      [],
      [ "let main (x: int) ="
        "    let mutable trace = 0"
        "    let mark n = trace <- trace * 10 + n; n"
        "    let fs = [| (fun a -> mark 4 |> ignore; fun b c -> a + b + c); (fun a b c -> a * b + c) |]"
        "    let a = (fs.[mark 0] (mark 1)) (mark 2) (mark 3)"
        "    let b = fs.[x] a 2 3"
        "    trace * 100 + b" ],
      1L, 142315L
      "partial dispatch preserves wide integers and floats across distinct physical arities",
      [],
      [ "let partial (fs: (int -> int64 -> float -> int -> float)[]) i = fs.[i] 2 0x100000003L 1.5"
        "let main (x: int) ="
        "    let mutable calls = 0"
        "    let fs : (int -> int64 -> float -> int -> float)[] ="
        "        [| (fun a b c d -> float (a + int (b >>> 32) + d) + c);"
        "           (fun a -> calls <- calls + 1; fun b c d -> float (a + int (b >>> 32) + d) - c) |]"
        "    let f = partial fs 0"
        "    let g = partial fs 1"
        "    let before = calls"
        "    int (2.0 * f x) * 100 + int (2.0 * g x) * 10 + before" ],
      4L, 1811L
      "guarded alternatives preserve binding order, live captures and mutable writes",
      [],
      [ "type Choice = A of int * int | B of int * int | C of int * int"
        "let main (x: int) ="
        "    let mutable total = 0"
        "    let choose item ="
        "        match item with"
        "        | A (v, _) when v = 0 -> -1"
        "        | B (_, v) when v = 0 -> -2"
        "        | C (v, _) when v = 0 -> -3"
        "        | A (v, _) when v < 0 -> -4"
        "        | B (_, v) when v < 0 -> -5"
        "        | C (v, _) when v < 0 -> -6"
        "        | A (v, _) when v > 10 -> -7"
        "        | A (v, unused) | B (unused, v) | C (v, unused) ->"
        "            for i in 1 .. 10 do"
        "                total <- total + v * x + i"
        "                total <- total - i + (v * v + x) % 7"
        "                total <- total + (v + x + i) % 3"
        "            total"
        "    let a = choose (A (1, 88))"
        "    let b = choose (B (99, 2))"
        "    let c = choose (C (3, 77))"
        "    a + b + c + total" ],
      2L, 791L
      "failwith caught by try/with",
      [],
      [ "let check (n: int) = if n > 3 then failwith \"too big\" else n"
        "let main (x: int) : int ="
        "    let a = try check x with _ -> -1"
        "    let b = try check 1 with _ -> -1"
        "    a * 10 + b" ],
      5L, -9L
      "a handler runs after a deep raise and the program continues",
      [],
      [ "let rec deep (n: int) : int = if n = 0 then failwith \"bottom\" else 1 + deep (n - 1)"
        "let main (x: int) : int ="
        "    let mutable caught = 0"
        "    for i in 1 .. x do"
        "        try deep i |> ignore with _ -> caught <- caught + 1"
        "    caught" ],
      50L, 50L
      "try/finally runs the finalizer on both paths",
      [],
      [ "let main (x: int) : int ="
        "    let mutable log = 0"
        "    let guarded (n: int) ="
        "        try"
        "            try (if n > 0 then failwith \"boom\" else n)"
        "            finally log <- log + 1"
        "        with _ -> -1"
        "    let a = guarded 1"
        "    let b = guarded 0"
        "    log * 100 + a * 10 + b" ],
      0L, 190L
      "units of measure take the shape of their numeric type",
      [],
      [ "[<Measure>] type kva"
        "[<Measure>] type bufh"
        "[<Measure>] type m"
        "type KPtr = int64<kva>"
        "let kptrOf (raw: int64) : KPtr = raw * 1L<kva>"
        "let kAdd (k: KPtr) (off: int) : KPtr = kptrOf (int64 k + int64 off)"
        "let scale (d: float<m>) : float<m> = d * 2.0"
        "let main (x: int) : int ="
        "    let k = kAdd (kptrOf (int64 x)) 0x10000"
        "    let big = kAdd (kptrOf 0x1_0000_0000L) 5"
        "    let h : int<bufh> = 3<bufh>"
        "    int (int64 k) + int ((int64 big) >>> 32) + int h + int (float (scale 1.5<m>))" ],
      7L, 65550L
      // Handlers that match by type test the exception's chain of type names (a string literal,
      // `|Full.Name|`) with fsharp_string_contains: native runtime builtins plus the literal area.
      "a handler matches an F# exception by type",
      [],
      [ "exception Bad of int"
        "exception Other of string"
        "let f (n: int) = if n < 0 then raise (Bad (-n)) else n * 2"
        "let main (x: int) : int = try f x with | Other _ -> 1000 | Bad code -> code + 100" ],
      -7L, 107L
      "an inner handler lets an exception of another type through",
      [],
      [ "exception Inner of int"
        "exception Outer of int"
        "let g (n: int) : int = if n > 5 then raise (Outer n) else raise (Inner n)"
        "let h (n: int) = try g n with | Inner v -> v + 1"
        "let main (x: int) : int = (try h x with | Outer v -> v * 10) + (try h 2 with | Outer _ -> -1)" ],
      9L, 93L
      "a :? type test on a .NET exception",
      [],
      [ "let main (x: int) : int ="
        "    let r1 = try (if x > 0 then invalidArg \"x\" \"bad\" else 0) with | :? System.ArgumentException -> 7 | _ -> 9"
        "    let r2 = try failwith \"no\" with | :? System.ArgumentException -> 7 | _ -> 9"
        "    r1 * 10 + r2" ],
      1L, 79L
      // .NET integer division: x / 0 and x % 0 throw DivideByZeroException, MIN / -1 and
      // MIN % -1 throw OverflowException at int32 and int64; both are ArithmeticExceptions.
      "int32 division: divide by zero and MIN / -1 throw the .NET exceptions",
      [],
      [ "let main (x: int) : int ="
        "    let mn = System.Int32.MinValue + x"
        "    let m1 = x - 1"
        "    let a = try 7 / x with :? System.DivideByZeroException -> 1 | _ -> 9"
        "    let b = try 7 % x with :? System.DivideByZeroException -> 2 | _ -> 9"
        "    let c = try mn / m1 with :? System.OverflowException -> 3 | _ -> 9"
        "    let d = try mn % m1 with :? System.OverflowException -> 4 | _ -> 9"
        "    let e = try 7 / x with :? System.ArithmeticException -> 5 | _ -> 9"
        "    let f = -7 / (x + 2) + 10"
        "    let g = -7 % (x + 2) + 3"
        "    let h = (if mn / (x + 2) = -1073741824 && (mn + 1) / m1 = System.Int32.MaxValue then 1 else 0)"
        "    a * 10000000 + b * 1000000 + c * 100000 + d * 10000 + e * 1000 + f * 100 + g * 10 + h" ],
      0L, 12345721L
      "int64 and unsigned division: divide by zero and MIN / -1 throw the .NET exceptions",
      [],
      [ "let main (x: int) : int ="
        "    let z = int64 x"
        "    let mn = System.Int64.MinValue + z"
        "    let m1 = z - 1L"
        "    let a = try int (7L / z) with :? System.DivideByZeroException -> 1 | _ -> 9"
        "    let b = try int (7L % z) with :? System.DivideByZeroException -> 2 | _ -> 9"
        "    let c = try int (mn / m1) with :? System.OverflowException -> 3 | _ -> 9"
        "    let d = try int (mn % m1) with :? System.OverflowException -> 4 | _ -> 9"
        "    let u = uint32 x"
        "    let e = try int (7u / u) with :? System.DivideByZeroException -> 5 | _ -> 9"
        "    let f = try int (7UL % uint64 u) with :? System.DivideByZeroException -> 6 | _ -> 9"
        "    let s = -128y + sbyte x"
        "    let g = (if s / (sbyte x - 1y) = -128y && s % (sbyte x - 1y) = 0y then 7 else 0)"
        "    let h = try int (7y / sbyte x) with :? System.DivideByZeroException -> 8 | _ -> 9"
        "    a * 10000000 + b * 1000000 + c * 100000 + d * 10000 + e * 1000 + f * 100 + g * 10 + h" ],
      0L, 12345678L
      // str_char_unchecked: the UTF-16 code unit, no bounds check (lowered by the front end).
      "str_char_unchecked reads UTF-16 code units",
      [],
      [ "type CompilerIntrinsicAttribute(name: string) ="
        "    inherit System.Attribute()"
        "[<CompilerIntrinsic(\"str_char_unchecked\")>]"
        "let strCharUnchecked (s: string) (i: int) : int = 0"
        "let main (x: int) : int ="
        "    let s = (if x > 0 then \"Az\" else \"\") + \"\u00e9\u20ac\""
        "    let mutable acc = 0"
        "    for i in 0 .. s.Length - 1 do acc <- acc * 7 + strCharUnchecked s i"
        "    acc" ],
      1L, 38268L
      "generic locals: nested recursion, partial applications and multiple representations",
      [],
      [ "let main (x: int) ="
        "    let mutable count = 0"
        "    let same a b = count <- count + 1; a = b"
        "    let rec insert x xs ="
        "        match xs with [] -> [x] | h::t -> if x <= h then x::xs else h::insert x t"
        "    let rec sort xs = match xs with [] -> [] | h::t -> insert h (sort t)"
        "    let check = same (\"a\" + (if x = 1 then \"b\" else \"c\"))"
        "    let sorted = sort [5;3;8;1;9;2;7;4;6;10]"
        "    if check \"ab\" && same 7 sorted.[6] && same sorted [1;2;3;4;5;6;7;8;9;10] then count else -1" ],
      1L, 3L
      "string literals, concatenation and equality",
      [],
      [ "let greet (n: string) = \"hello \" + n"
        "let main (x: int) : int ="
        "    let a = greet \"os\""
        "    let b = (if x > 0 then \"hello \" else \"bye \") + \"os\""
        "    (if a = \"hello os\" then 100 else 0) + (if a = b then 10 else 0) + (if a = greet \"OS\" then 5 else 0) + a.Length" ],
      1L, 118L
      // String(char[]) and Substring: QuoteLang Str.create / Str.sub natively, many collections.
      "String(char[]) and Substring across collections",
      [],
      [ "let main (x: int) : int ="
        "    let src = System.String(Array.init 1000 (fun i -> char (97 + i % 10)))"
        "    let mutable prev = src.Substring(0, 900)"
        "    let mutable ps = 0"
        "    let mutable bad = 0"
        "    for i in 0 .. 2999 do"
        "        let t = src.Substring(i % 7, 890 + i % 11)"
        "        if prev.Length < 890 || src.IndexOf(prev) <> ps then bad <- bad + 1"
        "        let c = System.String(Array.create (100 + i % 300) 'z')"
        "        if c.Length <> 100 + i % 300 || c.IndexOf(\"a\") <> -1 then bad <- bad + 1"
        "        prev <- t"
        "        ps <- i % 7"
        "    bad * 1000 + src.Length + x" ],
      1L, 1001L ]

let private runCase (dir: string) (index: int) (defines: string list) (source: string) (arg: int64) : int64 =
    let path = Path.Combine(dir, sprintf "lang%d.fs" index)
    File.WriteAllText(path, source)
    TL.setSourcePaths [ path ]
    TF.defines <- defines
    try
        let main = TL.buildEntryMain "main" [ HL.Lit(HL.LInt arg) ]
        use table = new NativeFuncTable.NativeFuncTable(1024)
        // String literals go to a literal area at heap offset 8, as in an AOT image.
        let pool = Js.Native.AotFrontDoor.LiteralPool(8L, Js.QuoteLang.TypedPtr.StringObject.encode)
        let savedLow, savedCps = LowerToLowIR.allocPermanentString, CpsEmit.allocPermanentString
        LowerToLowIR.allocPermanentString <- pool.Intern
        CpsEmit.allocPermanentString <- pool.Intern
        let low =
            try
                NativeFuncTable.withLoweringHooks table (fun () ->
                    let m : HL.Module = HighLangOptimize.optimizeModule { Main = main }
                    let cps = Pipeline.compile m
                    LowerToLowIR.lowerProgram (Linearity.linearizeProgram cps) false false)
            finally
                LowerToLowIR.allocPermanentString <- savedLow
                CpsEmit.allocPermanentString <- savedCps
        let runtimeBuiltins jit registry = NativeBuiltins.compileJit (Js.Asm.Backend.current ()) jit registry
        let result, _, _ =
            SemispaceRuntime.compileAndRunNativeWithLiterals (1 <<< 20) true None BuiltinRegistry.empty runtimeBuiltins pool.Bytes table low
        // `main` returns an int: only the low 32 bits of the register are its value.
        int64 (int32 result)
    finally
        TF.defines <- []

let runAll () : int =
    printfn "\n  Front-end language features -> native (defines, exceptions)"
    let dir = Path.Combine(AppContext.BaseDirectory, sprintf "language-cases-%d" Environment.ProcessId)
    Directory.CreateDirectory dir |> ignore
    try
        cases
        |> List.mapi (fun i (name, defines, lines, arg, expected) ->
            try
                let source = sprintf "module Lang%d\n%s\n" i (String.concat "\n" lines)
                let got = runCase dir i defines source arg
                if got = expected then
                    printfn "  PASS: %s (main %d = %d)" name arg got
                    0
                else
                    printfn "  FAIL: %s: main %d = %d, expected %d" name arg got expected
                    1
            with ex ->
                printfn "  FAIL: %s: %s" name (ex.Message.Split('\n').[0])
                1)
        |> List.sum
    finally
        try Directory.Delete(dir, true) with _ -> ()
