/// Front-end language features run natively (front end -> HighLang -> LowIR -> native code, in
/// SemispaceRuntime with a NativeFuncTable; no JS runtime): conditional compilation symbols
/// (TypedFrontend.defines), exceptions, and units of measure.
///
/// Not covered yet: a handler that matches an exception by TYPE (`| Bad code ->`, `:? T`). It tests
/// the exception's type chain with the runtime builtin `fsharp_string_contains`, which only the JS
/// runtime provides so far (natively: "Invalid primop: LowBuiltin fsharp_string_contains").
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
      7L, 65550L ]

let private runCase (dir: string) (index: int) (defines: string list) (source: string) (arg: int64) : int64 =
    let path = Path.Combine(dir, sprintf "lang%d.fs" index)
    File.WriteAllText(path, source)
    TL.setSourcePaths [ path ]
    TF.defines <- defines
    try
        let main = TL.buildEntryMain "main" [ HL.Lit(HL.LInt arg) ]
        use table = new NativeFuncTable.NativeFuncTable(1024)
        let low =
            NativeFuncTable.withLoweringHooks table (fun () ->
                let m : HL.Module = HighLangOptimize.optimizeModule { Main = main }
                let cps = Pipeline.compile m
                LowerToLowIR.lowerProgram (Linearity.linearizeProgram cps) false false)
        let result, _, _ = SemispaceRuntime.compileAndRunNative (1 <<< 20) true None BuiltinRegistry.empty table low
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
