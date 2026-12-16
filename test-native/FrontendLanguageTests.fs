/// Front-end language features run natively (front end -> HighLang -> LowIR -> native code, in
/// SemispaceRuntime with a NativeFuncTable; no JS runtime): conditional compilation symbols
/// (TypedFrontend.defines).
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
      0L, 4L ]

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
    printfn "\n  Front-end language features -> native (defines)"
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
