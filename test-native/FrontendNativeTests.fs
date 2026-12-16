/// Typed F# front end -> HighLang -> LowIR -> native code, run in SemispaceRuntime with a
/// NativeFuncTable: no JS runtime involved. Each case is a small F# file with a `main : int -> int`.
module TestNative.FrontendNativeTests

open System
open System.IO
open Js.IR
open Js.IR.Types
open Js.Runtime

module HL = Js.IR.HighLang
module TL = Rbt.Compiler.FSharpFrontend.TypedLower

let private cases : (string * string * int64 * int64) list =
    [ "direct recursion",
      "module C1\nlet rec sumTo (n: int) = if n = 0 then 0 else n + sumTo (n - 1)\nlet main (x: int) : int = sumTo x\n",
      5L, 15L
      "tail recursion with two parameters",
      "module C2\nlet rec countDown (n: int) (acc: int) = if n = 0 then acc else countDown (n - 1) (acc + 2)\nlet main (x: int) : int = countDown x 0\n",
      5L, 10L
      "closures through the function table",
      "module C3\nlet apply (f: int -> int) (v: int) = f v + 1\nlet main (x: int) : int = apply (fun y -> y * 3) x + apply (fun y -> y + x) 100\n",
      5L, 122L
      "unions, records, lists, int32 wrap-around, captured mutable",
      String.concat "\n"
        [ "module C4"
          "type Shape = | Circle of int | Rect of int * int"
          "type Acc = { mutable Sum: int; Count: int }"
          "let area s = match s with | Circle r -> 3 * r * r | Rect (w, h) -> w * h"
          "let rec fib n = if n < 2 then n else fib (n - 1) + fib (n - 2)"
          "let main (x: int) : int ="
          "    let shapes = [ Circle 2; Rect (3, 4); Circle x ]"
          "    let mutable total = 0"
          "    for s in shapes do total <- total + area s"
          "    let acc = { Sum = 0; Count = 3 }"
          "    let mutable i = 0"
          "    while i < 10 do"
          "        acc.Sum <- acc.Sum + i"
          "        i <- i + 1"
          "    let mutable captured = 5"
          "    let bump () = captured <- captured + 1"
          "    bump (); bump ()"
          "    let wrap = 0x7FFFFFFF + x"
          "    total + acc.Sum + fib 10 + captured + (if wrap < 0 then 1000 else 0)"
          "" ],
      4L, 1179L
      "captured mutable int64",
      "module C5\nlet main (x: int) : int =\n    let mutable big = 0x1_0000_0000L\n    let add () = big <- big + int64 x\n    add ()\n    int (big >>> 32) + int (big &&& 0xFFL)\n",
      3L, 4L ]

let private runCase (dir: string) (index: int) (source: string) (arg: int64) : int64 =
    let path = Path.Combine(dir, sprintf "case%d.fs" index)
    File.WriteAllText(path, source)
    TL.setSourcePaths [ path ]
    let main = TL.buildEntryMain "main" [ HL.Lit(HL.LInt arg) ]
    use table = new NativeFuncTable.NativeFuncTable(1024)
    let low =
        NativeFuncTable.withLoweringHooks table (fun () ->
            let m : HL.Module = HighLangOptimize.optimizeModule { Main = main }
            let cps = Pipeline.compile m
            LowerToLowIR.lowerProgram (Linearity.linearizeProgram cps) false false)
    let result, _, _ = SemispaceRuntime.compileAndRunNative (1 <<< 20) true None BuiltinRegistry.empty table low
    result

/// Compile one F# source file through the front end and run its `main` natively with `arg`.
let runSource (label: string) (source: string) (arg: int64) : int64 =
    let dir = Path.Combine(AppContext.BaseDirectory, sprintf "frontend-%s-%d" label Environment.ProcessId)
    Directory.CreateDirectory dir |> ignore
    try runCase dir 0 source arg
    finally try Directory.Delete(dir, true) with _ -> ()

let runAll () : int =
    printfn "\n  Front end -> native (SemispaceRuntime + NativeFuncTable)"
    let dir = Path.Combine(AppContext.BaseDirectory, sprintf "frontend-cases-%d" Environment.ProcessId)
    Directory.CreateDirectory dir |> ignore
    try
        cases
        |> List.mapi (fun i (name, source, arg, expected) ->
            try
                let got = runCase dir i source arg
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
