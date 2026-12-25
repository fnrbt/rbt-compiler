/// Typed F# front end -> HighLang -> LowIR -> native code, run in SemispaceRuntime with a
/// NativeFuncTable: no JS runtime involved. Each case is a small F# file with a `main : int -> int`.
module TestNative.FrontendNativeTests

open System
open System.IO
open Js.IR
open Js.IR.Types
open Js.Runtime
open Js.IR.CompileTarget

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
      3L, 4L
      // Arrays: allocated by the native runtime builtins (NativeBuiltins + FSharp NativeRuntime).
      "int array of a run-time length",
      String.concat "\n"
        [ "module C6"
          "let main (x: int) : int ="
          "    let a : int[] = Array.zeroCreate (x * 10)"
          "    for i in 0 .. a.Length - 1 do a.[i] <- i * i"
          "    let mutable s = 0"
          "    for v in a do s <- s + v"
          "    s + a.Length"
          "" ],
      3L, 8585L
      "array of references, byte array, int64 array",
      String.concat "\n"
        [ "module C7"
          "type P = { X: int; Y: int }"
          "let main (x: int) : int ="
          "    let ps : P[] = Array.zeroCreate (x + 20)"
          "    for i in 0 .. ps.Length - 1 do ps.[i] <- { X = i; Y = 2 * i }"
          "    let bs : byte[] = Array.zeroCreate (x + 300)"
          "    for i in 0 .. bs.Length - 1 do bs.[i] <- byte i"
          "    let ls : int64[] = Array.create (x + 4) 0x1_0000_0001L"
          "    let mutable s = 0"
          "    for p in ps do s <- s + p.X + p.Y"
          "    for b in bs do s <- s + int b"
          "    for l in ls do s <- s + int (l >>> 32) + int (l &&& 0xFFL)"
          "    s + ps.Length + bs.Length + ls.Length"
          "" ],
      2L, 34710L
      "arrays across collections (1 MiB semispaces)",
      String.concat "\n"
        [ "module C8"
          "type Node = { V: int; Next: int[] }"
          "let main (x: int) : int ="
          "    let keep : Node[] = Array.zeroCreate 64"
          "    let mutable total = 0"
          "    for round in 0 .. 2000 do"
          "        let a : int[] = Array.zeroCreate (100 + x)"
          "        a.[0] <- round"
          "        let n = { V = round; Next = a }"
          "        keep.[round % 64] <- n"
          "        let junk : byte[] = Array.zeroCreate 1000"
          "        junk.[999] <- 1uy"
          "        total <- total + int junk.[999]"
          "    for n in keep do total <- total + n.V + n.Next.[0] + n.Next.Length"
          "    total"
          "" ],
      1L, 260433L ]

let private lowerSource (dir: string) (index: int) (source: string) (arg: int64) (table: NativeFuncTable.NativeFuncTable) (tableSymbol: string option) =
    let path = Path.Combine(dir, sprintf "case%d.fs" index)
    File.WriteAllText(path, source)
    TL.setSourcePaths [ path ]
    let main = TL.buildEntryMain "main" [ HL.Lit(HL.LInt arg) ]
    NativeFuncTable.withLoweringHooks table (fun () ->
        let saved = LowerToLowIR.funcTableSymbol
        LowerToLowIR.funcTableSymbol <- tableSymbol
        try
            let m : HL.Module = HighLangOptimize.optimizeModule { Main = main }
            let cps = Pipeline.compile m
            LowerToLowIR.lowerProgram (Linearity.linearizeProgram cps) false false
        finally
            LowerToLowIR.funcTableSymbol <- saved)

let private runCase (dir: string) (index: int) (source: string) (arg: int64) : int64 =
    use table = new NativeFuncTable.NativeFuncTable(1024)
    let low = lowerSource dir index source arg table None
    let runtimeBuiltins jit registry = NativeBuiltins.compileJit (Js.Asm.Backend.current ()) jit registry
    let result, _, _ =
        SemispaceRuntime.compileAndRunNativeWith (1 <<< 20) true None BuiltinRegistry.empty runtimeBuiltins table low
    result

/// Closure calls through a symbolic table base (`funcTableSymbol`): run in the JIT with the symbol
/// resolved by the host, and compiled AOT, where the base must become an Abs64 relocation.
let private symbolicTableCases (dir: string) : int =
    let source = "module C9\nlet apply (f: int -> int) (v: int) = f v + 1\nlet main (x: int) : int = apply (fun y -> y * 3) x + apply (fun y -> y + x) 100\n"
    let sym = "__rbt_functable"
    let mutable failures = 0
    let check name ok detail =
        if ok then printfn "  PASS: %s" name
        else
            printfn "  FAIL: %s: %s" name detail
            failures <- failures + 1
    try
        use table = new NativeFuncTable.NativeFuncTable(1024)
        let low = lowerSource dir 90 source 5L table (Some sym)
        let savedResolver = LowCodeGen.getJitSymbolResolver ()
        LowCodeGen.setJitSymbolResolver (fun name -> if name = sym then Some table.BaseAddress else None)
        let result =
            try
                let r, _, _ = SemispaceRuntime.compileAndRunNative (1 <<< 20) true None BuiltinRegistry.empty table low
                r
            finally
                LowCodeGen.setJitSymbolResolver savedResolver
        check "closures through a symbolic table base (JIT, resolved symbol)" (result = 122L) (sprintf "main 5 = %d, expected 122" result)
        let opts : LowCodeGen.AotCompileOptions =
            { Target = { Arch = Js.Asm.Target.current; Gc = GcPolicy.semispaceCheney; Link = AotSymbolic }
              ExportedSymbols = Set.ofList [ "<main>" ]; ExternalBuiltinSymbols = Map.empty
              GcTrampolineSymbol = Some "rt_gc"; HeapExhaustedSymbol = Some "rt_oom"; OldAllocSymbol = None
              DropUnreachableFunctions = false; NoAllocSysVExports = [] }
        let m = LowCodeGen.compileProgramToAotModule BuiltinRegistry.empty low false opts
        let tableRelocs = m.Relocations |> Array.filter (fun r -> r.Symbol = sym)
        check "closure calls reference the table symbol in AOT code (Abs64)"
            (tableRelocs.Length > 0 && tableRelocs |> Array.forall (fun r -> r.Kind = Js.Asm.AotObject.Abs64))
            (sprintf "%d relocations to %s (kinds %A)" tableRelocs.Length sym (tableRelocs |> Array.map (fun r -> r.Kind)))
        // The JIT's call-target guard reads its executable-interval table at fixed process
        // addresses; AOT code must not embed them (a booted image faults on the first closure call).
        let contains (needle: byte[]) =
            let t = m.Text
            seq { 0 .. t.Length - needle.Length } |> Seq.exists (fun i -> Array.forall2 (=) needle t.[i .. i + needle.Length - 1])
        let jitAddrs = [ Js.Asm.Jit.JitCompiler.ExecIntervalCountAddress; Js.Asm.Jit.JitCompiler.ExecIntervalTableAddress ]
        check "AOT closure calls embed no JIT exec-interval table address"
            (not (jitAddrs |> List.exists (fun a -> contains (BitConverter.GetBytes(int64 a)))))
            "found a movabs of the JIT's exec-interval count/table address in AOT text"
        // An exception no catch frame takes, in AOT code: no JIT throw-diagnostic address, and the
        // abort path is a trap (a kernel reports it), not a return with a made-up value.
        use divTable = new NativeFuncTable.NativeFuncTable(1024)
        let divLow = lowerSource dir 93 "module C11\nlet main (x: int) : int = 1000 / x\n" 5L divTable (Some sym)
        let dm = LowCodeGen.compileProgramToAotModule BuiltinRegistry.empty divLow false opts
        let dcontains (needle: byte[]) =
            let t = dm.Text
            seq { 0 .. t.Length - needle.Length } |> Seq.exists (fun i -> Array.forall2 (=) needle t.[i .. i + needle.Length - 1])
        let twu = Js.Asm.Memory.StableAlloc.ThrowWithUnwindCountAddress
        check "AOT throws embed no JIT throw-diagnostic address"
            (not ([ 0L; 8L; 24L; 32L; 40L ] |> List.exists (fun o -> dcontains (BitConverter.GetBytes(twu + o)))))
            "found the JIT's throw-with-unwind counter address in AOT text"
        check "an uncaught AOT throw (x / 0) ends in a trap (ud2)"
            (dcontains [| 0x0Fuy; 0x0Buy |])
            "no ud2 in the AOT text of `1000 / x`"
        use plain = new NativeFuncTable.NativeFuncTable(1024)
        let failed =
            try
                SemispaceRuntime.compileAndRunNative (1 <<< 20) true None BuiltinRegistry.empty plain
                    (lowerSource dir 92 source 5L plain (Some "__rbt_unknown_symbol"))
                |> ignore
                false
            with ex -> ex.Message.Contains "__rbt_unknown_symbol" || (ex.InnerException <> null && ex.InnerException.Message.Contains "__rbt_unknown_symbol")
        check "an unresolved table symbol fails in the JIT with the symbol's name" failed "no error naming the symbol"
    with ex ->
        check "symbolic table base" false (ex.Message.Split('\n').[0])
    failures

/// Self tail calls run in constant stack, as in .NET (F# compiles them to loops): 1e6 levels
/// on a 16 MiB thread, where a real call per level (64 bytes or more) would need 64 MiB.
let private selfTailCases (dir: string) : int =
    let cases =
        [ "top-level let rec, 1e6 levels",
          "module T1\nlet rec count (n: int64) (acc: int64) : int64 = if n = 0L then acc else count (n - 1L) (acc + 1L)\nlet main (x: int64) : int64 = count x 0L\n",
          1000000L, 1000000L
          "local let rec capturing a value, through if/elif branches, 1e6 levels",
          "module T2\nlet main (x: int64) : int64 =\n    let k = x / 1000000L\n    let rec go (i: int64) (s: int64) =\n        if i = 0L then s\n        elif i % 2L = 0L then go (i - 1L) (s + k)\n        else go (i - 1L) (s + 2L * k)\n    go x 0L\n",
          1000000L, 1500000L
          "list build and match-driven sum (allocation and collections across the loop)",
          "module T3\nlet rec build (n: int64) (acc: int64 list) = if n = 0L then acc else build (n - 1L) (n :: acc)\nlet rec sum (l: int64 list) (acc: int64) = match l with [] -> acc | h :: t -> sum t (acc + h)\nlet main (x: int64) : int64 =\n    let mutable total = 0L\n    for _ in 1 .. 20 do total <- total + sum (build x []) 0L\n    total\n",
          5000L, 20L * 5000L * 5001L / 2L
          "a non-tail self call still recurses (depth 1000)",
          "module T4\nlet rec depth (n: int64) : int64 = if n = 0L then 0L else 1L + depth (n - 1L)\nlet main (x: int64) : int64 = depth x\n",
          1000L, 1000L ]
    let mutable failures = 0
    cases |> List.iteri (fun i (name, source, arg, expected) ->
        let mutable outcome = Error "did not run"
        let t =
            System.Threading.Thread(
                (fun () -> outcome <- (try Ok(runCase dir (200 + i) source arg) with ex -> Error(ex.Message.Split('\n').[0]))),
                16 <<< 20)
        t.Start()
        t.Join()
        match outcome with
        | Ok got when got = expected -> printfn "  PASS: self tail calls: %s (main %d = %d)" name arg got
        | Ok got ->
            printfn "  FAIL: self tail calls: %s: main %d = %d, expected %d" name arg got expected
            failures <- failures + 1
        | Error msg ->
            printfn "  FAIL: self tail calls: %s: %s" name msg
            failures <- failures + 1)
    failures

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
        |> (+) (symbolicTableCases dir)
        |> (+) (selfTailCases dir)
    finally
        try Directory.Delete(dir, true) with _ -> ()
