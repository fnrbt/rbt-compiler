/// The JS-free runtime builtins (compiler/Runtime/NativeBuiltins.fs, compiler/FSharp/FSharpNativeRuntime.fs):
/// called from HighLang programs run natively in SemispaceRuntime, and compiled into an AOT module.
module TestNative.NativeBuiltinsTests

open System
open System.Runtime.InteropServices
open Js.IR
open Js.IR.Types
open Js.IR.CompileTarget
open Js.Runtime

module HL = Js.IR.HighLang

let private lit (n: int64) = HL.Lit(HL.LInt n)

/// Compile `main` (a HighLang expression) with the installed runtime packs and run it natively.
let private run (main: HL.Expr) : int64 =
    use table = new NativeFuncTable.NativeFuncTable(64)
    let low =
        NativeFuncTable.withLoweringHooks table (fun () ->
            let cps = Pipeline.compile { Main = main }
            LowerToLowIR.lowerProgram (Linearity.linearizeProgram cps) false false)
    let runtimeBuiltins jit registry = NativeBuiltins.compileJit (Js.Asm.Backend.current ()) jit registry
    let result, _, _ =
        SemispaceRuntime.compileAndRunNativeWith (1 <<< 20) true None BuiltinRegistry.empty runtimeBuiltins table low
    result

let private check (name: string) (ok: bool) (detail: string) =
    if ok then
        printfn "  PASS: %s" name
        0
    else
        printfn "  FAIL: %s: %s" name detail
        1

let runAll () : int =
    printfn "\n  Native runtime builtins (NativeBuiltins + FSharp NativeRuntime)"
    let mutable failures = 0
    let fail n = failures <- failures + n
    try
        let opts : LowCodeGen.AotCompileOptions =
            { Target = { Arch = Js.Asm.Target.current; Gc = GcPolicy.semispaceCheney; Link = AotSymbolic }
              ExportedSymbols = Set.empty
              ExternalBuiltinSymbols = Map.empty
              GcTrampolineSymbol = Some "rt_gc"
              HeapExhaustedSymbol = Some "rt_oom"
              OldAllocSymbol = None
              DropUnreachableFunctions = false }
        let m = NativeBuiltins.compileAot "fsharp-runtime" opts
        let exported = m.Symbols |> Array.filter (fun s -> s.IsExported) |> Array.map (fun s -> s.Name) |> Set.ofArray
        let wanted =
            [ "heap_slots_alloc"; "heap_bytes_alloc"; "fsharp_array_alloc_root"; "fsharp_array_alloc_raw"
              "fsharp_byte_array_alloc" ]
        let externals = m.Relocations |> Array.map (fun r -> r.Symbol) |> Set.ofArray
        let missing = wanted |> List.filter (fun n -> not (exported.Contains n))
        fail (check "AOT runtime module exports every builtin, no <main>, only rt_* externals"
                  (missing.IsEmpty && not (exported.Contains "<main>")
                   && externals |> Set.forall (fun s -> s = "rt_gc" || s = "rt_oom" || m.Symbols |> Array.exists (fun d -> d.Name = s)))
                  (sprintf "missing %A, exported %A, externals %A" missing exported externals))
    with ex ->
        fail (check "AOT runtime module" false (ex.Message.Split('\n').[0]))
    try
        // A front-end program that allocates arrays, compiled AOT: its array builtins are external
        // symbols, and a runtime module built for exactly those roots defines and exports them.
        let dir = IO.Path.Combine(AppContext.BaseDirectory, sprintf "native-builtins-%d" Environment.ProcessId)
        IO.Directory.CreateDirectory dir |> ignore
        try
            let path = IO.Path.Combine(dir, "aot.fs")
            IO.File.WriteAllText(path, "module A1\ntype P = { X: int }\nlet main (x: int) : int =\n    let a : int[] = Array.zeroCreate (x + 20)\n    let ps : P[] = Array.zeroCreate (x + 20)\n    let bs : byte[] = Array.zeroCreate (x + 20)\n    a.Length + ps.Length + bs.Length\n")
            Rbt.Compiler.FSharpFrontend.TypedLower.setSourcePaths [ path ]
            let main = Rbt.Compiler.FSharpFrontend.TypedLower.buildEntryMain "main" [ lit 1L ]
            use table = new NativeFuncTable.NativeFuncTable(64)
            let low =
                NativeFuncTable.withLoweringHooks table (fun () ->
                    let cps = Pipeline.compile (HighLangOptimize.optimizeModule { Main = main })
                    LowerToLowIR.lowerProgram (Linearity.linearizeProgram cps) false false)
            let opts : LowCodeGen.AotCompileOptions =
                { Target = { Arch = Js.Asm.Target.current; Gc = GcPolicy.semispaceCheney; Link = AotSymbolic }
                  ExportedSymbols = Set.empty
                  ExternalBuiltinSymbols = Map.empty
                  GcTrampolineSymbol = Some "rt_gc"
                  HeapExhaustedSymbol = Some "rt_oom"
                  OldAllocSymbol = None
                  DropUnreachableFunctions = true }
            let prog = LowCodeGen.compileProgramToAotModule BuiltinRegistry.empty low false opts
            let defined = prog.Symbols |> Array.map (fun d -> d.Name) |> Set.ofArray
            let undefinedBuiltins =
                prog.Relocations |> Array.map (fun r -> r.Symbol)
                |> Array.filter (fun n -> not (defined.Contains n) && NativeBuiltins.isDefined n) |> Set.ofArray
            let rt = NativeBuiltins.compileAotRoots undefinedBuiltins "fsharp-runtime" opts
            let exported = rt.Symbols |> Array.filter (fun d -> d.IsExported) |> Array.map (fun d -> d.Name) |> Set.ofArray
            let wanted = set [ "fsharp_array_alloc_raw"; "fsharp_array_alloc_root"; "fsharp_byte_array_alloc" ]
            fail (check "AOT program's array builtins resolved by a rooted runtime module"
                      (Set.isSubset wanted undefinedBuiltins && Set.isSubset undefinedBuiltins exported)
                      (sprintf "undefined %A, runtime exports %A" undefinedBuiltins exported))
        finally
            try IO.Directory.Delete(dir, true) with _ -> ()
    with ex ->
        fail (check "AOT program's array builtins resolved by a rooted runtime module" false (ex.Message.Split('\n').[0]))
    failures
