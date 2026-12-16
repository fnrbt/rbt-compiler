/// [<NoAlloc>] marks: the typed front end records which functions carry the attribute (matched by
/// its simple name, any namespace), together with the functions created inside them (local
/// functions, lambdas), as TypedLower.noAllocFunctions / isNoAllocLabel. The check itself is
/// IrVerify.noAllocationPass over the LowIR program; it is run here with that predicate.
module TestNative.NoAllocMarkTests

open System
open System.IO
open Js.IR
open Js.IR.Types
module TL = Rbt.Compiler.FSharpFrontend.TypedLower
module HL = Js.IR.HighLang

let private source =
    String.concat "\n"
      [ "module NA"
        "type NoAllocAttribute() ="
        "    inherit System.Attribute()"
        "[<NoAlloc>]"
        "let quiet (n: int) : int ="
        "    let rec step (i: int) (acc: int) = if i = 0 then acc else step (i - 1) (acc + i)"
        "    step n 0"
        "let rec noisy (n: int) : int ="   // recursive: not inlined
        "    if n > 100 then noisy (n - 1)"
        "    else"
        "        let a : int[] = Array.zeroCreate (n + 1)"
        "        a.[n] <- n"
        "        a.[n] + 1"
        "[<NoAlloc>]"
        "let rec liar (n: int) : int = if n > 100 then liar (n - 1) else noisy n"   // recursive: not inlined
        "let main (x: int) : int = quiet x + noisy x + liar x"
        "" ]

let private lower (dir: string) =
    let path = Path.Combine(dir, "noalloc.fs")
    File.WriteAllText(path, source)
    TL.setSourcePaths [ path ]
    let main = TL.buildEntryMain "main" [ HL.Lit(HL.LInt 3L) ]
    let m : HL.Module = HighLangOptimize.optimizeModule { Main = main }
    LowerToLowIR.lowerProgram (Linearity.linearizeProgram (Pipeline.compile m)) false false

let runAll () : int =
    printfn "\n  [<NoAlloc>] marks (TypedLower.noAllocFunctions + IrVerify.noAllocationPass)"
    let dir = Path.Combine(AppContext.BaseDirectory, sprintf "noalloc-cases-%d" Environment.ProcessId)
    Directory.CreateDirectory dir |> ignore
    try
        try
            let prog = lower dir
            let names = prog.Functions |> List.map (fun f -> f.Name)
            let marked = names |> List.filter TL.isNoAllocLabel
            let has (prefix: string) = marked |> List.exists (fun n -> n.StartsWith prefix)
            let pass = IrVerify.noAllocationPass "noalloc" BuiltinRegistry.empty TL.isNoAllocLabel false
            let diags = pass.Verify prog
            let blamed = diags |> List.map (fun d -> d.Function) |> List.distinct
            let ok =
                has "NA_quiet" && has "NA_liar"
                && not (marked |> List.exists (fun n -> n.StartsWith "NA_noisy" || n.StartsWith "NA_main"))
                // the local function of quiet is part of it
                && marked.Length >= 3
                && not (blamed |> List.exists (fun n -> n.StartsWith "NA_quiet"))
                && blamed |> List.exists (fun n -> n.StartsWith "NA_liar")
            if ok then
                printfn "  PASS: NoAlloc marks (%d marked: %s); liar -> noisy flagged, quiet clean" marked.Length (String.Join(", ", marked))
                0
            else
                printfn "  FAIL: NoAlloc marks: marked=[%s] blamed=[%s] functions=[%s]"
                    (String.Join(", ", marked)) (String.Join(", ", blamed)) (String.Join(", ", names))
                for d in diags do printfn "    diag %s: %s via %s" d.Function d.Message (String.Join(" -> ", d.CallChain))
                1
        with ex ->
            printfn "  FAIL: NoAlloc marks: %s" (ex.Message.Split('\n').[0])
            1
    finally
        try Directory.Delete(dir, true) with _ -> ()
