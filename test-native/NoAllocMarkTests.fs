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

/// [<NoAllocArg>]: lambdas passed to the parameter (directly, or through a function that passes
/// its own parameter on) are lowered as NoAlloc and checked; anything else is a compile error.
let private argSource (mainBody: string) =
    String.concat "\n"
      [ "module NB"
        "type NoAllocAttribute() ="
        "    inherit System.Attribute()"
        "type NoAllocArgAttribute() ="
        "    inherit System.Attribute()"
        "let rec install ([<NoAllocArg>] h: int -> int) (n: int) : int = if n > 100 then install h (n - 1) else h n"
        "let rec register (h: int -> int) (n: int) : int = if n > 200 then register h (n - 1) else install h n"
        mainBody
        "" ]

let private argMainOk =
    String.concat "\n"
      [ "let main (x: int) : int ="
        "    let k = x * 2"
        "    install (fun v -> v + k) x"
        "    + register (fun v -> let a : int[] = Array.zeroCreate (v + 1) in a.Length) x" ]

let private argMainBad =
    String.concat "\n"
      [ "let main (x: int) : int ="
        "    let h = if x > 0 then (fun (v: int) -> v + 1) else (fun (v: int) -> v - 1)"
        "    install h x" ]

let private lowerText (dir: string) (name: string) (text: string) =
    let path = Path.Combine(dir, name)
    File.WriteAllText(path, text)
    TL.setSourcePaths [ path ]
    let main = TL.buildEntryMain "main" [ HL.Lit(HL.LInt 3L) ]
    let m : HL.Module = HighLangOptimize.optimizeModule { Main = main }
    LowerToLowIR.lowerProgram (Linearity.linearizeProgram (Pipeline.compile m)) false false

let private argCases (dir: string) : int =
    let mutable failures = 0
    try
        let prog = lowerText dir "noallocarg.fs" (argSource argMainOk)
        let marked = prog.Functions |> List.map (fun f -> f.Name) |> List.filter TL.isNoAllocLabel
        let lambdas = marked |> List.filter (fun n -> n.StartsWith "__typed_lambda")
        // With the installed packs' builtin effects, as the AOT front door checks: reading a
        // captured value is not an allocation.
        let pass = IrVerify.noAllocationPass "noalloc" (Js.Native.AotFrontDoor.builtinEffects ()) TL.isNoAllocLabel false
        let diags = pass.Verify prog
        let blamed = diags |> List.map (fun d -> d.Function) |> List.distinct
        let blamedLambdas = blamed |> List.filter (fun n -> n.StartsWith "__typed_lambda")
        if lambdas.Length = 2 && blamedLambdas.Length = 1 && not (marked |> List.exists (fun n -> n.StartsWith "NB_")) then
            printfn "  PASS: [<NoAllocArg>]: both lambdas marked (direct and through a pass-through), the allocating one flagged (%s)" (String.Join(", ", blamedLambdas))
        else
            printfn "  FAIL: [<NoAllocArg>]: marked=[%s] blamed=[%s]" (String.Join(", ", marked)) (String.Join(", ", blamed))
            for d in diags do printfn "    diag %s: %s via %s" d.Function d.Message (String.Join(" -> ", d.CallChain))
            failures <- failures + 1
    with ex ->
        printfn "  FAIL: [<NoAllocArg>]: %s" (ex.Message.Split('\n').[0])
        failures <- failures + 1
    let err =
        try (lowerText dir "noallocarg_bad.fs" (argSource argMainBad) |> ignore; "") with ex -> ex.Message
    if err.Contains "[<NoAllocArg>]" && err.Contains "install" then
        printfn "  PASS: [<NoAllocArg>]: a closure value (not a lambda) is a compile error naming the call"
    else
        printfn "  FAIL: [<NoAllocArg>]: closure value accepted or wrong message: %s" (err.Split('\n') |> String.concat " | ")
        failures <- failures + 1
    failures

/// A bare [<NoAlloc>] function is checked by itself (not only through [<NoAllocArg>]): an array
/// literal that escapes is flagged. String reads: `s.[i]` has the IndexOutOfRangeException path
/// (an allocation), `str_char_unchecked s i` has none.
let private strSource =
    String.concat "\n"
      [ "module NC"
        "type NoAllocAttribute() ="
        "    inherit System.Attribute()"
        "type CompilerIntrinsicAttribute(name: string) ="
        "    inherit System.Attribute()"
        "[<CompilerIntrinsic(\"str_char_unchecked\")>]"
        "let strCharUnchecked (s: string) (i: int) : int = 0"
        "let mutable keep : int[] = [||]"
        "let mutable sink = 0"
        "[<NoAlloc>]"
        "let rec lit (n: int) : int = if n > 100 then lit (n - 1) else (keep <- [| n; 2 |]; keep.Length)"
        "[<NoAlloc>]"
        "let small (x: int) = keep <- [| x; 2 |]"   // small, non-recursive: an inlining candidate
        "[<NoAlloc>]"
        "let rec sumUnchecked (s: string) (n: int) : int ="
        "    if n > 100 then sumUnchecked s (n - 1)"
        "    else"
        "        let mutable i = 0"
        "        let mutable acc = 0"
        "        while i < s.Length do"
        "            acc <- acc + strCharUnchecked s i"
        "            i <- i + 1"
        "        acc"
        "[<NoAlloc>]"
        "let rec sumChecked (s: string) (n: int) : int ="
        "    if n > 100 then sumChecked s (n - 1)"
        "    else"
        "        let mutable i = 0"
        "        let mutable acc = 0"
        "        while i < s.Length do"
        "            acc <- acc + int s.[i]"
        "            i <- i + 1"
        "        acc"
        "let main (x: int) : int ="
        "    small x"
        "    lit x + sumUnchecked \"abc\" x + sumChecked \"abc\" x"
        "" ]

let private strCases (dir: string) : int =
    try
        let prog = lowerText dir "noalloc_str.fs" strSource
        let pass = IrVerify.noAllocationPass "noalloc" (Js.Native.AotFrontDoor.builtinEffects ()) TL.isNoAllocLabel false
        let diags = pass.Verify prog
        let blamed = diags |> List.map (fun d -> d.Function) |> List.distinct
        let isBlamed (prefix: string) = blamed |> List.exists (fun n -> n.StartsWith prefix)
        if isBlamed "NC_lit" && isBlamed "NC_small" && isBlamed "NC_sumChecked" && not (isBlamed "NC_sumUnchecked") then
            printfn "  PASS: bare [<NoAlloc>] checked by itself (array literal flagged, also in a small inlinable function); s.[i] flagged, str_char_unchecked clean"
            0
        else
            printfn "  FAIL: bare [<NoAlloc>] / str_char_unchecked: blamed=[%s]" (String.Join(", ", blamed))
            for d in diags do printfn "    diag %s: %s via %s" d.Function d.Message (String.Join(" -> ", d.CallChain))
            1
    with ex ->
        printfn "  FAIL: bare [<NoAlloc>] / str_char_unchecked: %s" (ex.Message.Split('\n').[0])
        1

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
                argCases dir + strCases dir
            else
                printfn "  FAIL: NoAlloc marks: marked=[%s] blamed=[%s] functions=[%s]"
                    (String.Join(", ", marked)) (String.Join(", ", blamed)) (String.Join(", ", names))
                for d in diags do printfn "    diag %s: %s via %s" d.Function d.Message (String.Join(" -> ", d.CallChain))
                1 + argCases dir + strCases dir
        with ex ->
            printfn "  FAIL: NoAlloc marks: %s" (ex.Message.Split('\n').[0])
            1
    finally
        try Directory.Delete(dir, true) with _ -> ()
