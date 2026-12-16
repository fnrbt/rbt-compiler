/// rbtc: compile freestanding F# sources to a relocatable module file (RBTAOTM1, `.rbo`).
///
///   rbtc -o OUT.rbo [--entry NAME] [--arg N]... [--define SYM]... [--sources-from LIST] FILE...
///
/// Crypto routines the program calls go to OUT with extension ".crypto.rbo" (a second module).
/// The module exports `<main>` (module initialisers in file order, then NAME args) and the
/// function table `__rbt_functable`. Undefined symbols (runtime and builtins the linker must
/// supply) are printed one per line after "undefined:". Exit code 0 on success, 1 on a compile
/// error, 2 on bad usage.
module Rbtc.Program

open System
open System.IO
open Js.Native

let private usage () =
    eprintfn "usage: rbtc -o OUT.rbo [--entry NAME] [--arg N]... [--define SYM]... [--sources-from LISTFILE] FILE..."
    2

[<EntryPoint>]
let main argv =
    let mutable out = None
    let mutable entry = "main"
    let args = ResizeArray<int64>()
    let files = ResizeArray<string>()
    let defines = ResizeArray<string>()
    let mutable bad = false
    let mutable i = 0
    let next () =
        i <- i + 1
        if i < argv.Length then argv.[i] else (bad <- true; "")
    while i < argv.Length do
        match argv.[i] with
        | "-o" -> out <- Some (next ())
        | "--entry" -> entry <- next ()
        | "--arg" ->
            match Int64.TryParse(next ()) with
            | true, n -> args.Add n
            | _ -> bad <- true
        | "--define" | "-d" -> defines.Add(next ())
        | "--sources-from" ->
            // One path per line; blank lines and lines starting with '#' are ignored.
            let list = next ()
            if not bad then
                for line in File.ReadAllLines list do
                    let t = line.Trim()
                    if t <> "" && not (t.StartsWith "#") then files.Add t
        | f when f.StartsWith "-" -> bad <- true
        | f -> files.Add f
        i <- i + 1
    match out with
    | _ when bad || files.Count = 0 -> usage ()
    | None -> usage ()
    | Some outPath ->
        try
            let sw = Diagnostics.Stopwatch.StartNew()
            let opts = { AotFrontDoor.defaultOptions (List.ofSeq files) entry with EntryArgs = List.ofSeq args; Defines = List.ofSeq defines }
            let m = AotFrontDoor.compile opts
            File.WriteAllBytes(outPath, Js.Asm.AotObject.writeModule m)
            printfn "rbtc: %s: text=%d rodata=%d data=%d symbols=%d relocs=%d datarelocs=%d (%d ms)"
                outPath m.Text.Length m.Rodata.Length m.Data.Length m.Symbols.Length m.Relocations.Length
                m.DataRelocations.Length sw.ElapsedMilliseconds
            // Crypto routines the program calls: a second module, OUT with ".crypto.rbo".
            let crypto = AotFrontDoor.cryptoRoutinesFor m
            let undefined =
                match crypto with
                | Some r ->
                    let cryptoPath = Path.ChangeExtension(outPath, ".crypto.rbo")
                    File.WriteAllBytes(cryptoPath, Js.Asm.AotObject.writeModule r)
                    printfn "rbtc: %s: crypto routines text=%d symbols=%d" cryptoPath r.Text.Length r.Symbols.Length
                    let provided = r.Symbols |> Array.map (fun s -> s.Name) |> Set.ofArray
                    AotFrontDoor.undefinedSymbols m |> List.filter (fun s -> not (provided.Contains s))
                | None -> AotFrontDoor.undefinedSymbols m
            printfn "undefined:"
            for s in undefined do printfn "  %s" s
            0
        with ex ->
            eprintfn "rbtc: error: %s" ex.Message
            1
