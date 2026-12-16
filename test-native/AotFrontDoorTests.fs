/// The AOT front door (compiler/Native): F# sources -> AotModule with the function table in .data.
module TestNative.AotFrontDoorTests

open System
open System.IO
open Js.Asm.AotObject
open Js.Native

let runAll () : int =
    printfn "\n  AOT front door (AotFrontDoor.compile)"
    let dir = Path.Combine(AppContext.BaseDirectory, sprintf "aot-cases-%d" Environment.ProcessId)
    Directory.CreateDirectory dir |> ignore
    let mutable failures = 0
    let check name ok detail =
        if ok then printfn "  PASS: %s" name
        else
            printfn "  FAIL: %s: %s" name detail
            failures <- failures + 1
    try
        try
            let path = Path.Combine(dir, "closures.fs")
            File.WriteAllText(path, "module A1\nlet apply (f: int -> int) (v: int) = f v + 1\nlet main (x: int) : int = apply (fun y -> y * 3) x + apply (fun y -> y + x) 100\n")
            let m = AotFrontDoor.compile { AotFrontDoor.defaultOptions [ path ] "main" with EntryArgs = [ 5L ] }
            let table = m.Symbols |> Array.tryFind (fun s -> s.Name = AotFrontDoor.FunctionTableSymbol)
            check "module exports <main>"
                (m.Symbols |> Array.exists (fun s -> s.Name = AotFrontDoor.EntrySymbol && s.IsExported)) "no exported <main>"
            match table with
            | None -> check "function table in .data" false "no __rbt_functable symbol"
            | Some t ->
                let slots = m.DataRelocations |> Array.filter (fun r -> r.Section = ".data" && r.Offset >= t.Offset && r.Offset < t.Offset + t.Size)
                let defined = m.Symbols |> Array.map (fun s -> s.Name) |> Set.ofArray
                check "function table in .data: one relocation per slot, each to a defined function"
                    (t.Section = ".data" && t.Size > 0 && slots.Length = t.Size / 8 && slots |> Array.forall (fun r -> defined.Contains r.Symbol))
                    (sprintf "section %s size %d, %d slot relocations" t.Section t.Size slots.Length)
            check "closure calls reference the table symbol"
                (m.Relocations |> Array.exists (fun r -> r.Symbol = AotFrontDoor.FunctionTableSymbol)) "no text relocation to the table"
            let undefined = AotFrontDoor.undefinedSymbols m
            check "only runtime symbols are undefined"
                (undefined |> List.forall (fun s -> s = "rt_gc" || s = "rt_oom")) (String.concat "," undefined)
            let back = readModule (writeModule m)
            check "RBTAOTM1 round trip keeps text, data and relocations"
                (back.Text = m.Text && back.Data = m.Data && back.DataRelocations = m.DataRelocations && back.Relocations.Length = m.Relocations.Length)
                "round trip differs"
            // Options.Defines: the #else branch does not type-check, so only a compile with the
            // symbol defined succeeds.
            let condPath = Path.Combine(dir, "defines.fs")
            File.WriteAllText(condPath, "module A2\n#if WIDE\nlet main (x: int) : int = x + 1\n#else\nlet main (x: int) : int = undefinedName x\n#endif\n")
            let cond = AotFrontDoor.compile { AotFrontDoor.defaultOptions [ condPath ] "main" with Defines = [ "WIDE" ] }
            check "Options.Defines selects the #if branch"
                (cond.Symbols |> Array.exists (fun s -> s.Name = AotFrontDoor.EntrySymbol)) "no <main>"
            // A program calling crypto routines: they come as a second module, and linking the two leaves
            // no crypto_* reference unresolved.
            let cpath = Path.Combine(dir, "crypto.fs")
            File.WriteAllText(cpath, String.concat "\n" [
                "module A2"
                "type CompilerIntrinsicAttribute(name: string) ="
                "    inherit System.Attribute()"
                "[<CompilerIntrinsic(\"crypto_ct_eq\")>]"
                "let ctEq (a: int64) (b: int64) (n: int) : int = 0"
                "let main (x: int) : int = ctEq 4096L 8192L x"
                "" ])
            let cm = AotFrontDoor.compile { AotFrontDoor.defaultOptions [ cpath ] "main" with EntryArgs = [ 16L ] }
            match AotFrontDoor.cryptoRoutinesFor cm with
            | None -> check "crypto routines module for crypto_* calls" false "no crypto module"
            | Some r ->
                let linked = linkStatic [ cm; r ] [ AotFrontDoor.EntrySymbol; AotFrontDoor.FunctionTableSymbol ]
                let left = AotFrontDoor.undefinedSymbols linked |> List.filter (fun s -> s.StartsWith "crypto_")
                check "crypto routines module resolves every crypto_* call" (left.IsEmpty) (String.concat "," left)
            check "no crypto module for a program without crypto calls" (AotFrontDoor.cryptoRoutinesFor m).IsNone "unexpected crypto module"
        with ex ->
            check "AOT front door" false (ex.Message.Split('\n').[0])
        failures
    finally
        try Directory.Delete(dir, true) with _ -> ()
