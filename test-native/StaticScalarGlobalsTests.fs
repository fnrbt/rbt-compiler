/// TypedLower STATIC SCALAR GLOBALS: module-level integer scalars in a static data area
/// (`__rbt_statics`), addressed absolutely, instead of one-field cells in the module record.
/// JIT: the area is a host block the symbol resolver hands out; AOT: an initialised `.data` symbol.
module TestNative.StaticScalarGlobalsTests

open System
open System.IO
open System.Runtime.InteropServices
open Js.IR
open Js.IR.Types
open Js.Runtime
open Js.Native

module HL = Js.IR.HighLang
module TL = Rbt.Compiler.FSharpFrontend.TypedLower

let private source =
    String.concat "\n" [
        "module S1"
        "let mutable counter = 5"
        "let mutable hits = 0"
        "let limit = counter * 3"
        "let mutable big = 0x1_0000_0000L"
        "let mutable b : byte = 250uy"
        "let mutable xs = [ 1 ]"
        "let bump (n: int) ="
        "    counter <- counter + n"
        "    hits <- hits + 1"
        "let main (x: int) : int ="
        "    bump x"
        "    bump 1"
        "    xs <- 2 :: xs"
        "    big <- big + 1L"
        "    b <- b + 10uy"
        "    counter * 100 + limit + hits * 10 + List.length xs + int (big >>> 32) + int b"
        "" ]

// x = 4: counter 10, limit 15, hits 2, xs 2 long, big >>> 32 = 1, b wraps to 4.
let private expected = 1042L

let private lowerMain (path: string) (statics: bool) (table: NativeFuncTable.NativeFuncTable) =
    TL.setSourcePaths [ path ]
    let saved = TL.staticScalarGlobals
    TL.staticScalarGlobals <- statics
    let main =
        try TL.buildEntryMain "main" [ HL.Lit(HL.LInt 4L) ]
        finally TL.staticScalarGlobals <- saved
    let low =
        NativeFuncTable.withLoweringHooks table (fun () ->
            let m : HL.Module = HighLangOptimize.optimizeModule { Main = main }
            LowerToLowIR.lowerProgram (Linearity.linearizeProgram (Pipeline.compile m)) false false)
    low, TL.lastStaticsLayout ()

let runAll () : int =
    printfn "\n  Static scalar globals (__rbt_statics)"
    let dir = Path.Combine(AppContext.BaseDirectory, sprintf "statics-cases-%d" Environment.ProcessId)
    Directory.CreateDirectory dir |> ignore
    let mutable failures = 0
    let check name ok detail =
        if ok then printfn "  PASS: %s" name
        else
            printfn "  FAIL: %s: %s" name detail
            failures <- failures + 1
    let path = Path.Combine(dir, "statics.fs")
    File.WriteAllText(path, source)
    try
        try
            // Off (the default, the JS path): no static area, the same result.
            do
                use table = new NativeFuncTable.NativeFuncTable(1024)
                let low, layout = lowerMain path false table
                let r, _, _ = SemispaceRuntime.compileAndRunNative (1 <<< 20) true None BuiltinRegistry.empty table low
                check "option off: no static area, scalars stay in the module record"
                    (layout.Slots.IsEmpty && int64 (int32 r) = expected) (sprintf "%d slots, main 4 = %d" layout.Slots.Length r)
            // On, JIT: the area is a host block; the program's writes land in it.
            do
                use table = new NativeFuncTable.NativeFuncTable(1024)
                let low, layout = lowerMain path true table
                let names = layout.Slots |> List.map (fun s -> s.Name)
                check "layout: the integer scalars, not the list; literal initial values"
                    (names = [ "S1.counter"; "S1.hits"; "S1.limit"; "S1.big"; "S1.b" ]
                     && (layout.Slots |> List.map (fun s -> s.Initial)) = [ 5L; 0L; 0L; 0x1_0000_0000L; 250L ])
                    (sprintf "%A" (layout.Slots |> List.map (fun s -> s.Name, s.Initial)))
                let block = Marshal.AllocHGlobal(max 8 layout.Size)
                try
                    Marshal.Copy(layout.Bytes, 0, block, layout.Size)
                    let saved = LowCodeGen.getJitSymbolResolver ()
                    LowCodeGen.setJitSymbolResolver (fun n -> if n = TL.staticsSymbol then Some(int64 block) else saved n)
                    let r =
                        try (let r, _, _ = SemispaceRuntime.compileAndRunNative (1 <<< 20) true None BuiltinRegistry.empty table low in r)
                        finally LowCodeGen.setJitSymbolResolver saved
                    check "JIT: the program runs on the static area" (int64 (int32 r) = expected) (sprintf "main 4 = %d, expected %d" r expected)
                    let word i = Marshal.ReadInt64(block, 8 * i)
                    check "JIT: the writes are in the host block (counter, hits, computed limit, big, b)"
                        ([ word 0; word 1; word 2; word 3; word 4 ] = [ 10L; 2L; 15L; 0x1_0000_0001L; 4L ])
                        (sprintf "%A" [ word 0; word 1; word 2; word 3; word 4 ])
                finally Marshal.FreeHGlobal block
            // AOT: an initialised .data symbol, referenced by absolute relocations.
            do
                let m = AotFrontDoor.compile { AotFrontDoor.defaultOptions [ path ] "main" with EntryArgs = [ 4L ] }
                match m.Symbols |> Array.tryFind (fun s -> s.Name = AotFrontDoor.StaticsSymbol) with
                | None -> check "AOT: __rbt_statics in .data" false "no symbol"
                | Some s ->
                    let word i = BitConverter.ToInt64(m.Data, s.Offset + 8 * i)
                    check "AOT: __rbt_statics in .data with the literal initial values"
                        (s.Section = ".data" && s.IsExported && s.Size = 40 && s.Offset % 8 = 0
                         && [ word 0; word 1; word 2; word 3; word 4 ] = [ 5L; 0L; 0L; 0x1_0000_0000L; 250L ])
                        (sprintf "section %s size %d offset %d" s.Section s.Size s.Offset)
                check "AOT: code addresses the area through the symbol"
                    (m.Relocations |> Array.exists (fun r -> r.Symbol = AotFrontDoor.StaticsSymbol)) "no relocation to __rbt_statics"
                let undefined = AotFrontDoor.undefinedSymbols m
                check "AOT: __rbt_statics is defined, not external"
                    (not (List.contains AotFrontDoor.StaticsSymbol undefined)) (String.concat "," undefined)
        with ex ->
            printfn "  FAIL: static scalar globals crashed: %s" (ex.ToString())
            failures <- failures + 1
    finally
        try Directory.Delete(dir, true) with _ -> ()
    if failures = 0 then printfn "  Static scalar globals: ALL PASSED" else printfn "  Static scalar globals: %d FAILED" failures
    failures
