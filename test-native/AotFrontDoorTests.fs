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
            let jitPath = Path.Combine(dir, "jit.fs")
            let jitSource = """module Jit
[<Measure>] type page
let half (x: int64<'u>) = x / 2L
let read (i:int) () = i
let main (x:int) =
    let mutable i = x
    let saved = read i
    let live = fun () -> read i ()
    let a = Array.create 3 saved
    let hex = sprintf "%x:%d"
    i <- i + 1
    if half 10L<page> <> 5L<page> then -1
    elif int (char 65535 + char 1) <> 0 then -2
    elif sprintf "100%%" <> "100%" then -3
    elif sprintf "%d:%d:%d" -9223372036854775808L 0 9223372036854775807L <> "-9223372036854775808:0:9223372036854775807" then -4
    elif hex 255 9 <> "ff:9" then -5
    else a.[2]() * 10 + live ()
"""
            File.WriteAllText(jitPath, jitSource)
            let jit = AotFrontDoor.runNative (AotFrontDoor.defaultOptions [ jitPath ] "main") [ 4L ]
            check "JIT: measured arithmetic, char wrap and captured arguments in a closure array" (jit = 45L) (string jit)
            // Force several initializer calls. Each step reads the previous step's
            // state, and allocations move the first slot and its captured reader.
            let initPath = Path.Combine(dir, "init.fs")
            File.WriteAllLines(initPath, [|
                yield "module Init"
                yield "let state = [| 0 |]"
                yield "let reader (a: int[]) () = a.[0]"
                yield "let saved = reader state"
                yield "let step i ="
                yield "    let scratch : byte[] = Array.zeroCreate 8192"
                yield "    scratch.[8191] <- 1uy"
                yield "    state.[0] <- if saved () = i then i + int scratch.[8191] else -1"
                for i in 0 .. 191 do
                    yield sprintf "do step %d" i
                    if i = 95 then yield "let halfway = saved ()"
                yield "let main (x: int) = halfway * 1000 + saved () + x"
            |])
            let initOpts = { AotFrontDoor.defaultOptions [ initPath ] "main" with EntryArgs = [ 7L ] }
            let initLow = AotFrontDoor.lowerSources initOpts
            let chunks = initLow.Program.Functions |> List.filter (fun f -> f.Name.StartsWith("__rbt_module_init_", StringComparison.Ordinal))
            check "AOT: large module initialization is split into direct calls"
                (chunks.Length > 1 && chunks |> List.forall (fun f -> not f.EnvParam)) (sprintf "%d helpers" chunks.Length)
            let initResult = AotFrontDoor.runNative initOpts []
            check "JIT: initializers run once in order with roots live across collections"
                (initResult = 96199L) (string initResult)
            let structPath = Path.Combine(dir, "structArrays.fs")
            let structSource = """module StructArrays
[<Struct>]
type Field = { mutable Width: int; Mask: int64; Ratio: float; Label: string }
[<Struct>]
type Slot<'T> = { mutable Field: 'T }

let main () =
    let slots = Array.zeroCreate<Slot<Field>> 8
    for i = 3 to 6 do
        slots.[i] <- { Field = { Width = i; Mask = 42L; Ratio = 1.0; Label = "set" } }
    slots.[0].Field.Width <- 9
    let untouched = slots.[7].Field
    let standalone = Unchecked.defaultof<Slot<Field>>
    if slots.[6].Field.Width <> 6 || slots.[0].Field.Width <> 9 then 1
    elif untouched.Width <> 0 || untouched.Mask <> 0L || untouched.Ratio <> 0.0 then 2
    elif not (isNull untouched.Label) || standalone.Field.Width <> 0 then 3
    else 0
"""
            File.WriteAllText(structPath, structSource)
            let structResult = AotFrontDoor.runNative (AotFrontDoor.defaultOptions [ structPath ] "main") []
            check "JIT: struct array defaults are zeroed and independent" (structResult = 0L) (string structResult)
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
            // Pure-PIC DynamicRbo mode: zero .text relocations, data-side .got entries, v4 round-trip.
            let dyn = AotFrontDoor.compile { AotFrontDoor.defaultOptions [ path ] "main" with EntryArgs = [ 7L ]; DynamicRbo = true }
            let dynBytes = writeModule dyn
            let dynBack = readModule dynBytes
            check "DynamicRbo emits Pure-PIC v4 with 0 .text relocations and non-empty .got"
                (dyn.IsPurePic && dyn.Relocations.Length = 0 && dyn.GotEntries.Length > 0 &&
                 dyn.GotEntries |> Array.exists (fun g -> g.Kind = GotDynFuncBase && g.Symbol = AotFrontDoor.DynFuncBaseSymbol) &&
                 dyn.GotEntries |> Array.exists (fun g -> g.Kind = GotDynLitBase && g.Symbol = AotFrontDoor.DynLitBaseSymbol) &&
                 dyn.GotEntries |> Array.exists (fun g -> g.Kind = GotSymbolAddr && g.Symbol = AotFrontDoor.FunctionTableSymbol))
                (sprintf "purePic=%b relocs=%d got=%d" dyn.IsPurePic dyn.Relocations.Length dyn.GotEntries.Length)
            check "RBTAOTM1 v4 Pure-PIC round trip is byte-identical"
                (dynBack.IsPurePic && dynBack.Text = dyn.Text && dynBack.Rodata = dyn.Rodata &&
                 dynBack.PicRoOffset = dyn.PicRoOffset && dynBack.PicGotOffset = dyn.PicGotOffset &&
                 dynBack.GotEntries = dyn.GotEntries && writeModule dynBack = dynBytes)
                "v4 round trip differs"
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
            // F# runtime builtins (arrays): a companion module resolves every one the program calls.
            let apath = Path.Combine(dir, "arrays.fs")
            File.WriteAllText(apath, "module A4\nlet main (x: int) : int =\n    let a : int[] = Array.zeroCreate (x + 20)\n    a.[3] <- x\n    a.Length + a.[3]\n")
            let aopts = { AotFrontDoor.defaultOptions [ apath ] "main" with EntryArgs = [ 5L ] }
            let am = AotFrontDoor.compile aopts
            match AotFrontDoor.runtimeBuiltinsFor aopts am with
            | None -> check "runtime builtins module for an array program" false "no runtime module"
            | Some rt ->
                let linked = linkStatic [ am; rt ] [ AotFrontDoor.EntrySymbol; AotFrontDoor.FunctionTableSymbol ]
                let left = AotFrontDoor.undefinedSymbols linked
                check "runtime builtins module: linked program needs only rt_* symbols"
                    (left |> List.forall (fun s -> s.StartsWith "rt_")) (String.concat "," left)
            check "no runtime module for a program without runtime calls" (AotFrontDoor.runtimeBuiltinsFor (AotFrontDoor.defaultOptions [ path ] "main") m).IsNone "unexpected runtime module"
            // OS intrinsics from the native-host pack, and the kernel runtime stubs that resolve rt_*.
            let kpath = Path.Combine(dir, "kernel.fs")
            File.WriteAllText(kpath, String.concat "\n" [
                "module A5"
                "type CompilerIntrinsicAttribute(name: string) ="
                "    inherit System.Attribute()"
                "[<CompilerIntrinsic(\"ctx_self_addr\")>]"
                "let ctxSelfAddr () : int64 = 0L"
                "let main (x: int) : int ="
                "    let a : int[] = Array.zeroCreate (x + 2)"
                "    if ctxSelfAddr () = 0L then 0 else a.Length"
                "" ])
            let kopts = { AotFrontDoor.defaultOptions [ kpath ] "main" with EntryArgs = [ 1L ] }
            let km = AotFrontDoor.compile kopts
            let kstubs = AotFrontDoor.kernelRuntime ()
            let mods = [ km; kstubs ] @ Option.toList (AotFrontDoor.runtimeBuiltinsForAll kopts [ km; kstubs ])
            let klinked = linkStatic mods [ AotFrontDoor.EntrySymbol; AotFrontDoor.FunctionTableSymbol; "rt_kernel_start" ]
            let kleft = AotFrontDoor.undefinedSymbols klinked
            check "kernel image modules (program + kernel stubs + runtime builtins incl. the collector) link with nothing undefined"
                (kleft.IsEmpty && klinked.Symbols |> Array.exists (fun s -> s.Name = "rt_kernel_start")) (String.concat "," kleft)
            // RBT is always defined: the #else branch does not type-check.
            let dpath = Path.Combine(dir, "rbtdef.fs")
            File.WriteAllText(dpath, "module A6\n#if RBT\nlet main (x: int) : int = x + 1\n#else\nlet main (x: int) : int = undefinedName x\n#endif\n")
            let rbtOk =
                try AotFrontDoor.compile (AotFrontDoor.defaultOptions [ dpath ] "main") |> ignore; true
                with _ -> false
            check "the front door defines RBT" rbtOk "RBT branch not selected"
            check "default literal encoder is the heap string layout"
                (AotFrontDoor.stringLiteralEncoder |> Option.exists (fun e -> e "hé!" = Js.QuoteLang.TypedPtr.StringObject.encode "hé!")) "encoder"
            // String literals: pooled by content into .rodata __rbt_heap_literals (+ size), 8-aligned objects
            // from the installed encoder; without an encoder a literal is a compile error, not a placeholder.
            let enc (s: string) =
                let b = Array.zeroCreate<byte> (4 + 2 * s.Length)
                BitConverter.GetBytes(1u ||| (uint32 s.Length <<< 8)).CopyTo(b, 0)
                s |> String.iteri (fun i c -> BitConverter.GetBytes(uint16 c).CopyTo(b, 4 + 2 * i))
                b
            let lpath = Path.Combine(dir, "lits.fs")
            File.WriteAllText(lpath, String.concat "\n" [
                "module A3"
                "let mutable keep = \"\""
                "let main (x: int) : int ="
                "    keep <- \"abc\""
                "    if x > 3 then keep <- \"hello, world\""
                "    if x > 4 then keep <- \"abc\""
                "    x"
                "" ])
            let saved = AotFrontDoor.stringLiteralEncoder
            try
                AotFrontDoor.stringLiteralEncoder <- Some enc
                let lm = AotFrontDoor.compile { AotFrontDoor.defaultOptions [ lpath ] "main" with EntryArgs = [ 5L ] }
                let sym n = lm.Symbols |> Array.tryFind (fun s -> s.Name = n)
                match sym AotFrontDoor.HeapLiteralsSymbol, sym AotFrontDoor.HeapLiteralsSizeSymbol with
                | Some b, Some z ->
                    let blob = lm.Rodata.[b.Offset .. b.Offset + b.Size - 1]
                    // Walk the objects (order is the lowering's): each is the encoder's bytes, 8-aligned.
                    let rec walk off acc =
                        if off >= blob.Length then Some (List.rev acc)
                        else
                            let len = int (BitConverter.ToUInt32(blob, off) >>> 8)
                            let s = String(Array.init len (fun i -> char (BitConverter.ToUInt16(blob, off + 4 + 2 * i))))
                            let size = (4 + 2 * len + 7) &&& ~~~7
                            if blob.[off .. off + 4 + 2 * len - 1] <> enc s then None else walk (off + size) (s :: acc)
                    let found = walk 0 []
                    check "heap literals: one 8-aligned object per distinct literal"
                        (found |> Option.map List.sort = Some [ ""; "abc"; "hello, world" ])
                        (sprintf "blob %s" (Convert.ToHexString blob))
                    check "heap literals: size symbol holds the blob size"
                        (BitConverter.ToInt64(lm.Rodata, z.Offset) = int64 b.Size && b.Section = ".rodata" && b.Offset % 8 = 0) "size/placement"
                | _ -> check "heap literals: symbols present" false "missing __rbt_heap_literals symbols"
                let empty = AotFrontDoor.compile { AotFrontDoor.defaultOptions [ path ] "main" with EntryArgs = [ 5L ] }
                let eb = empty.Symbols |> Array.tryFind (fun s -> s.Name = AotFrontDoor.HeapLiteralsSymbol)
                check "heap literals: empty blob (symbols still defined) without literals" (eb |> Option.exists (fun s -> s.Size = 0)) "no empty blob"
                AotFrontDoor.stringLiteralEncoder <- None
                let failed =
                    try AotFrontDoor.compile (AotFrontDoor.defaultOptions [ lpath ] "main") |> ignore; false
                    with ex -> ex.Message.Contains "string encoder"
                check "heap literals: a literal without an encoder is a compile error" failed "compiled with a placeholder"
            finally
                AotFrontDoor.stringLiteralEncoder <- saved
        with ex ->
            check "AOT front door" false (ex.Message.Split('\n').[0])
        failures
    finally
        try Directory.Delete(dir, true) with _ -> ()
