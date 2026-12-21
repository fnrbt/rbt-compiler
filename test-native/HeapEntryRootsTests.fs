/// TypedLower HEAP-ENTRY ROOTS through the AOT front door: per-root module-record slot sets in
/// .rodata, and the compile error for a root that reaches a mutable module-level heap value.
module TestNative.HeapEntryRootsTests

open System
open System.IO
open System.Runtime.InteropServices
open Js.IR
open Js.IR.Types
open Js.Runtime
open Js.Native

module HL = Js.IR.HighLang
module TL = Rbt.Compiler.FSharpFrontend.TypedLower

// The attributes as the OS declares them (os/rc_attrs.fs): their own module, opened automatically.
let private attrs =
    String.concat "\n" [
        "[<AutoOpen>]"
        "module RcAttrs"
        "type PerProcAttribute() ="
        "    inherit System.Attribute()"
        "type ImmutableAttribute() ="
        "    inherit System.Attribute()"
        "type HeapEntryAttribute() ="
        "    inherit System.Attribute()"
        "" ]

let private header =
    [ "open RcAttrs"
      "type CompilerIntrinsicAttribute(name: string) ="
      "    inherit System.Attribute()"
      "[<CompilerIntrinsic(\"heap_entry_slots\")>]"
      "let heapEntrySlots (f: unit -> unit) : int64 = 0L"
      // the innermost API is marked; `start` passes its parameter through. It returns the
      // hidden slot-set address it was handed, shifted down.
      "let run ([<HeapEntry>] f: unit -> unit) : int = f (); int (heapEntrySlots f >>> 16)"
      "let start (f: unit -> unit) : int = run f"
      "let byName (f: unit -> unit) : int = f (); 2" ]

let runAll () : int =
    printfn "\n  Heap-entry roots (slot sets, mutable-global check)"
    let dir = Path.Combine(AppContext.BaseDirectory, sprintf "heapentry-cases-%d" Environment.ProcessId)
    Directory.CreateDirectory dir |> ignore
    let mutable failures = 0
    let check name ok detail =
        if ok then printfn "  PASS: %s" name
        else
            printfn "  FAIL: %s: %s" name detail
            failures <- failures + 1
    let compile index (lines: string list) (fns: string list) =
        let attrPath = Path.Combine(dir, sprintf "rc_attrs%d.fs" index)
        File.WriteAllText(attrPath, attrs)
        let path = Path.Combine(dir, sprintf "he%d.fs" index)
        File.WriteAllText(path, String.concat "\n" ((sprintf "module He%d" index) :: header @ lines))
        let opts = { AotFrontDoor.defaultOptions [ attrPath; path ] "main" with EntryArgs = [ 3L ]; HeapEntryFunctions = fns; HeapEntryCheck = "error" }
        let lowered = AotFrontDoor.lowerSources opts
        lowered, AotFrontDoor.compileLowered opts lowered
    try
        try
            // A root through a pass-through parameter reaches a [<PerProc>] array, an [<Immutable>]
            // table, a string and a scalar; `other` is a module array it does not reach.
            let lowered, m =
                compile 1 [
                    "[<PerProc>]"
                    "let scratch : int[] = Array.zeroCreate 8"
                    "[<Immutable>]"
                    "let table = [| 1; 2; 3 |]"
                    "let name = \"proc\""
                    "let mutable count = 0"
                    "let other : int[] = Array.zeroCreate 4096"
                    "let main (x: int) : int ="
                    "    other.[0] <- x"
                    "    start (fun () -> scratch.[0] <- table.[1] + name.Length; count <- count + 1) + other.[0]" ] []
            match lowered.Roots with
            | [ r ] ->
                check "one root, found through the pass-through parameter of start"
                    (r.Site.Contains "argument of start" && r.Violations.IsEmpty) (sprintf "%s %A" r.Site r.Violations)
                // scratch, table and name have record slots; count is a static scalar; other is not reached
                check "its slot set: the reached heap values only (3 slots)" (r.Slots.Length = 3) (sprintf "%A" r.Slots)
                match m.Symbols |> Array.tryFind (fun s -> s.Name = AotFrontDoor.SlotSetSymbol 0) with
                | None -> check "slot set in .rodata" false "no __rbt_slots$0"
                | Some s ->
                    let words = BitConverter.ToUInt64(m.Rodata, s.Offset)
                    let bits = [ for w in 0 .. int words - 1 -> BitConverter.ToUInt64(m.Rodata, s.Offset + 8 + 8 * w) ]
                    let set = [ for w in 0 .. bits.Length - 1 do for b in 0 .. 63 do if (bits[w] >>> b) &&& 1UL = 1UL then yield 64 * w + b ]
                    check "slot set in .rodata: u64 wordCount, then the bitmap of exactly those slots"
                        (s.Section = ".rodata" && s.Offset % 8 = 0 && set = r.Slots) (sprintf "words %d set %A slots %A" words set r.Slots)
            | rs -> check "one root" false (sprintf "%d roots" rs.Length)
            check "the root's call passes the slot-set address (relocation to __rbt_slots$0)"
                (m.Relocations |> Array.exists (fun r -> r.Symbol = AotFrontDoor.SlotSetSymbol 0)) "no relocation"
            // JIT: the API reads the address through heap_entry_slots, forwarded by `start`.
            do
                let path = Path.Combine(dir, "he1.fs")
                let attrPath = Path.Combine(dir, "rc_attrs1.fs")
                TL.setSourcePaths [ attrPath; path ]
                let saved = TL.heapEntryCheck
                TL.heapEntryCheck <- "report"
                let main =
                    try TL.buildEntryMain "main" [ HL.Lit(HL.LInt 3L) ]
                    finally TL.heapEntryCheck <- saved
                use table = new NativeFuncTable.NativeFuncTable(1024)
                let low =
                    NativeFuncTable.withLoweringHooks table (fun () ->
                        let m : HL.Module = HighLangOptimize.optimizeModule { Main = main }
                        LowerToLowIR.lowerProgram (Linearity.linearizeProgram (Pipeline.compile m)) false false)
                let statics = Marshal.AllocHGlobal 64
                try
                    let savedR = LowCodeGen.getJitSymbolResolver ()
                    LowCodeGen.setJitSymbolResolver (fun n ->
                        if n = TL.slotSetSymbol 0 then Some 0x1234_0000L
                        elif n = TL.staticsSymbol then Some(int64 statics)
                        else savedR n)
                    let r =
                        let runtimeBuiltins jit registry = NativeBuiltins.compileJit (Js.Asm.Backend.current ()) jit registry
                        try (let r, _, _ = SemispaceRuntime.compileAndRunNativeWith (1 <<< 20) true None BuiltinRegistry.empty runtimeBuiltins table low in r)
                        finally LowCodeGen.setJitSymbolResolver savedR
                    // run returns 0x1234; main adds other.[0] = 3
                    check "JIT: heap_entry_slots in the API sees the root's slot-set address" (int64 (int32 r) = 0x1234L + 3L) (sprintf "main 3 = %d" r)
                finally Marshal.FreeHGlobal statics
            // A root reaching a plain module array is an error naming the binding and the root.
            let err =
                try (compile 2 [ "let shared : int[] = Array.zeroCreate 4"; "let main (x: int) : int = start (fun () -> shared.[0] <- x)" ] [] |> ignore; "")
                with ex -> ex.Message
            check "a root reaching a mutable module array without an attribute fails, naming both"
                (err.Contains "He2.shared" && err.Contains "argument of start" && err.Contains "PerProc") err
            // HeapEntryFunctions marks parameters by function name.
            let err3 =
                try (compile 3 [ "let mutable hook : (unit -> unit) list = []"; "let main (x: int) : int = byName (fun () -> hook <- [])" ] [ "byName" ] |> ignore; "")
                with ex -> ex.Message
            check "HeapEntryFunctions: a mutable module list reached through byName fails" (err3.Contains "He3.hook") err3
            // A root that names a local closure reaches what the closure's definition reaches,
            // through a local `let rec` and a top-level function it calls.
            let lowered5, _ =
                compile 5 [
                    "[<PerProc>]"
                    "let mutable mine : int -> int = fun v -> v"
                    "let mutable count = 0"
                    "let other : int[] = Array.zeroCreate 64"
                    "let bump () = count <- count + 1"
                    "let main (x: int) : int ="
                    "    other.[0] <- x"
                    "    let worker () ="
                    "        let rec loop (n: int) = if n > 0 then (mine <- (fun v -> v + n); bump (); loop (n - 1))"
                    "        loop x"
                    "    start worker + other.[0]" ] []
            match lowered5.Roots with
            | [ r ] -> check "a local closure as the root: its definition's reach (mine only, other not)" (r.Slots.Length = 1 && r.Violations.IsEmpty) (sprintf "%A %A" r.Slots r.Violations)
            | rs -> check "a local closure as the root: one root" false (sprintf "%d roots" rs.Length)
            let err6 =
                try (compile 6 [ "let shared : int[] = Array.zeroCreate 4"; "let main (x: int) : int ="; "    let w () = shared.[0] <- x"; "    start w" ] [] |> ignore; "")
                with ex -> ex.Message
            check "a local closure reaching a mutable module array without an attribute fails" (err6.Contains "He6.shared") err6
            let ok4, _ = compile 4 [ "let mutable hook : (unit -> unit) list = []"; "let main (x: int) : int = byName (fun () -> hook <- [])" ] []
            check "without the option byName is no heap entry" ok4.Roots.IsEmpty (sprintf "%d roots" ok4.Roots.Length)
            // A root reaching a module-level record containing a closure reaches module values referenced by that closure.
            let lowered7, _ =
                compile 7 [
                    "type Provider = { Run: unit -> int }"
                    "[<Immutable>]"
                    "let table = [| 7; 8; 9 |]"
                    "let p : Provider = { Run = fun () -> table.[0] }"
                    "let main (_: int) : int = start (fun () -> p.Run () |> ignore) + table.[1]" ] []
            match lowered7.Roots with
            | [ r ] -> check "a record-with-closure module value keeps transitive module values in r.Slots" (r.Slots.Length = 2 && r.Violations.IsEmpty) (sprintf "%A %A" r.Slots r.Violations)
            | rs -> check "a record-with-closure module value: one root" false (sprintf "%d roots" rs.Length)
        with ex ->
            printfn "  FAIL: heap-entry roots crashed: %s" (ex.ToString())
            failures <- failures + 1
    finally
        try Directory.Delete(dir, true) with _ -> ()
    if failures = 0 then printfn "  Heap-entry roots: ALL PASSED" else printfn "  Heap-entry roots: %d FAILED" failures
    failures
