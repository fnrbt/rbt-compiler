/// rbtc: compile freestanding F# sources to a relocatable module file (RBTAOTM1, `.rbo`) or a native
/// shared library.
///
///   rbtc -o OUT.rbo [--entry NAME] [--arg N]... [--define SYM]... [--kernel] [--sources-from LIST] FILE...
///   rbtc --run [--buffer BYTES] [--dump WORDS] [--entry NAME] [--arg N]... [--define SYM]... FILE...
///   rbtc --shared [--no-heap] --target x86_64-linux|x86_64-windows [--abi sysv|win64] [--link-object FILE.obj|FILE.lib]... -o OUT.so|OUT.dll [--define SYM]... [--sources-from LIST] FILE...
///   rbtc --shared [--no-heap] --target x86_64-windows --emit-obj [--abi sysv|win64] -o OUT.obj [--define SYM]... [--sources-from LIST] FILE...
///
/// --shared links the program, its runtime and its [<NativeExport>] functions into a self-contained
/// ELF or PE library. --abi is the calling convention of entries that do not state one (default: the
/// target's own). There is no entry function, and the options of the other modes are rejected.
///
/// --no-heap (with --shared) leaves out the heap and its runtime, and the lock around them: entries may
/// run concurrently and reenter each other. A program that allocates, uses the runtime or has module
/// state or initialisers is an error.
///
/// --link-object FILE.obj|FILE.lib (repeatable, x86_64-windows only) links native code into the DLL. The
/// program calls its Win64 functions through [<CompilerIntrinsic("win64:NAME")>] stubs.
///
/// --emit-obj writes the COFF object instead of linking a DLL. The native entries are global symbols
/// without export directives and native imports stay undefined, for an external link with its own .def.
///
/// --run executes the entry in this process with F# builtins but no kernel runtime
/// and prints "result N". --buffer allocates BYTES of zeroed host
/// memory and passes its address as the first argument; --dump prints its first WORDS int64 words
/// afterwards, one "wI V" line each. For differential tests against a reference implementation.
///
/// Crypto routines the program calls go to OUT with extension ".crypto.rbo", the F# runtime builtins
/// it calls to ".runtime.rbo" (companion modules, linked with OUT). --kernel also writes the
/// native-host kernel runtime stubs (rt_kernel_start, rt_closure_entry, rt_gc glue, ...; standard
/// boot heap window) to ".kernel.rbo".
/// The module exports `<main>` (module initialisers in file order, then NAME args) and the
/// function table `__rbt_functable`. Undefined symbols (runtime and builtins the linker must
/// supply) are printed one per line after "undefined:". Exit code 0 on success, 1 on a compile
/// error, 2 on bad usage.
module Rbtc.Program

open System
open System.IO
open Js.Native

let private usage () =
    eprintfn "usage: rbtc -o OUT.rbo [--target x64|arm64|ppc64|ppc64-be|ppc32|ppc32-be] [--entry NAME] [--arg N]... [--define SYM]... [--kernel] [--verify-spinlocks] [--whole-program] [--dynamic-rbo] [--emit-fsharp-meta] [--export NAME]... [--sources-from LISTFILE] FILE..."
    eprintfn "       rbtc --run [--buffer BYTES] [--dump WORDS] [--entry NAME] [--arg N]... [--define SYM]... [--verify-spinlocks] [--whole-program] FILE..."
    eprintfn "       rbtc --shared [--no-heap] --target x86_64-linux|x86_64-windows|aarch64-linux|aarch64-windows [--abi sysv|win64|aapcs64] [--link-object FILE.obj|FILE.lib]... -o OUT.so|OUT.dll [--define SYM]... [--sources-from LISTFILE] FILE..."
    eprintfn "       rbtc --shared [--no-heap] --target x86_64-windows|aarch64-windows --emit-obj [--abi sysv|win64|aapcs64] -o OUT.obj [--define SYM]... [--sources-from LISTFILE] FILE..."
    eprintfn "       rbtc --llvm-bc [-o OUT.rbo|--emit-obj -o OUT.o] [--target x64|arm64|ppc64|ppc64-be|ppc32|ppc32-be] [--no-opt] FILE.bc"
    eprintfn "       rbtc --llvm-bc --run [--entry NAME] [--arg N]... [--no-opt] FILE.bc"
    2

/// Options of the other modes, which --shared rejects.
let private nonSharedOptions =
    set [ "--entry"; "--arg"; "--kernel"; "--preempt-poll"; "--dynamic-rbo"; "--emit-fsharp-meta"; "--export"; "--run"; "--buffer"; "--dump" ]

let private compileShared (arch: Js.Asm.Target.Arch) (opts: AotFrontDoor.Options) (windows: bool) (noHeap: bool) (abi: string) (linkObjects: string list) (emitObj: bool) (outPath: string) =
    try
        let sw = Diagnostics.Stopwatch.StartNew()
        let exports = SharedLibrary.compileForArch arch opts windows noHeap abi linkObjects emitObj outPath
        printfn "rbtc: %s: arch=%A exports=%s (%d ms)" outPath arch (String.concat "," exports) sw.ElapsedMilliseconds
        0
    with ex ->
        eprintfn "rbtc: error: %s" ex.Message
        1

[<EntryPoint>]
let main argv =
    let mutable out = None
    let mutable entry = "main"
    let args = ResizeArray<int64>()
    let files = ResizeArray<string>()
    let defines = ResizeArray<string>()
    let mutable bad = false
    let mutable kernel = false
    let mutable preemptPoll = false
    let mutable verifySpinLocks = false
    let mutable wholeProgram = false
    let mutable dynamicRbo = false
    let mutable emitFSharpMeta = false
    let extraExports = ResizeArray<string>()
    let mutable run = false
    let mutable buffer = 0
    let mutable dump = 0
    let mutable shared = false
    let mutable noHeap = false
    let mutable target = None
    let mutable abi = None
    let linkObjects = ResizeArray<string>()
    let mutable emitObj = false
    let mutable llvmBc = false
    let mutable noOpt = false
    let mutable nonShared = false
    let mutable i = 0
    let next () =
        i <- i + 1
        if i < argv.Length then argv.[i] else (bad <- true; "")
    while i < argv.Length do
        if nonSharedOptions.Contains argv.[i] then nonShared <- true
        match argv.[i] with
        | "-o" -> out <- Some (next ())
        | "--entry" -> entry <- next ()
        | "--arg" ->
            match Int64.TryParse(next ()) with
            | true, n -> args.Add n
            | _ -> bad <- true
        | "--define" | "-d" -> defines.Add(next ())
        | "--kernel" -> kernel <- true
        | "--preempt-poll" -> preemptPoll <- true
        | "--verify-spinlocks" -> verifySpinLocks <- true
        | "--whole-program" -> wholeProgram <- true
        | "--dynamic-rbo" -> dynamicRbo <- true
        | "--emit-fsharp-meta" -> emitFSharpMeta <- true
        | "--export" -> extraExports.Add(next ())
        | "--run" -> run <- true
        | "--shared" -> shared <- true
        | "--no-heap" -> noHeap <- true
        | "--link-object" ->
            let path = next ()
            match Path.GetExtension(path).ToLowerInvariant() with
            | ".obj" | ".lib" -> linkObjects.Add path
            | _ -> bad <- true
        | "--emit-obj" -> emitObj <- true
        | "--llvm-bc" -> llvmBc <- true
        | "--no-opt" -> noOpt <- true
        | "--target" -> target <- Some (next ())
        | "--abi" -> abi <- Some (next ())
        | "--buffer" ->
            match Int32.TryParse(next ()) with
            | true, n when n >= 0 -> buffer <- n
            | _ -> bad <- true
        | "--dump" ->
            match Int32.TryParse(next ()) with
            | true, n when n >= 0 -> dump <- n
            | _ -> bad <- true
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
    // An unlinked object has no link step to add objects to.
    if emitObj && Array.contains "--link-object" argv then bad <- true
    if llvmBc then
        if bad || files.Count <> 1 then usage ()
        elif run then
            try
                let bcBytes = File.ReadAllBytes files.[0]
                use loaded = LlvmNativeRunner.loadBitcode (not noOpt) bcBytes
                let r = LlvmNativeRunner.invokeInt64 loaded entry (List.ofSeq args)
                printfn "result %d" r
                0
            with ex ->
                eprintfn "rbtc: llvm-bc error: %s" ex.Message
                1
        else
            match out with
            | None -> usage ()
            | Some outPath ->
                let parsedArch =
                    match target with
                    | None -> Some Js.Asm.Target.current
                    | Some t -> Js.Asm.Target.parseArch t
                match parsedArch with
                | None ->
                    eprintfn "rbtc: error: unknown --target '%s'" (Option.defaultValue "" target)
                    2
                | Some arch ->
                    Js.Asm.Target.withTarget arch (fun () ->
                        try
                            let sw = Diagnostics.Stopwatch.StartNew()
                            let bcBytes = File.ReadAllBytes files.[0]
                            if emitObj || outPath.EndsWith(".o", StringComparison.OrdinalIgnoreCase) then
                                match Rbt.Compiler.Llvm.LlvmCodeGen.compileBitcodeToElf64 (not noOpt) bcBytes with
                                | Error e ->
                                    eprintfn "rbtc: llvm-bc error: %s" e
                                    1
                                | Ok (elfBytes, m, lowered, _) ->
                                    File.WriteAllBytes(outPath, elfBytes)
                                    printfn "rbtc: llvm-bc-elf64 %s: arch=%A funcs=%d text=%d rodata=%d data=%d symbols=%d relocs=%d datarelocs=%d (%d ms)"
                                        outPath m.Arch lowered.Functions.Length m.Text.Length m.Rodata.Length m.Data.Length m.Symbols.Length m.Relocations.Length
                                        m.DataRelocations.Length sw.ElapsedMilliseconds
                                    0
                            else
                                match Rbt.Compiler.Llvm.LlvmCodeGen.compileBitcode (not noOpt) bcBytes with
                                | Error e ->
                                    eprintfn "rbtc: llvm-bc error: %s" e
                                    1
                                | Ok (m, _) ->
                                    File.WriteAllBytes(outPath, Js.Asm.AotObject.writeModule m)
                                    printfn "rbtc: llvm-bc %s: arch=%A text=%d rodata=%d data=%d symbols=%d relocs=%d datarelocs=%d (%d ms)"
                                        outPath m.Arch m.Text.Length m.Rodata.Length m.Data.Length m.Symbols.Length m.Relocations.Length
                                        m.DataRelocations.Length sw.ElapsedMilliseconds
                                    0
                        with ex ->
                            eprintfn "rbtc: llvm-bc error: %s" ex.Message
                            1)
    else
    match out with
    | _ when bad || files.Count = 0 -> usage ()
    | _ when shared ->
        let sharedTarget =
            match target with
            | Some "x86_64-linux" -> Some (Js.Asm.Target.X64, false)
            | Some "x86_64-windows" -> Some (Js.Asm.Target.X64, true)
            | Some "aarch64-linux" | Some "arm64-linux" -> Some (Js.Asm.Target.Arm64, false)
            | Some "aarch64-windows" | Some "arm64-windows" -> Some (Js.Asm.Target.Arm64, true)
            | _ -> None
        match out, sharedTarget, abi with
        | Some outPath, Some (arch, windows), (None | Some ("sysv" | "win64" | "aapcs64")) when outPath <> "" && not nonShared && (windows || not (emitObj || linkObjects.Count > 0)) ->
            let defaultAbi =
                match abi with
                | Some a -> a
                | None when arch = Js.Asm.Target.Arm64 -> "aapcs64"
                | None when windows -> "win64"
                | None -> "sysv"
            let opts = { AotFrontDoor.defaultOptions (List.ofSeq files) "" with Defines = List.ofSeq defines; WholeProgram = wholeProgram }
            compileShared arch opts windows noHeap defaultAbi (List.ofSeq linkObjects) emitObj outPath
        | _ -> usage ()
    | _ when abi.IsSome || noHeap || emitObj || linkObjects.Count > 0 -> usage ()
    | _ when run && (target.IsSome || kernel || dump * 8 > buffer) -> usage ()
    | _ when run ->
        let mem = if buffer > 0 then Runtime.InteropServices.NativeMemory.AllocZeroed(unativeint buffer) else NativeInterop.NativePtr.nullPtr<byte> |> NativeInterop.NativePtr.toVoidPtr
        try
            try
                let opts = { AotFrontDoor.defaultOptions (List.ofSeq files) entry with EntryArgs = List.ofSeq args; Defines = List.ofSeq defines; PreemptPoll = preemptPoll; DynamicRbo = dynamicRbo; EmitFSharpMeta = emitFSharpMeta; ExtraExports = List.ofSeq extraExports; VerifySpinLocks = verifySpinLocks; WholeProgram = wholeProgram }
                let p = int64 (NativeInterop.NativePtr.toNativeInt (NativeInterop.NativePtr.ofVoidPtr<byte> mem))
                let r = AotFrontDoor.runNative opts (if buffer > 0 then [ p ] else [])
                printfn "result %d" r
                for w in 0 .. dump - 1 do
                    printfn "w%d %d" w (Runtime.InteropServices.Marshal.ReadInt64(nativeint p, w * 8))
                0
            with ex ->
                eprintfn "rbtc: error: %s" ex.Message
                1
        finally
            if buffer > 0 then Runtime.InteropServices.NativeMemory.Free mem
    | None -> usage ()
    | Some outPath ->
        let parsedArch =
            match target with
            | None -> Some Js.Asm.Target.current
            | Some t -> Js.Asm.Target.parseArch t
        match parsedArch with
        | None ->
            eprintfn "rbtc: error: unknown --target '%s' (expected x64, arm64, ppc64, ppc64-be, ppc32, or ppc32-be)" (Option.defaultValue "" target)
            2
        | Some arch ->
            Js.Asm.Target.withTarget arch (fun () ->
                try
                    let sw = Diagnostics.Stopwatch.StartNew()
                    let opts = { AotFrontDoor.defaultOptions (List.ofSeq files) entry with EntryArgs = List.ofSeq args; Defines = List.ofSeq defines; PreemptPoll = preemptPoll; DynamicRbo = dynamicRbo; EmitFSharpMeta = emitFSharpMeta; ExtraExports = List.ofSeq extraExports; VerifySpinLocks = verifySpinLocks; WholeProgram = wholeProgram }
                    let m = AotFrontDoor.compile opts
                    File.WriteAllBytes(outPath, Js.Asm.AotObject.writeModule m)
                    printfn "rbtc: %s: arch=%A text=%d rodata=%d data=%d symbols=%d relocs=%d datarelocs=%d got=%d (%d ms)"
                        outPath m.Arch m.Text.Length m.Rodata.Length m.Data.Length m.Symbols.Length m.Relocations.Length
                        m.DataRelocations.Length m.GotEntries.Length sw.ElapsedMilliseconds
                    // Companion modules, next to OUT: the crypto routines the program calls (".crypto.rbo") and
                    // the F# runtime builtins it calls (".runtime.rbo"). Each is written only when needed.
                    let maybePurePic (r: Js.Asm.AotObject.AotModule) =
                        if dynamicRbo && r.Arch = Js.Asm.Target.X64 && not r.IsPurePic then
                            Js.Asm.AotObject.lowerToPurePicGot [] r
                        else r
                    let companion (ext: string) (what: string) (mo: Js.Asm.AotObject.AotModule option) =
                        match mo with
                        | Some r ->
                            let r = maybePurePic r
                            let p = Path.ChangeExtension(outPath, ext)
                            File.WriteAllBytes(p, Js.Asm.AotObject.writeModule r)
                            printfn "rbtc: %s: %s text=%d symbols=%d relocs=%d got=%d" p what r.Text.Length r.Symbols.Length r.Relocations.Length r.GotEntries.Length
                            [ r ]
                        | None -> []
                    let stubs = if kernel then Some (AotFrontDoor.kernelRuntime ()) else None
                    let companions =
                        companion ".crypto.rbo" "crypto routines" (AotFrontDoor.cryptoRoutinesFor m)
                        @ companion ".kernel.rbo" "kernel runtime stubs" stubs
                        @ companion ".runtime.rbo" "runtime builtins" (AotFrontDoor.runtimeBuiltinsForAll opts (m :: Option.toList stubs))
                    let provided = (m :: companions) |> Seq.collect (fun r -> r.Symbols) |> Seq.map (fun s -> s.Name) |> Set.ofSeq
                    let undefined =
                        (m :: companions) |> List.collect AotFrontDoor.undefinedSymbols
                        |> List.filter (fun s -> not (provided.Contains s)) |> List.distinct |> List.sort
                    printfn "undefined:"
                    for s in undefined do printfn "  %s" s
                    0
                with ex ->
                    eprintfn "rbtc: error: %s" ex.Message
                    1)
