/// Sources -> one self-contained native shared library (ELF DSO or PE DLL): the program, the runtime
/// it needs and an ABI adapter per native entry (TypedLower.NativeExportSpec). The first call into the
/// library runs the module initialisers.
module Js.Native.SharedLibrary

open System.IO
open Js.IR
open Js.Asm.AotObject

module TL = Rbt.Compiler.FSharpFrontend.TypedLower

[<Literal>]
let private HeapBytesPerSemispace = 0x100_0000 // 16 MiB

[<Literal>]
let private InitEntry = "__rbt_shared_init"

/// A library has no user entry, so lower a synthetic one after the sources. It goes last because the
/// front end takes its project options from the first file.
let private lower (opts: AotFrontDoor.Options) : AotFrontDoor.Lowered =
    let dir = Directory.CreateTempSubdirectory "rbtc-shared-"
    try
        let init = Path.Combine(dir.FullName, "SharedInit.fs")
        File.WriteAllText(init, "module __RbtSharedInit\nlet " + InitEntry + " (x:int) = 0\n")
        AotFrontDoor.lowerSourcesWith TL.buildSharedEntryMain
            { opts with Sources = opts.Sources @ [ init ]; Entry = InitEntry; EntryArgs = [ 0L ] }
    finally
        dir.Delete true

/// The native entries with their LowIR labels. An adapter passes exactly the declared parameters, so
/// lowering must not have added any (`this`, a closure environment, a heap-entry slot set).
let private resolveExports (low: LowIR.Program) : TL.NativeExportSpec list =
    let functions = low.Functions |> List.map (fun f -> f.Name, f) |> Map.ofList
    let names = functions |> Map.toSeq |> Seq.map fst |> Set.ofSeq
    let specs =
        TL.nativeExports () |> List.map (fun spec ->
            match AotFrontDoor.tryResolveLabel names spec.InternalLabel with
            | None -> failwithf "native entry '%s' (internal label '%s') is missing from LowIR" spec.ExportName spec.InternalLabel
            | Some label ->
                let f = functions[label]
                if f.ThisParam || f.EnvParam || f.Params.Length <> spec.ParamKinds.Length then
                    failwithf "native entry '%s' has hidden parameters: declared %d, lowered %d"
                        spec.ExportName spec.ParamKinds.Length f.Params.Length
                { spec with InternalLabel = label })
    if not (specs |> List.exists (fun spec -> spec.Public)) then
        failwith "a shared library needs at least one public native export ([<NativeExport>])"
    specs

/// The program and the runtime it reaches. The modules must be emitted whole, not through
/// `linkStatic`: branches to a module's own helpers are already patched and have no relocation, so its
/// code cannot be reordered. Only the adapters of private callbacks may be left undefined: the program
/// takes their addresses, never those of the public exports.
let private compileModules (opts: AotFrontDoor.Options) (lowered: AotFrontDoor.Lowered) (specs: TL.NativeExportSpec list) : AotModule list =
    let labels = specs |> List.map (fun spec -> spec.InternalLabel)
    let program = AotFrontDoor.compileLowered { opts with ExtraExports = labels } lowered
    let mods = program :: SharedRuntime.stubs ()
    let companions =
        Option.toList (AotFrontDoor.cryptoRoutinesFor program)
        @ Option.toList (AotFrontDoor.runtimeBuiltinsForAllWithRoots opts [ "rt_heap_window_init" ] mods)
    let modules = mods @ companions
    // `undefinedSymbols` already resolves a module's references to its own symbols, private ones
    // included. Across modules only exported symbols are visible.
    let exported =
        modules
        |> Seq.collect (fun m -> m.Symbols)
        |> Seq.filter (fun s -> s.IsExported)
        |> Seq.map (fun s -> s.Name)
        |> Set.ofSeq
    let callbacks = specs |> List.filter (fun spec -> not spec.Public) |> List.map (fun spec -> spec.ExportName) |> Set.ofList
    let missing =
        modules
        |> List.collect AotFrontDoor.undefinedSymbols
        |> List.filter (fun s -> not (exported.Contains s || callbacks.Contains s))
        |> List.distinct
    if not missing.IsEmpty then
        failwithf "shared library has undefined symbols: %s" (String.concat ", " missing)
    modules

/// Compile `opts.Sources` to the library `output`. `defaultAbi` ("sysv" or "win64") applies to entries
/// that do not state one. Entry, EntryArgs and ExtraExports are ignored. Returns the exported names.
/// The library is always x86_64, whatever the compiler's own architecture or RBT_TARGET_ARCH.
let compile (opts: AotFrontDoor.Options) (windows: bool) (defaultAbi: string) (output: string) : string list =
    Js.Asm.Target.withTarget Js.Asm.Target.X64 (fun () ->
        let lowered = lower opts
        let specs = resolveExports lowered.Program
        let modules = compileModules opts lowered specs
        let assembly =
            [ SharedObject.emit windows modules
              SharedRuntime.emit windows HeapBytesPerSemispace lowered.Literals.Length
              SharedExports.emit windows defaultAbi specs ]
            |> String.concat "\n"
        let exports = specs |> List.filter (fun spec -> spec.Public) |> List.map (fun spec -> spec.ExportName)
        SharedObject.link windows output exports assembly
        exports)
