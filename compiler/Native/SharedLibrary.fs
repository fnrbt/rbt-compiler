/// Sources -> one self-contained native shared library (ELF DSO or PE DLL): the program, the runtime
/// it needs and an ABI adapter per native entry (TypedLower.NativeExportSpec). The first call into the
/// library runs the module initialisers. Without a heap there are neither runtime nor initialisers.
module Js.Native.SharedLibrary

open System.IO
open Js.IR
open Js.Asm.AotObject

module TL = Rbt.Compiler.FSharpFrontend.TypedLower

[<Literal>]
let private HeapBytesPerSemispace = 0x100_0000 // 16 MiB

[<Literal>]
let private InitEntry = "__rbt_shared_init"

/// Explicit blocking-release helpers called by rbt_heap_leave / rbt_heap_reenter (SharedRuntime defines them).
[<Literal>]
let private HeapLeaveSymbol = "__rbt_heap_leave"

[<Literal>]
let private HeapReenterSymbol = "__rbt_heap_reenter"

/// Module initialization runs <main> while holding the heap lock with .Lrbt_init_state = 1,
/// so releasing the lock via a foreign call or rbt_heap_leave during <main> would expose a
/// partly initialized library or deadlock waiting threads.
let private rejectForeignInitialization (lowered: AotFrontDoor.Lowered) : unit =
    let functions = lowered.Program.Functions |> List.map (fun f -> f.Name, f) |> Map.ofList
    let visited = System.Collections.Generic.HashSet<string>(System.StringComparer.Ordinal)
    let mutable tableReached = false
    let reject what (path: string list) =
        failwithf "shared library module initialization cannot call '%s' (via %s)"
            what (String.concat " -> " (List.rev path))
    let rec walk (path: string list) (expr: LowIR.Expr) =
        let reach p name =
            if visited.Add name then
                match functions.TryFind name with
                | Some f -> walk (name :: p) f.Body
                | None -> ()
        let stack = System.Collections.Generic.Stack<LowIR.Expr>()
        stack.Push expr
        while stack.Count > 0 do
            let node = stack.Pop()
            match node with
            | LowIR.LetPrim(_, LowIR.LowIntrinsic(Types.SymbolAddress name), _, _) ->
                if (TL.tryWin64Call name).IsSome then reject name path
            | LowIR.LetPrim(_, (LowIR.LowBuiltin "rbt_heap_leave" | LowIR.LowSemanticBuiltin { Name = "rbt_heap_leave" }), _, _) ->
                reject "rbt_heap_leave" path
            | LowIR.Call(_, name, _, _) | LowIR.JsCall(_, name, _, _, _) | LowIR.LetFuncAddr(_, name, _) ->
                reach path name
            | LowIR.CallIndirect _ | LowIR.JsCallIndirect _ when not tableReached ->
                tableReached <- true
                for name in lowered.Table do reach path name
            | _ -> ()
            LowIR.iterExprSteps stack.Push node
    walk [ "<main>" ] lowered.Program.Main

/// A library has no user entry, so lower a synthetic one after the sources. It goes last because the
/// front end takes its project options from the first file.
let private lower (opts: AotFrontDoor.Options) (noHeap: bool) : AotFrontDoor.Lowered =
    let dir = Directory.CreateTempSubdirectory "rbtc-shared-"
    try
        let init = Path.Combine(dir.FullName, "SharedInit.fs")
        File.WriteAllText(init, "module __RbtSharedInit\nlet " + InitEntry + " (x:int) = 0\n")
        AotFrontDoor.lowerSourcesWith (if noHeap then TL.buildStatelessSharedEntryMain else TL.buildSharedEntryMain)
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
/// code cannot be reordered. Only the adapters of private callbacks and the Win64 call bridges may be
/// left undefined: the program takes their addresses, never those of the public exports.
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
        |> List.filter (fun s ->
            not (s = HeapLeaveSymbol || s = HeapReenterSymbol
                 || exported.Contains s || callbacks.Contains s
                 || (TL.tryWin64Call s).IsSome))
        |> List.distinct
    if not missing.IsEmpty then
        failwithf "shared library has undefined symbols: %s" (String.concat ", " missing)
    modules

/// Compile `opts.Sources` to the library `output` for target `arch` (X64 or Arm64).
/// `defaultAbi` ("sysv", "win64", or "aapcs64") applies to entries that do not state one.
/// Entry, EntryArgs and ExtraExports are ignored. Returns the exported names.
/// `noHeap` leaves out the heap and its runtime; a program that needs them is an error (`SharedNoHeap`).
/// `linkObjects` (Windows only) are linked in; they define the C functions of `win64:` intrinsics.
/// `emitObj` (Windows only) writes the unlinked COFF object instead (`SharedObject.emitObjectForArch`).
let compileForArch (arch: Js.Asm.Target.Arch) (opts: AotFrontDoor.Options) (windows: bool) (noHeap: bool) (defaultAbi: string) (linkObjects: string list) (emitObj: bool) (output: string) : string list =
    Js.Asm.Target.withTarget arch (fun () ->
        let lowered = lower opts noHeap
        let specs = resolveExports lowered.Program
        let modules =
            if noHeap then [ SharedNoHeap.compile opts lowered.Program specs ]
            else
                rejectForeignInitialization lowered
                compileModules opts lowered specs
        let win64Calls =
            modules
            |> List.collect AotFrontDoor.undefinedSymbols
            |> List.filter (fun s -> (TL.tryWin64Call s).IsSome)
            |> List.distinct
        if not windows && not win64Calls.IsEmpty then
            failwith "win64: intrinsics need a Windows target (--target x86_64-windows or aarch64-windows)"
        let setup =
            if not noHeap then SharedExports.EntrySetup.Heap
            elif win64Calls.IsEmpty then SharedExports.EntrySetup.Bare
            else SharedExports.EntrySetup.ZeroContext
        let assembly =
            [ SharedObject.emitForArch arch windows modules
              SharedObject.emitWin64CallsForArch arch (not noHeap) win64Calls
              if not noHeap then SharedRuntime.emitForArch arch windows HeapBytesPerSemispace lowered.Literals.Length
              SharedExports.emitForArch arch windows setup defaultAbi specs ]
            |> String.concat "\n"
        let exports = specs |> List.filter (fun spec -> spec.Public) |> List.map (fun spec -> spec.ExportName)
        if emitObj then SharedObject.emitObjectForArch arch output exports assembly
        else SharedObject.linkForArch arch windows linkObjects output exports assembly
        exports)

let compile (opts: AotFrontDoor.Options) (windows: bool) (noHeap: bool) (defaultAbi: string) (linkObjects: string list) (emitObj: bool) (output: string) : string list =
    compileForArch Js.Asm.Target.X64 opts windows noHeap defaultAbi linkObjects emitObj output
