/// AOT front door: typed F# sources -> one relocatable `AotModule`, without the JS runtime.
///
/// The program is the front end's entry program (`TypedLower.buildEntryMain`): module
/// initialisers in file order, then the entry call. Its entry-convention wrapper is the
/// exported symbol `<main>` (argument 0 = the runtime context).
///
/// Closure calls address the function table through the link-time symbol
/// `FunctionTableSymbol` (`LowerToLowIR.funcTableSymbol`). This module emits that table into
/// the module's `.data`: slot i is an absolute relocation to the function lowering assigned
/// index i, and every such function is kept even when only the table reaches it.
module Js.Native.AotFrontDoor

open Js.IR
open Js.IR.Types
open Js.IR.CompileTarget
open Js.Asm
open Js.Asm.AotObject

module HL = Js.IR.HighLang
module TL = Rbt.Compiler.FSharpFrontend.TypedLower

/// Data symbol of the function table in modules this front door emits.
[<Literal>]
let FunctionTableSymbol = "__rbt_functable"

/// Entry-convention wrapper exported by every module this front door emits.
[<Literal>]
let EntrySymbol = "<main>"

type Options =
    { /// F# source files, in compilation order.
      Sources: string list
      /// Unqualified name of the top-level function called after the module initialisers.
      Entry: string
      /// Literal integer arguments for the entry call.
      EntryArgs: int64 list
      /// Conditional-compilation symbols (`#if X`), passed to the front end as `--define:X`.
      Defines: string list
      /// GC trampoline and heap-exhausted symbols the generated code calls (defined by the runtime).
      GcTrampolineSymbol: string
      HeapExhaustedSymbol: string }

let defaultOptions sources entry =
    { Sources = sources
      Entry = entry
      EntryArgs = []
      Defines = []
      GcTrampolineSymbol = "rt_gc"
      HeapExhaustedSymbol = "rt_oom" }

/// Install the language packs a freestanding F# program needs (idempotent).
let installPacks () =
    Backend.install Js.FSharpBackend.Pack.pack
    Backend.install Js.MachineBackend.Pack.pack
    Backend.install Js.CryptoBackend.Pack.pack

/// Lower with a link-time function table: indices are handed out by counting, the table base is
/// `FunctionTableSymbol`. Restores LowerToLowIR's hooks afterwards. Returns the lowered program and
/// the table (function name per index).
let private lowerWithSymbolicTable (lower: unit -> LowIR.Program) : LowIR.Program * string[] =
    let savedBase = LowerToLowIR.funcTableBaseAddr
    let savedRegister = LowerToLowIR.funcTableRegister
    let savedPatch = LowerToLowIR.funcTablePatch
    let savedSymbol = LowerToLowIR.funcTableSymbol
    let mutable next = 0
    LowerToLowIR.funcTableBaseAddr <- 0L
    LowerToLowIR.funcTableRegister <- fun _ -> (let i = next in next <- next + 1; i)
    LowerToLowIR.funcTablePatch <- fun _ _ -> ()
    LowerToLowIR.funcTableSymbol <- Some FunctionTableSymbol
    try
        let low = lower ()
        let table = Array.create next ""
        for KeyValue(name, idx) in LowerToLowIR.getLinearityFuncTableIndices () do
            if idx >= 0 && idx < next then table.[idx] <- name
        low, table
    finally
        LowerToLowIR.funcTableBaseAddr <- savedBase
        LowerToLowIR.funcTableRegister <- savedRegister
        LowerToLowIR.funcTablePatch <- savedPatch
        LowerToLowIR.funcTableSymbol <- savedSymbol

/// Append the function table to `m` as `.data` symbol `FunctionTableSymbol` (exported, 8 bytes per
/// slot, each an absolute relocation to its function; an unassigned slot stays 0).
let appendFunctionTable (m: AotModule) (table: string[]) : AotModule =
    let defined = m.Symbols |> Array.map (fun s -> s.Name) |> Set.ofArray
    for name in table do
        if name <> "" && not (defined.Contains name) then
            failwithf "AotFrontDoor: function table entry '%s' has no code in the module" name
    let baseOff = (m.Data.Length + 7) &&& ~~~7
    let data = Array.append (Array.append m.Data (Array.zeroCreate (baseOff - m.Data.Length))) (Array.zeroCreate (8 * table.Length))
    let sym =
        { Name = FunctionTableSymbol
          Section = ".data"
          Offset = baseOff
          Size = 8 * table.Length
          IsExported = true
          Align = 0 }
    let relocs =
        table
        |> Array.mapi (fun i name ->
            if name = "" then None
            else Some { Section = ".data"; Offset = baseOff + 8 * i; Symbol = name; Addend = 0L })
        |> Array.choose id
    { m with
        Data = data
        Symbols = Array.append m.Symbols [| sym |]
        DataRelocations = Array.append m.DataRelocations relocs }

/// Front end -> HighLang -> CPS -> LowIR, with the symbolic function table.
let lowerSources (opts: Options) : LowIR.Program * string[] =
    installPacks ()
    TL.setSourcePaths opts.Sources
    let savedDefines = Rbt.Compiler.FSharpFrontend.TypedFrontend.defines
    Rbt.Compiler.FSharpFrontend.TypedFrontend.defines <- opts.Defines
    let main =
        try TL.buildEntryMain opts.Entry (opts.EntryArgs |> List.map (fun n -> HL.Lit(HL.LInt n)))
        finally Rbt.Compiler.FSharpFrontend.TypedFrontend.defines <- savedDefines
    lowerWithSymbolicTable (fun () ->
        let m : HL.Module = HighLangOptimize.optimizeModule { Main = main }
        let cps = Pipeline.compile m
        LowerToLowIR.lowerProgram (Linearity.linearizeProgram cps) false false)

/// Compile a lowered program (from `lowerSources`) to an AotModule with the function table in `.data`.
let compileLowered (opts: Options) (low: LowIR.Program, table: string[]) : AotModule =
    let exported = Set.ofArray table |> Set.remove "" |> Set.add EntrySymbol
    let aotOpts : LowCodeGen.AotCompileOptions =
        { Target = { Arch = Target.current; Gc = GcPolicy.semispaceCheney; Link = AotSymbolic }
          ExportedSymbols = exported
          ExternalBuiltinSymbols = Map.empty
          GcTrampolineSymbol = Some opts.GcTrampolineSymbol
          HeapExhaustedSymbol = Some opts.HeapExhaustedSymbol
          OldAllocSymbol = None
          DropUnreachableFunctions = true }
    let m = LowCodeGen.compileProgramToAotModule BuiltinRegistry.empty low false aotOpts
    appendFunctionTable m table

/// Sources -> AotModule.
let compile (opts: Options) : AotModule =
    compileLowered opts (lowerSources opts)

/// Symbols the module references but does not define (what the linker or runtime must supply).
let undefinedSymbols (m: AotModule) : string list =
    let defined = m.Symbols |> Array.map (fun s -> s.Name) |> Set.ofArray
    Seq.append (m.Relocations |> Seq.map (fun r -> r.Symbol)) (m.DataRelocations |> Seq.map (fun r -> r.Symbol))
    |> Seq.filter (fun s -> not (defined.Contains s))
    |> Seq.distinct
    |> Seq.sort
    |> List.ofSeq

/// The crypto routines `m` calls (its undefined `crypto_*` symbols, with their helpers) as a module
/// of their own, to be linked next to `m`; None when `m` calls none.
let cryptoRoutinesFor (m: AotModule) : AotModule option =
    match undefinedSymbols m |> List.filter (fun s -> s.StartsWith "crypto_") with
    | [] -> None
    | roots -> Some (Js.CryptoBackend.Pack.routinesModule roots)

