/// The backend's front-end configuration: a "language pack".
///
/// The shared backend (HighLang -> Core -> CFG/SSA -> CPS -> Linearity -> LowIR
/// -> LowCodeGen) is generic. Everything a particular front-end adds on top -
/// builtins the code generator emits inline, optimizer passes over shapes only
/// that front-end produces - is described by a LanguagePack value and handed to
/// the backend with `install`. Nothing in the generic pipeline names a pack.
///
///   * The JS engine installs Js.JavaScriptBackend.Pack.pack (compiler/JavaScript/).
///   * The F# compiler also installs Js.FSharpBackend.Pack.pack (compiler/FSharp/).
///   * Wasm CPS compilation installs WasmEngine.WasmPack.pack (wasm/).
///
/// The configuration is process-wide, like the rest of the backend's wiring
/// (LowerToLowIR.funcTableBaseAddr and friends): install before the first
/// compilation. The set of packs is also part of the identity of the JS runtime
/// snapshot (the runtime builtins are compiled under what is installed), so the
/// snapshot cache is keyed on `current().Name` - see Js.Program.
module Js.IR.Backend

type LanguagePack = {
    /// Identifies the configuration. Part of the runtime-snapshot cache key.
    Name: string
    /// Repo-relative files/directories, beyond the generic backend, whose
    /// contents determine the code generated under this pack.
    SourceInputs: string list
    /// Facts about the pack's runtime builtins that the generic tables in
    /// BuiltinMetadata would otherwise have to name: semantic domain, which
    /// arguments are heap references, whether the result is one.
    BuiltinFacts: (string * BuiltinMetadata.PackBuiltinFacts) list
    /// The builtin names that allocate a heap record, and of which kind.
    HeapRecords: string -> BuiltinMetadata.PackHeapRecord option
    /// HLToCore: the pack's HighLang builtins that lower to Core expressions, not to a call.
    CoreLowering: SemanticDomains.SemanticBuiltinRef -> Core.Expr list -> Core.Expr option
    /// Inline code generators (and the codegen facts that go with them) for the
    /// pack's builtins. LowCodeGen has no name-keyed arm for any of them.
    InlineBuiltins: LowCodeGen.InlineBuiltin list
    /// ClosureConvert: which variables hold raw 64-bit values that must be
    /// tagged through a (32-bit) box, and how.
    RawBoxValues: ClosureConvert.RawBoxValueHook option
    /// Whole-program passes over the linear IR, run in this order right after
    /// linearization.
    LinearPasses: Linearity.ProgramPass list
    /// Whole-function LowIR passes, run in this order before the generic CSE.
    LowIrPassesBeforeCse: LowIROptimize.FunctionPass list
    /// Whole-function LowIR passes, run in this order after the generic CSE.
    LowIrPassesAfterCse: LowIROptimize.FunctionPass list
    /// Rules embedded in the generic LowIR CSE walk that only act on pack IR.
    LowIrRules: LowIROptimize.PackRules
    /// Static LowIR verification passes run on request via IrVerify.
    LowIrVerifyPasses: IrVerify.LowIrVerifyPass list
}

/// The generic backend: no pack builtins, no pack passes.
let generic : LanguagePack =
    { Name = "generic"
      SourceInputs = []
      BuiltinFacts = []
      HeapRecords = fun _ -> None
      CoreLowering = fun _ _ -> None
      InlineBuiltins = []
      RawBoxValues = None
      LinearPasses = []
      LowIrPassesBeforeCse = []
      LowIrPassesAfterCse = []
      LowIrRules = { CseBuiltinRules = [] }
      LowIrVerifyPasses = [] }

let mutable private installed : LanguagePack list = []
let mutable private pendingLazy : (string * (unit -> LanguagePack)) list = []
let mutable private extraPackNames : string list = []
let mutable private cachedCombined : LanguagePack option = None
let private installGate = obj()

/// The installed packs as one configuration: lists in install order, the first
/// answer of a recognizer or hook. Names are sorted, so the order of install does
/// not change the snapshot key.
let private combined (packs: LanguagePack list) : LanguagePack =
    let firstHook pick = packs |> List.tryPick pick
    match packs with
    | [] -> generic
    | _ ->
        { Name = packs |> List.map _.Name |> List.sort |> String.concat "+"
          SourceInputs = packs |> List.collect _.SourceInputs
          BuiltinFacts = packs |> List.collect _.BuiltinFacts
          HeapRecords = fun name -> packs |> List.tryPick (fun pack -> pack.HeapRecords name)
          CoreLowering = fun builtin args -> packs |> List.tryPick (fun pack -> pack.CoreLowering builtin args)
          InlineBuiltins = packs |> List.collect _.InlineBuiltins
          RawBoxValues = firstHook _.RawBoxValues
          LinearPasses = packs |> List.collect _.LinearPasses
          LowIrPassesBeforeCse = packs |> List.collect _.LowIrPassesBeforeCse
          LowIrPassesAfterCse = packs |> List.collect _.LowIrPassesAfterCse
          LowIrRules =
            { CseBuiltinRules =
                packs |> List.collect _.LowIrRules.CseBuiltinRules }
          LowIrVerifyPasses = packs |> List.collect _.LowIrVerifyPasses }

let private applyInstallLocked (pack: LanguagePack) =
    if not (installed |> List.exists (fun other -> other.Name = pack.Name)) then
        let next = installed @ [ pack ]
        let all = combined next
        BuiltinMetadata.setPackBuiltinFacts all.BuiltinFacts
        BuiltinMetadata.setPackHeapRecords all.HeapRecords
        HLToCore.packBuiltinLowering <- all.CoreLowering
        LowCodeGen.setPackInlineBuiltins all.InlineBuiltins
        ClosureConvert.packRawBoxValueHook <- all.RawBoxValues
        Linearity.packProgramPasses <- all.LinearPasses
        LowIROptimize.packPassesBeforeCse <- all.LowIrPassesBeforeCse
        LowIROptimize.packPassesAfterCse <- all.LowIrPassesAfterCse
        LowIROptimize.packRules <- all.LowIrRules
        IrVerify.packPasses <- all.LowIrVerifyPasses
        // A concurrent first use must not return before its emitters and
        // metadata are ready. Only registration is serialized here.
        System.Threading.Volatile.Write(&cachedCombined, Some all)
        System.Threading.Volatile.Write(&installed, next)

/// Force any lazily registered packs to materialize and install.
let ensureInstalled () : unit =
    if not (System.Threading.Volatile.Read(&pendingLazy)).IsEmpty then
        lock installGate (fun () ->
            let pending = pendingLazy
            if not pending.IsEmpty then
                pendingLazy <- []
                for (name, load) in pending do
                    if not (installed |> List.exists (fun other -> other.Name = name)) then
                        applyInstallLocked (load ()))

/// Record a pack name for `currentName ()` (snapshot path resolution) without
/// loading its assembly or running it during `ensureInstalled ()`.
let registerPackName (name: string) : unit =
    if not (System.Threading.Volatile.Read(&extraPackNames) |> List.contains name) then
        lock installGate (fun () ->
            if not (extraPackNames |> List.contains name) then
                extraPackNames <- extraPackNames @ [ name ])

/// Names of all eager, lazy, and name-only registered packs (sorted, "+"-joined) without forcing lazy loads.
let currentName () : string =
    let names =
        [ for p in System.Threading.Volatile.Read(&installed) -> p.Name
          for (n, _) in System.Threading.Volatile.Read(&pendingLazy) -> n
          for n in System.Threading.Volatile.Read(&extraPackNames) -> n ]
        |> List.distinct
        |> List.sort
    match names with
    | [] -> "generic"
    | _ -> String.concat "+" names

/// The installed configuration (`generic` until a front-end installs a pack).
let current () : LanguagePack =
    ensureInstalled ()
    match System.Threading.Volatile.Read(&cachedCombined) with
    | Some c -> c
    | None -> combined (System.Threading.Volatile.Read(&installed))

/// Register a language pack to be materialized on first `current ()` call.
let installLazy (name: string) (load: unit -> LanguagePack) : unit =
    BuiltinMetadata.setEnsureInstalledHook ensureInstalled
    let alreadyPresent () =
        (System.Threading.Volatile.Read(&installed) |> List.exists (fun other -> other.Name = name))
        || (System.Threading.Volatile.Read(&pendingLazy) |> List.exists (fun (n, _) -> n = name))
    if not (alreadyPresent ()) then
        lock installGate (fun () ->
            if not (installed |> List.exists (fun other -> other.Name = name))
               && not (pendingLazy |> List.exists (fun (n, _) -> n = name)) then
                pendingLazy <- pendingLazy @ [ (name, load) ])

/// Add a language pack. Installing one already present does nothing.
let install (pack: LanguagePack) : unit =
    let contains packs = packs |> List.exists (fun other -> other.Name = pack.Name)
    if not (contains (System.Threading.Volatile.Read(&installed))) then
        lock installGate (fun () ->
            pendingLazy <- pendingLazy |> List.filter (fun (n, _) -> n <> pack.Name)
            applyInstallLocked pack)
