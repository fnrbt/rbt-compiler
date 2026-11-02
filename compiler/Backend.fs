/// The backend's front-end configuration: a "language pack".
///
/// The shared backend (HighLang -> Core -> CFG/SSA -> CPS -> Linearity -> LowIR
/// -> LowCodeGen) is generic. Everything a particular front-end adds on top -
/// builtins the code generator emits inline, optimizer passes over shapes only
/// that front-end produces - is described by a LanguagePack value and handed to
/// the backend with `install`. Nothing in the generic pipeline names a pack.
///
///   * The JS engine installs nothing: it runs `generic` (no pack builtins, no
///     pack passes).
///   * The F# compiler installs Js.FSharpBackend.Pack.pack (compiler/FSharp/).
///
/// The configuration is process-wide, like the rest of the backend's wiring
/// (LowerToLowIR.funcTableBaseAddr and friends): install it once, before the
/// first compilation. It is also part of the identity of the JS runtime snapshot
/// (the runtime builtins are compiled under whatever pack is installed), so the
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
}

/// The generic backend: no pack builtins, no pack passes. This is what the JS
/// engine runs.
let generic : LanguagePack =
    { Name = "generic"
      SourceInputs = []
      BuiltinFacts = []
      HeapRecords = fun _ -> None
      InlineBuiltins = []
      RawBoxValues = None
      LinearPasses = []
      LowIrPassesBeforeCse = []
      LowIrPassesAfterCse = []
      LowIrRules = { ForwardPackedAggregateFields = false } }

let mutable private installed : LanguagePack = generic

/// The installed configuration (`generic` unless a front-end installed a pack).
let current () : LanguagePack = installed

/// Install a language pack. Call once, before the first compilation.
let install (pack: LanguagePack) : unit =
    installed <- pack
    BuiltinMetadata.setPackBuiltinFacts pack.BuiltinFacts
    BuiltinMetadata.setPackHeapRecords pack.HeapRecords
    LowCodeGen.setPackInlineBuiltins pack.InlineBuiltins
    ClosureConvert.packRawBoxValueHook <- pack.RawBoxValues
    Linearity.packProgramPasses <- pack.LinearPasses
    LowIROptimize.packPassesBeforeCse <- pack.LowIrPassesBeforeCse
    LowIROptimize.packPassesAfterCse <- pack.LowIrPassesAfterCse
    LowIROptimize.packRules <- pack.LowIrRules
