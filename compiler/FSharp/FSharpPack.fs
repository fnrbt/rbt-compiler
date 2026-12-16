/// The F# language pack: everything the F# front-end
/// (experiments/fcs-renderer/FSharpLayoutCompiler) adds to the generic backend.
///
/// Install it with `Js.IR.Backend.install Js.FSharpBackend.Pack.pack` before the
/// first compilation. Nothing under compiler/FSharp/ is referenced by the generic
/// backend or by the JS engine.
module Js.FSharpBackend.Pack

open Js.IR

let pack : Backend.LanguagePack =
    { Name = "fsharp"
      SourceInputs = [ "compiler/FSharp"; "js/FSharpRuntime/FSharpRuntimeBuiltins.fs" ]
      BuiltinFacts = BuiltinFacts.facts
      HeapRecords = HeapRecords.recognize
      CoreLowering = Ops.coreLowering
      InlineBuiltins = CodeGen.inlineBuiltins
      RawBoxValues = Some ClosureBoxes.rawFloatBoxHook
      LinearPasses = LinearPasses.programPasses
      LowIrPassesBeforeCse = LowIRPasses.beforeCse
      LowIrPassesAfterCse = LowIRPasses.afterCse
      LowIrRules = { CseBuiltinRules = LowIRPasses.cseBuiltinRules }
      LowIrVerifyPasses = [] }
