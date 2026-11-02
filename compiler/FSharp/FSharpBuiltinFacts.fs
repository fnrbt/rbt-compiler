/// Metadata for the F# pack's runtime builtins (js/FSharpRuntime/): what the
/// generic backend needs to know about a builtin it has no table entry for.
/// Supplied through the pack (Backend.LanguagePack.BuiltinFacts) so that a new
/// F# builtin does not add a name to the shared compiler/IR/BuiltinMetadata.fs.
///
/// (The F# builtins that predate the pack mechanism are still named in the
/// shared tables; only builtins added since are listed here.)
module Js.FSharpBackend.BuiltinFacts

open Js.IR
open Js.IR.SemanticDomains
open Js.IR.BuiltinMetadata

let private referenceResult (rootArgs: int list) : PackBuiltinFacts =
    { Domain = FSharpSemantics; RootArgs = rootArgs; Result = ResultIsRoot }

let facts : (string * PackBuiltinFacts) list =
    [ // String(char[]): argument 0 is the compact code-unit array, the result a string.
      "fsharp_string_from_char_array", referenceResult [ 0 ]
      // The clock behind Stopwatch: no arguments, a raw integer.
      "fsharp_clock_ms", { Domain = FSharpSemantics; RootArgs = []; Result = ResultIsNonRoot }
      // The collection count, behind the identity table.
      "fsharp_gc_count", { Domain = FSharpSemantics; RootArgs = []; Result = ResultIsNonRoot } ]
