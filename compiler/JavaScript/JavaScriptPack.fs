/// The JavaScript language pack: what the JS engine adds to the generic backend.
///
/// The JS engine installs it with `Js.IR.Backend.install` when the runtime starts
/// (js/Program.fs, ensureJitInitialized); a process running the F# compiler has
/// both packs installed. Op families move in here from the shared compiler one at
/// a time: docs/FCS-JS-SEPARATION-AUDIT.md lists what is left.
module Js.JavaScriptBackend.Pack

open Js.IR

let pack : Backend.LanguagePack =
    { Backend.generic with
        Name = "javascript"
        SourceInputs = [ "compiler/JavaScript" ]
        BuiltinFacts =
            [ "baseline_indexed_get",
              { BuiltinMetadata.packBuiltinFactsOf SemanticDomains.JavaScriptSemantics with
                  RootArgs = BuiltinMetadata.RootArgsAt [ 0; 1 ]
                  Result = BuiltinMetadata.ResultIsRoot }
              "js_get_by_val",
              { BuiltinMetadata.packBuiltinFactsOf SemanticDomains.JavaScriptSemantics with
                  RootArgs = BuiltinMetadata.RootArgsAt [ 0; 1 ]
                  Result = BuiltinMetadata.ResultIsRoot }
              "js_set_by_val",
              { BuiltinMetadata.packBuiltinFactsOf SemanticDomains.JavaScriptSemantics with
                  RootArgs = BuiltinMetadata.RootArgsAt [ 0; 1; 2 ]
                  Result = BuiltinMetadata.ResultIsRoot }
              "objDynMapRead",
              { BuiltinMetadata.packBuiltinFactsOf SemanticDomains.JavaScriptSemantics with
                  RootArgs = BuiltinMetadata.RootArgsAt [ 0; 1; 2 ]
                  Result = BuiltinMetadata.ResultIsRoot }
              "browser_execute_page_script",
              { BuiltinMetadata.packBuiltinFactsOf SemanticDomains.JavaScriptSemantics with
                  RootArgs = BuiltinMetadata.RootArgsAt [ 1 ]
                  Result = BuiltinMetadata.ResultIsRoot }
              "browser_execute_module_script",
              { BuiltinMetadata.packBuiltinFactsOf SemanticDomains.JavaScriptSemantics with
                  RootArgs = BuiltinMetadata.RootArgsAt [ 1 ]
                  Result = BuiltinMetadata.ResultIsRoot }
              "browser_execute_classic_script",
              { BuiltinMetadata.packBuiltinFactsOf SemanticDomains.JavaScriptSemantics with
                  RootArgs = BuiltinMetadata.RootArgsAt [ 1 ]
                  Result = BuiltinMetadata.ResultIsRoot }
              // The RangeError throwers next to js_throw_range_error (TypedPtr.PrebuiltRangeError).
              "js_throw_dataview_range_error", BuiltinMetadata.packBuiltinFactsOf SemanticDomains.JavaScriptSemantics
              "js_throw_buffer_type_error", BuiltinMetadata.packBuiltinFactsOf SemanticDomains.JavaScriptSemantics
              "js_throw_invalid_string_length", BuiltinMetadata.packBuiltinFactsOf SemanticDomains.JavaScriptSemantics
              "js_throw_out_of_memory", BuiltinMetadata.packBuiltinFactsOf SemanticDomains.JavaScriptSemantics ] }
