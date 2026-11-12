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
                  Result = BuiltinMetadata.ResultIsRoot } ] }
