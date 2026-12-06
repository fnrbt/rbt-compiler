/// The JavaScript language pack: what the JS engine adds to the generic backend.
///
/// The JS engine installs it with `Js.IR.Backend.install` when the runtime starts
/// (js/Program.fs, ensureJitInitialized); a process running the F# compiler has
/// both packs installed. Op families move in here from the shared compiler one at
/// a time: docs/FCS-JS-SEPARATION-AUDIT.md lists what is left.
module Js.JavaScriptBackend.Pack

open Js.IR

let private bigIntBuiltin args result =
    { BuiltinMetadata.packBuiltinFactsOf SemanticDomains.JavaScriptSemantics with
        RootArgs = BuiltinMetadata.RootArgsAt args; Result = result }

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
              "eval_compile",
              { BuiltinMetadata.packBuiltinFactsOf SemanticDomains.JavaScriptSemantics with
                  RootArgs = BuiltinMetadata.RootArgsAt [ 0; 3 ]
                  Result = BuiltinMetadata.ResultIsRoot }
              "dynamic_function_compile",
              { BuiltinMetadata.packBuiltinFactsOf SemanticDomains.JavaScriptSemantics with
                  RootArgs = BuiltinMetadata.RootArgsAt [ 3 ]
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
              "regex_exec_index",
              { BuiltinMetadata.packBuiltinFactsOf SemanticDomains.JavaScriptSemantics with
                  RootArgs = BuiltinMetadata.RootArgsAt []
                  Result = BuiltinMetadata.ResultIsNonRoot }
              "coerce_toPrimitive", bigIntBuiltin [0] BuiltinMetadata.ResultIsRoot
              "bi_from_i64", bigIntBuiltin [] BuiltinMetadata.ResultIsRoot
              "bi_from_float", bigIntBuiltin [] BuiltinMetadata.ResultIsRoot
              "js_bigint_from_string", bigIntBuiltin [0] BuiltinMetadata.ResultIsRoot
              "bi_string", bigIntBuiltin [0] BuiltinMetadata.ResultIsRoot
              "bi_truncate", bigIntBuiltin [0] BuiltinMetadata.ResultIsRoot
              "bi_float_bits", bigIntBuiltin [0] BuiltinMetadata.ResultIsNonRoot
              "bi_compare", bigIntBuiltin [0;1] BuiltinMetadata.ResultIsNonRoot
              "js_bigint_lane", bigIntBuiltin [0;1] BuiltinMetadata.ResultIsRoot
              "js_bigint_i64_from_lanes", bigIntBuiltin [0;1;2;3] BuiltinMetadata.ResultIsRoot
              // BigInt64Array / BigUint64Array element writes (Builtins.createJsToBigIntBuiltin).
              "js_to_bigint", bigIntBuiltin [0] BuiltinMetadata.ResultIsRoot
              // A typed array's canonical numeric keys (Builtins.typedArrayKeyState).
              "typed_array_key_state", bigIntBuiltin [0;1] BuiltinMetadata.ResultIsNonRoot
              "js_throw_bigint_to_number", BuiltinMetadata.packBuiltinFactsOf SemanticDomains.JavaScriptSemantics
              "js_throw_bigint_type_error", BuiltinMetadata.packBuiltinFactsOf SemanticDomains.JavaScriptSemantics
              "js_bigint64_array_constructor", bigIntBuiltin [0;1;2] BuiltinMetadata.ResultIsRoot
              "js_biguint64_array_constructor", bigIntBuiltin [0;1;2] BuiltinMetadata.ResultIsRoot
              "js_dataview_get_bigint64", bigIntBuiltin [0;1;2] BuiltinMetadata.ResultIsRoot
              "js_dataview_get_biguint64", bigIntBuiltin [0;1;2] BuiltinMetadata.ResultIsRoot
              "js_dataview_set_bigint64", bigIntBuiltin [0;1;2;3] BuiltinMetadata.ResultIsRoot
              "js_dataview_set_biguint64", bigIntBuiltin [0;1;2;3] BuiltinMetadata.ResultIsRoot
              // The RangeError throwers next to js_throw_range_error (TypedPtr.PrebuiltRangeError).
              "js_throw_dataview_range_error", BuiltinMetadata.packBuiltinFactsOf SemanticDomains.JavaScriptSemantics
              "js_throw_buffer_type_error", BuiltinMetadata.packBuiltinFactsOf SemanticDomains.JavaScriptSemantics
              "js_throw_invalid_string_length", BuiltinMetadata.packBuiltinFactsOf SemanticDomains.JavaScriptSemantics
              "js_throw_out_of_memory", BuiltinMetadata.packBuiltinFactsOf SemanticDomains.JavaScriptSemantics ] }
