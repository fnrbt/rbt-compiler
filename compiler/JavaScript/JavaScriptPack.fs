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

/// The JS runtime's builtins that only the JS engine calls (they were
/// BuiltinMetadata's knownJavaScriptBuiltinNames). Their facts are what the shared
/// queries answer for them, read before this pack is installed, with the
/// JavaScript domain where no shared rule classifies them.
let private javaScriptRuntimeBuiltinNames = [
      "js_arg_count"
      "js_args_base"
      "abstractEqual"
      "allocNumber"
      "allocString"
      "internal_prop_get"
      "internal_prop_set"
      "js_array_buffer_constructor"
      "js_array_buffer_is_view"
      "js_array_buffer_materialize_host_data"
      "js_array_buffer_slice"
      "js_array_constructor_bootstrap"
      "js_array_from"
      "js_array_from_static"
      "js_array_get_index"
      "js_array_index_of"
      "js_array_is_array"
      "js_array_is_array_static"
      "js_array_length_value"
      "js_base64_decode_latin1"
      "js_base64_encode_latin1"
      "js_bigint_from_string"
      "js_bitand"
      "js_bitnot"
      "js_bitor"
      "js_bitxor"
      "js_boolean_constructor"
      "js_dataview_constructor"
      "js_dataview_get_float32"
      "js_dataview_get_float64"
      "js_dataview_get_int16"
      "js_dataview_get_int32"
      "js_dataview_get_int8"
      "js_dataview_get_uint16"
      "js_dataview_get_uint32"
      "js_dataview_get_uint8"
      "js_dataview_set_float32"
      "js_dataview_set_float64"
      "js_dataview_set_int16"
      "js_dataview_set_int32"
      "js_dataview_set_int8"
      "js_dataview_set_uint16"
      "js_dataview_set_uint32"
      "js_dataview_set_uint8"
      "js_div_slow"
      "js_div_slow_runtime"
      "js_float32_array_constructor"
      "js_float64_array_constructor"
      "js_function_constructor_bootstrap"
      "js_has_exception"
      "js_in"
      "js_instanceof"
      "jsAdd"
      "js_int16_array_constructor"
      "js_int32_array_constructor"
      "js_int8_array_constructor"
      "jsLessOrEqual"
      "jsLessThan"
      "js_mod_slow"
      "js_mod_slow_runtime"
      "js_mul_slow"
      "js_mul_slow_runtime"
      "js_not"
      "jsSub"
      "js_number_constructor_bootstrap"
      "js_object_assign"
      "js_private_get"
      "js_private_set"
      "js_object_constructor"
      "js_object_create_static_native"
      "js_object_define_properties_static"
      "js_object_define_property"
      "js_object_freeze"
      "js_object_from_entries"
      "js_object_get_own_property_descriptor"
      "js_object_get_own_property_symbols"
      "js_object_get_prototype"
      "js_object_get_prototype_static"
      "js_object_is_extensible"
      "js_object_is_frozen"
      "js_object_is_sealed"
      "js_object_own_value_by_key"
      "js_object_prevent_extensions"
      "js_object_seal"
      "js_object_set_prototype"
      "js_object_set_prototype_static"
      "js_proxy_constructor_placeholder"
      "js_relcmp"
      "js_same_value"
      "js_shl"
      "js_shr"
      "js_string_char_code_at"
      "js_string_constructor"
      "js_string_length_value"
      "js_sub_slow"
      "js_sub_slow_runtime"
      "js_take_exception"
      "js_throw_range_error"
      "js_typed_array_set"
      "js_typed_array_slice"
      "js_typed_array_subarray"
      "js_typeof"
      "js_uint16_array_constructor"
      "js_uint32_array_constructor"
      "js_uint8_array_constructor"
      "js_uint8_clamped_array_constructor"
      "js_ushr"
      "js_value_kind"
      "name_symbol_try_find_by_string"
      "objDictInsert"
      "objDynMapEntryAt"
      "objDynMapGet"
      "objDynMapGetFlags"
      "objDynMapLiveCount"
      "objDynMapSet"
      "objDynMapSetFlags"
      "objGetArrayByName"
      "objGetFunctionByName"
      "objGetFunctionCompanionByHash"
      "objGetFunctionFallbackByHash"
      "objGetFunctionPrototype"
      "objGetProtoByName"
      "objGetShapeChain"
      "objGetShapeOwn"
      "objSetComputedKey"
      "objSetNamedObjectProp"
      "objSetNamedObjectPropAfterOwnMiss"
      "objSetNamedObjectPropCachedChild"
      "objSetNamedObjectPropCommit"
      "objSetNamedObjectPropEnsureCapacity"
      "objSetNamedObjectPropExisting"
      "objSetNamedObjectPropFillNewShape"
      "objSetNamedObjectPropFront"
      "objSetNamedObjectPropInitFlags"
      "objSetNamedObjectPropInitNewShape"
      "objSetNamedObjectPropInitNewShapeHeader"
      "objSetNamedObjectPropInitObjectSize"
      "objSetNamedObjectPropInitPropCount"
      "objSetNamedObjectPropInvalidateShapeCell"
      "objSetNamedObjectPropNewShape"
      "objSetNamedObjectPropProtoSetter"
      "objSetNamedObjectPropProtoWrite"
      "objSetNamedObjectPropRecordTransition"
      "objSetNamedObjectPropStruct"
      "objSetNamedObjectPropStructNewShape"
      "proxy_get_target"
      "shape_transition_lookup"
      "shape_transition_record"
      "strictEqual"
      "stringEqual"
      "toBoolean"
      "toNumber"
      "typeofOp" ]

let private sharedFactsAsJavaScript (name: string) =
    let width = 8
    let mask = BuiltinMetadata.builtinRootArgMask name width
    let rootArgs =
        if Array.forall id mask then BuiltinMetadata.AllRootArgs
        else BuiltinMetadata.RootArgsAt [ for i in 0 .. width - 1 do if mask.[i] then yield i ]
    let domain =
        match BuiltinMetadata.semanticDomain name with
        | SemanticDomains.UnknownSemantics -> SemanticDomains.JavaScriptSemantics
        | classified -> classified
    name,
    { BuiltinMetadata.packBuiltinFactsOf domain with
        RootArgs = rootArgs
        Result = BuiltinMetadata.resultRootKind name
        LinearCse = BuiltinMetadata.isLinearCseBuiltinName name
        LowIrCse = BuiltinMetadata.isLowIrCseBuiltinName name
        DummyResult = BuiltinMetadata.hasOnlyDummyResult name }

module private Guard =
    open Js.Asm
    open Js.Asm.StructuredAsm
    open Js.Asm.BackendInterface
    open Js.Asm.Machine
    open Js.IR.JitConvention
    open Js.IR.LowCodeGen
    module H = Js.IR.HeapCodegen

    let emit next (a:InlineEmitArgs) =
        let res,f,r = inlineResult,inlineScratch1,inlineScratch2
        let probe input receiver (target: int64 option) field =
            let bytes = H.asmBytes (fun code ->
                let miss = code.NewLabel()
                let finish = code.NewLabel()
                match target with
                | Some bits ->
                    H.Value.branchUnlessHeapRefShort code f miss
                    code.Emit(H.Obj.absFromRef f f)
                    code.Branch(CMemEq(false,W8,Mem.at f 0,3),miss,false)
                    code.Branch(CMemEq(false,W32,Mem.at f 4,int bits),miss,false)
                    H.Value.branchUnlessHeapRefShort code r miss
                    code.Emit(H.Obj.absFromRef r r)
                    code.Branch(CMemEq(false,W8,Mem.at r 0,2),miss,false)
                | None ->
                    // Only a non-hole predecessor proves the receiver was
                    // an ordinary object. On miss it may even be a primitive.
                    code.Branch(CCmp(Eq,W32,f,Imm 7L),miss,false)
                    code.Emit(H.Obj.absFromRef r r)
                match field with
                | Some slot ->
                    // Reuse the live IC, never freeze its contents. Only
                    // first-entry own data can hit. Holes also return 7.
                    code.Emit(H.Mc.movImm f slot)
                    code.Emit(H.Mc.ld32 res r 4)
                    code.Branch(CCmpMem(Ne,W32,res,Mem.at f 8),miss,false)
                    code.Branch(CMemEq(true,W32,Mem.at f 0,0),miss,false)
                    code.Branch(CMemEq(false,W32,Mem.at f 20,0),miss,false)
                    code.Emit(H.Mc.ld32 r r 8)
                    code.Emit(H.Obj.absFromRef r r)
                    code.Emit(H.Mc.ld32 f f 16)
                    code.Emit(H.Mc.ld32x res r f 1 -4)
                    code.Jump(finish,false)
                    code.Bind miss
                    code.Emit(H.Mc.movImm res 7L)
                | _ ->
                    code.Emit(H.Mc.movImm res 1L)
                    code.Jump(finish,false)
                    code.Bind miss
                    code.Emit(H.Mc.zero res)
                code.Bind finish)
            Some(seqList [loadAtomTo a.Ctx input f; loadAtomTo a.Ctx receiver r; Instr bytes])
        match a.Args with
        | [previous;receiver;LowIR.Lit slot] when next -> probe previous receiver None (Some slot)
        | [callee;receiver;LowIR.Lit bits] -> probe callee receiver (Some bits) None
        | [callee;receiver;LowIR.Lit bits;LowIR.Lit slot] -> probe callee receiver (Some bits) (Some slot)
        | _ -> None

    let guard : InlineBuiltin =
        { Name = "tier_guard_call"; IsPrefix = false; Emit = emit false
          EmitEffectOnly = fun _ -> Some Nil
          EmitBranch = fun _ _ -> None
          IsInlineOnly = function [_;_;LowIR.Lit _] -> true | _ -> false
          ReturnsScalarBool = true; NeverSafepoints = true; Allocates = false
          AsciiPredicate = None; StringLitPredicate = None
          CallSafepoint = fun _ _ -> Some false }

    let field =
        { guard with Name = "tier_guard_field"
                     ReturnsScalarBool = false
                     IsInlineOnly = function [_;_;LowIR.Lit _;LowIR.Lit _] -> true | _ -> false }

    let nextField =
        { field with Name = "tier_next_field"
                     Emit = emit true
                     IsInlineOnly = guard.IsInlineOnly }

let pack : Backend.LanguagePack =
    { Backend.generic with
        Name = "javascript"
        InlineBuiltins = [Guard.guard; Guard.field; Guard.nextField]
        SourceInputs = [ "compiler/JavaScript" ]
        LowIrPassesBeforeCse = LowIRPasses.beforeCse
        LowIrPassesAfterCse = LowIRPasses.afterCse
        BuiltinFacts =
            // Shared-derived facts first: an explicit fact below replaces one.
            (javaScriptRuntimeBuiltinNames |> List.map sharedFactsAsJavaScript) @
            [ "tier_guard_call", bigIntBuiltin [0;1] BuiltinMetadata.ResultIsNonRoot
              "tier_guard_field", bigIntBuiltin [0;1] BuiltinMetadata.ResultIsRoot
              "tier_next_field", bigIntBuiltin [0;1] BuiltinMetadata.ResultIsRoot
              "baseline_indexed_get",
              { BuiltinMetadata.packBuiltinFactsOf SemanticDomains.JavaScriptSemantics with
                  RootArgs = BuiltinMetadata.RootArgsAt [ 0; 1 ]
                  Result = BuiltinMetadata.ResultIsRoot }
              "js_add_slow", bigIntBuiltin [0;1] BuiltinMetadata.ResultIsRoot
              "js_add_slow_runtime", bigIntBuiltin [0;1] BuiltinMetadata.ResultIsRoot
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
              "browser_execute_dynamic_module_script",
              { BuiltinMetadata.packBuiltinFactsOf SemanticDomains.JavaScriptSemantics with
                  RootArgs = BuiltinMetadata.RootArgsAt [ 1 ]
                  Result = BuiltinMetadata.ResultIsRoot }
              "browser_execute_classic_script",
              { BuiltinMetadata.packBuiltinFactsOf SemanticDomains.JavaScriptSemantics with
                  RootArgs = BuiltinMetadata.RootArgsAt [ 1 ]
                  Result = BuiltinMetadata.ResultIsRoot }
              "browser_lazy_install_feature",
              { BuiltinMetadata.packBuiltinFactsOf SemanticDomains.JavaScriptSemantics with
                  RootArgs = BuiltinMetadata.RootArgsAt [ 1 ]
                  Result = BuiltinMetadata.ResultIsRoot }
              "regex_exec_index",
              { BuiltinMetadata.packBuiltinFactsOf SemanticDomains.JavaScriptSemantics with
                  RootArgs = BuiltinMetadata.RootArgsAt []
                  Result = BuiltinMetadata.ResultIsNonRoot }
              "for_in_present", bigIntBuiltin [0;1] BuiltinMetadata.ResultIsRoot
              "coerce_toPrimitive", bigIntBuiltin [0] BuiltinMetadata.ResultIsRoot
              // The value operations of `++` / `--` (Builtins createCoercionBuiltins).
              "to_numeric", bigIntBuiltin [0] BuiltinMetadata.ResultIsRoot
              // Unary `+` (the baseline word's slow path; the HL tier calls it for every `+x`).
              "to_number_runtime", bigIntBuiltin [0] BuiltinMetadata.ResultIsRoot
              "js_increment", bigIntBuiltin [0] BuiltinMetadata.ResultIsRoot
              "js_decrement", bigIntBuiltin [0] BuiltinMetadata.ResultIsRoot
              "js_sloppy_this", bigIntBuiltin [0] BuiltinMetadata.ResultIsRoot
              "load_global_this", bigIntBuiltin [] BuiltinMetadata.ResultIsRoot
              "js_throw_missing_global", bigIntBuiltin [0] BuiltinMetadata.ResultIsRoot
              // A script's `var` / function name on the global object, non-configurable
              // (Builtins, the global-declaration group); the HL tier calls it too.
              "baseline_global_var_create", bigIntBuiltin [0] BuiltinMetadata.ResultIsNonRoot
              "js_bigint_from_string", bigIntBuiltin [0] BuiltinMetadata.ResultIsRoot
              "js_bytes_block_length", bigIntBuiltin [0] BuiltinMetadata.ResultIsNonRoot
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
              "js_throw_integrity_error", BuiltinMetadata.packBuiltinFactsOf SemanticDomains.JavaScriptSemantics
              "obj_integrity_level", bigIntBuiltin [0] BuiltinMetadata.ResultIsNonRoot
              "js_typed_array_length", bigIntBuiltin [0] BuiltinMetadata.ResultIsRoot
              "js_typed_array_byte_length", bigIntBuiltin [0] BuiltinMetadata.ResultIsRoot
              "js_dataview_byte_length", bigIntBuiltin [0] BuiltinMetadata.ResultIsRoot
              "js_view_length_mode", bigIntBuiltin [0] BuiltinMetadata.ResultIsRoot
              "js_array_buffer_byte_length", bigIntBuiltin [0] BuiltinMetadata.ResultIsRoot
              "js_array_buffer_change", bigIntBuiltin [0;1;2;3] BuiltinMetadata.ResultIsRoot
              // Strict-mode assignment (Builtins obj_set_strict_reason and the strict write paths).
              "obj_set_strict_reason", bigIntBuiltin [0;1] BuiltinMetadata.ResultIsNonRoot
              "js_strict_set_check", bigIntBuiltin [0;1] BuiltinMetadata.ResultIsRoot
              "baseline_named_set_strict", bigIntBuiltin [0;1;2] BuiltinMetadata.ResultIsRoot
              "reflect_get", bigIntBuiltin [0;1;2] BuiltinMetadata.ResultIsRoot
              "reflect_set_result", bigIntBuiltin [0;1;2] BuiltinMetadata.ResultIsRoot
              "obj_set_by_val_strict", bigIntBuiltin [0;1;2] BuiltinMetadata.ResultIsRoot
              "obj_set_inherited", bigIntBuiltin [0;1;2] BuiltinMetadata.ResultIsNonRoot
              "fn_meta_live", bigIntBuiltin [0;2] BuiltinMetadata.ResultIsRoot
              "fn_set_constructor", bigIntBuiltin [0] BuiltinMetadata.ResultIsRoot
              "fn_is_constructor", bigIntBuiltin [0] BuiltinMetadata.ResultIsNonRoot
              "js_construct_apply", bigIntBuiltin [0;1;2] BuiltinMetadata.ResultIsRoot
              "js_throw_invalid_string_length", BuiltinMetadata.packBuiltinFactsOf SemanticDomains.JavaScriptSemantics
              "js_throw_out_of_memory", BuiltinMetadata.packBuiltinFactsOf SemanticDomains.JavaScriptSemantics
              "js_throw_stack_overflow", BuiltinMetadata.packBuiltinFactsOf SemanticDomains.JavaScriptSemantics
              "tier_miss0", bigIntBuiltin [0;1] BuiltinMetadata.ResultIsRoot
              "tier_miss1", bigIntBuiltin [0;1;2] BuiltinMetadata.ResultIsRoot
              "fn_call0", bigIntBuiltin [0;1] BuiltinMetadata.ResultIsRoot
              "fn_call1", bigIntBuiltin [0;1;2] BuiltinMetadata.ResultIsRoot
              "fn_call2", bigIntBuiltin [0;1;2;3] BuiltinMetadata.ResultIsRoot
              "fn_call3", bigIntBuiltin [0;1;2;3;4] BuiltinMetadata.ResultIsRoot
              "fn_call4", bigIntBuiltin [0;1;2;3;4;5] BuiltinMetadata.ResultIsRoot
              "json_stringify_fast", bigIntBuiltin [0] BuiltinMetadata.ResultIsRoot
              "arr_copy_dense_range", bigIntBuiltin [0;2] BuiltinMetadata.ResultIsNonRoot ] }
