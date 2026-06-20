/// Central metadata for runtime/compiler builtin names.
///
/// This module is intentionally independent of HighLang so lower IRs can share
/// the same builtin classification without creating compile-order cycles.
module Js.IR.BuiltinMetadata

open System

type BuiltinSemanticDomain =
    | FSharpBuiltinSemantics
    | JavaScriptBuiltinSemantics
    | SharedAbiBuiltinSemantics
    | RuntimeBuiltinSemantics
    | UnknownBuiltinSemantics

type BuiltinResultRootKind =
    | ResultIsRoot
    | ResultIsNonRoot
    | ResultRootUnknown

let private hasPrefix (prefix: string) (value: string) =
    value.StartsWith(prefix, StringComparison.Ordinal)

let isFSharpPackedAggregateConstructorName (name: string) =
    name = "fsharp_array_new"
    || hasPrefix "fsharp_array_new:" name
    || name = "fsharp_tuple_new"
    || hasPrefix "fsharp_tuple_new:" name
    || name = "fsharp_list_cons"
    || hasPrefix "fsharp_list_cons:" name
    || hasPrefix "fsharp_record_new:" name
    || hasPrefix "fsharp_union_new:" name

let isFSharpByteArrayConstructorName (name: string) =
    name = "fsharp_byte_array_new"

let isFSharpAggregateAllocationConstructorName (name: string) =
    isFSharpPackedAggregateConstructorName name
    || isFSharpByteArrayConstructorName name

let private fsharpStaticStringRgbaMapTryFindPrefix = "fsharp_static_string_rgba_map_tryfind:"
let private fsharpStaticStringPairSetContainsPrefix = "fsharp_static_string_pair_set_contains:"
let private fsharpStaticStringStringMapTryFindPrefix = "fsharp_static_string_string_map_tryfind:"

let isFSharpStaticStringRgbaMapTryFindName (name: string) =
    hasPrefix fsharpStaticStringRgbaMapTryFindPrefix name

let isFSharpStaticStringPairSetContainsName (name: string) =
    hasPrefix fsharpStaticStringPairSetContainsPrefix name

let isFSharpStaticStringStringMapTryFindName (name: string) =
    hasPrefix fsharpStaticStringStringMapTryFindPrefix name

let isFSharpStaticStringLookupName (name: string) =
    isFSharpStaticStringRgbaMapTryFindName name
    || isFSharpStaticStringPairSetContainsName name
    || isFSharpStaticStringStringMapTryFindName name

let isFSharpCharPredicateName (name: string) =
    name = "fsharp_char_is_whitespace_ascii"
    || name = "fsharp_char_is_digit_ascii"
    || name = "fsharp_char_is_hex_digit_ascii"
    || name = "fsharp_char_is_letter_ascii"
    || name = "fsharp_char_is_letter_or_digit_ascii"
    || name = "fsharp_char_is_css_ident_start_ascii"
    || name = "fsharp_char_is_css_ident_char_ascii"
    || name = "fsharp_char_is_html_ident_start_ascii"
    || name = "fsharp_char_is_html_ident_char_ascii"
    || name = "fsharp_char_is_html_attr_name_ascii"

let isLinearCseBuiltinName (name: string) =
    match name with
    | _ when isFSharpStaticStringLookupName name -> true
    | _ when isFSharpCharPredicateName name -> true
    | "fsharp_list_head"
    | "fsharp_list_tail"
    | "fsharp_union_tag"
    | "fsharp_private_union_tag"
    | "fsharp_compact_field_get"
    | "fsharp_compact_field_get_smi"
    | "fsharp_private_field_get_smi_unchecked"
    | "fsharp_private_field_get_smi"
    | "fsharp_private_immutable_field_get"
    | "fsharp_private_immutable_field_get_unchecked"
    | "fsharp_private_immutable_field_get_raw"
    | "fsharp_private_immutable_field_get_smi"
    | "js_string_length_value"
    | "js_string_char_code_at"
    | "fsharp_string_length_value"
    | "fsharp_string_char_code_at"
    | "fsharp_string_length_unchecked_value"
    | "fsharp_string_char_code_at_unchecked"
    | "fsharp_string_index_of_char"
    | "fsharp_string_eq_lower_lit"
    | "fsharp_string_eq_lit"
    | "fsharp_string_eq_lit_value"
    | "fsharp_string_starts_with"
    | "fsharp_string_starts_with_lit"
    | "fsharp_string_starts_with_lower_lit"
    | "fsharp_string_ends_with"
    | "fsharp_string_ends_with_lit"
    | "fsharp_string_ends_with_lower_lit" -> true
    | _ -> false

let isLowIrCseBuiltinName (name: string) =
    if isLinearCseBuiltinName name then
        true
    else
        match name with
        | "arr_get_index"
        | "fsharp_array_get_index"
        | "fsharp_array_get_index_raw"
        | "fsharp_array_get_index_raw_known_length"
        | "fsharp_array_get_index_raw_unchecked"
        | "fsharp_byte_array_get_u8_raw"
        | "fsharp_byte_array_get_u8_known_length"
        | "fsharp_byte_array_get_u8_unchecked"
        | "fsharp_byte_array_get_u16_be_unchecked"
        | "fsharp_byte_array_get_u32_be_unchecked"
        | "arr_len_smi"
        | "fsharp_array_len_smi"
        | "fsharp_byte_array_len_smi"
        | "str_eq" -> true
        | _ -> false

let hasOnlyDummyResult (name: string) =
    match name with
    | "fsharp_compact_field_set_smi"
    | "fsharp_private_field_set_smi_unchecked"
    | "fsharp_private_field_set_smi"
    | "fsharp_private_field_set_unchecked"
    | "fsharp_array_set"
    | "fsharp_byte_array_set_u8"
    | "arr_set"
    | "hidden_slot_set"
    | "method_arr_push" -> true
    | _ -> false

let builtinRootArgMask (name: string) (argCount: int) =
    let only indexes =
        let indexSet = Set.ofList indexes
        Array.init argCount (fun i -> Set.contains i indexSet)
    let all () = Array.create argCount true
    let none () = Array.create argCount false

    match name with
    | "heap_abs_from_ref" ->
        only [0]
    | "str_concat" ->
        all()
    | _ when hasPrefix "method_str_" name ->
        match name with
        | "method_str_substring"
        | "method_str_trim"
        | "method_str_trimStart"
        | "method_str_trimEnd"
        | "method_str_toLower"
        | "method_str_toLowerInvariant" ->
            only [0]
        | "method_str_split"
        | "method_str_startsWith"
        | "method_str_endsWith"
        | "method_str_includes"
        | "method_str_replace" ->
            all()
        | _ ->
            only [0]
    | _ when hasPrefix "fsharp_string_" name ->
        if name.Contains("_lit", StringComparison.Ordinal) then
            only [0]
        else
            match name with
            | "fsharp_string_length_value"
            | "fsharp_string_char_code_at"
            | "fsharp_string_length_unchecked_value"
            | "fsharp_string_char_code_at_unchecked"
            | "fsharp_string_index_of_char" ->
                only [0]
            | "fsharp_string_starts_with"
            | "fsharp_string_ends_with" ->
                all()
            | _ ->
                only [0]
    | _ when hasPrefix "js_string_" name ->
        only [0]
    | "arr_len"
    | "arr_len_smi"
    | "fsharp_array_len_smi"
    | "fsharp_byte_array_len_smi"
    | "arr_shape"
    | "arr_has_index"
    | "arr_get_index"
    | "fsharp_array_get_index"
    | "fsharp_array_get_index_raw"
    | "fsharp_array_get_index_raw_known_length"
    | "fsharp_array_get_index_raw_unchecked"
    | "fsharp_byte_array_get_u8_raw"
    | "fsharp_byte_array_get_u8_known_length"
    | "fsharp_byte_array_get_u8_unchecked"
    | "fsharp_byte_array_get_u16_be_unchecked"
    | "fsharp_byte_array_get_u32_be_unchecked"
    | "debug_arr_raw_len"
    | "fsharp_list_head"
    | "fsharp_list_tail"
    | "fsharp_union_tag"
    | "fsharp_private_union_tag"
    | "fsharp_compact_field_get"
    | "fsharp_compact_field_get_smi"
    | "fsharp_private_field_get_smi_unchecked"
    | "fsharp_private_field_get_smi"
    | "fsharp_private_immutable_field_get"
    | "fsharp_private_immutable_field_get_unchecked"
    | "fsharp_private_immutable_field_get_raw"
    | "fsharp_private_immutable_field_get_smi"
    | "fsharp_private_field_set_smi_unchecked"
    | "fsharp_private_field_set_smi"
    | "fsharp_compact_field_set_smi"
    | "fsharp_private_field_add_smi_unchecked" ->
        only [0]
    | "method_arr_push" ->
        only [0; 1]
    | "arr_set"
    | "fsharp_array_set"
    | "fsharp_byte_array_set_u8"
    | "fsharp_private_field_set_unchecked" ->
        only [0; 2]
    | _ ->
        none()

let resultRootKind (name: string) =
    match name with
    | "heap_ref_from_abs_ptr" -> ResultIsRoot
    | "dom_weak_get" -> ResultIsRoot

    // Builtins in this group return raw integers, Smis, tags, lengths,
    // predicate bits, or dummy write results. Treating them as roots can poison
    // precise GC root frames because raw scalar values may look like compressed
    // heap references.
    | "AllocPtr"
    | "HeapBase"
    | "CtxPtr"
    | "MemCopy"
    | "heap_abs_from_ref" -> ResultIsNonRoot
    | _ when hasPrefix "dom_" name -> ResultIsNonRoot
    | _ when isFSharpStaticStringRgbaMapTryFindName name -> ResultIsNonRoot
    | _ when isFSharpStaticStringPairSetContainsName name -> ResultIsNonRoot
    | _ when isFSharpCharPredicateName name -> ResultIsNonRoot
    | "js_value_kind"
    | "js_string_length_value"
    | "js_string_char_code_at"
    | "fsharp_string_length_value"
    | "fsharp_string_char_code_at"
    | "fsharp_string_length_unchecked_value"
    | "fsharp_string_char_code_at_unchecked"
    | "fsharp_string_index_of_char"
    | "fsharp_string_eq_lower_lit"
    | "fsharp_string_eq_lit"
    | "fsharp_string_eq_lit_value"
    | "fsharp_string_starts_with"
    | "fsharp_string_starts_with_lit"
    | "fsharp_string_starts_with_lower_lit"
    | "fsharp_string_ends_with"
    | "fsharp_string_ends_with_lit"
    | "fsharp_string_ends_with_lower_lit"
    | "arr_shape"
    | "arr_len"
    | "arr_len_smi"
    | "fsharp_array_len_smi"
    | "fsharp_array_get_index_raw"
    | "fsharp_array_get_index_raw_known_length"
    | "fsharp_array_get_index_raw_unchecked"
    | "fsharp_byte_array_len_smi"
    | "fsharp_byte_array_get_u8_raw"
    | "fsharp_byte_array_get_u8_known_length"
    | "fsharp_byte_array_get_u8_unchecked"
    | "fsharp_byte_array_get_u16_be_unchecked"
    | "fsharp_byte_array_get_u32_be_unchecked"
    | "arr_has_index"
    | "method_arr_push"
    | "debug_arr_raw_len"
    | "number_to_int_raw"
    | "fsharp_float_compare_raw"
    | "js_array_length_value"
    | "fsharp_union_tag"
    | "fsharp_private_union_tag"
    | "fsharp_private_field_get_smi_unchecked"
    | "fsharp_private_field_get_smi"
    | "fsharp_compact_field_get_smi"
    | "fsharp_private_immutable_field_get_smi"
    | "fsharp_private_field_set_smi_unchecked"
    | "fsharp_private_field_set_smi"
    | "fsharp_compact_field_set_smi"
    | "fsharp_private_field_set_unchecked"
    | "fsharp_private_field_add_smi_unchecked"
    | "fsharp_array_set"
    | "fsharp_byte_array_set_u8" -> ResultIsNonRoot

    | _ -> ResultRootUnknown

let semanticDomain (name: string) =
    match name with
    | _ when hasPrefix "fsharp_" name -> FSharpBuiltinSemantics
    | _ when hasPrefix "fcs_ucd_" name -> FSharpBuiltinSemantics
    | _ when isFSharpPackedAggregateConstructorName name -> FSharpBuiltinSemantics
    | "NewArray"
    | "ArrayGet"
    | "ArraySet"
    | "NewRecord"
    | "FieldGet"
    | "FieldSet" -> FSharpBuiltinSemantics

    | _ when hasPrefix "hidden_slot_" name -> SharedAbiBuiltinSemantics
    | _ when hasPrefix "dom_ring_" name -> SharedAbiBuiltinSemantics
    | _ when hasPrefix "dom_thin_" name -> SharedAbiBuiltinSemantics
    | _ when hasPrefix "browser_dom_" name -> SharedAbiBuiltinSemantics
    | _ when hasPrefix "browser_canvas_" name -> SharedAbiBuiltinSemantics
    | _ when hasPrefix "browser_media_" name -> SharedAbiBuiltinSemantics
    | _ when hasPrefix "browser_host_" name -> SharedAbiBuiltinSemantics
    | _ when hasPrefix "browser_test_" name -> SharedAbiBuiltinSemantics
    | _ when hasPrefix "program_result_" name -> SharedAbiBuiltinSemantics
    | _ when hasPrefix "runtime_host_" name -> SharedAbiBuiltinSemantics
    | "str_eq"
    | "str_concat"
    | "str_fromCharCode" -> SharedAbiBuiltinSemantics

    | "AllocPtr"
    | "AllocPtrSet"
    | "HeapBase"
    | "CtxPtr"
    | "MemCopy"
    | "heap_ref_from_abs_ptr"
    | "heap_abs_from_ref"
    | "AllocEhFrame"
    | "FreeEhFrame"
    | "GetFramePtr"
    | "AbortUncaughtException"
    | "StoreExnPayload"
    | "UnwindAndJump"
    | "get_exn_tag"
    | "get_exn_payload"
    | "store_exn_value"
    | "load_exn_value"
    | "await"
    | "gen_check_throw"
    | "gen_save_cont"
    | "microtask_checkpoint"
    | "microtask_enqueue" -> RuntimeBuiltinSemantics

    | _ when hasPrefix "arr_" name -> JavaScriptBuiltinSemantics
    | _ when hasPrefix "method_arr_" name -> JavaScriptBuiltinSemantics
    | _ when hasPrefix "method_str_" name -> JavaScriptBuiltinSemantics
    | _ when hasPrefix "obj_" name -> JavaScriptBuiltinSemantics
    | _ when hasPrefix "js_" name -> JavaScriptBuiltinSemantics
    | _ when hasPrefix "fn_" name -> JavaScriptBuiltinSemantics
    | _ when hasPrefix "promise_" name -> JavaScriptBuiltinSemantics
    | _ when hasPrefix "number_" name -> JavaScriptBuiltinSemantics
    | "load_global_this"
    | "load_array_prototype"
    | "load_string_prototype"
    | "parseInt"
    | "parseInt_radix"
    | "parseFloat"
    | "to_number"
    | "to_string"
    | "runtime_length"
    | "num_from_f64_bits" -> JavaScriptBuiltinSemantics

    | _ -> UnknownBuiltinSemantics
