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

let isFSharpStaticStringLookupName (name: string) =
    hasPrefix fsharpStaticStringRgbaMapTryFindPrefix name
    || hasPrefix fsharpStaticStringPairSetContainsPrefix name
    || hasPrefix fsharpStaticStringStringMapTryFindPrefix name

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
