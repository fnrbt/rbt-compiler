/// Central metadata for runtime/compiler builtin names.
///
/// This module is intentionally independent of HighLang so lower IRs can share
/// the same builtin classification without creating compile-order cycles.
module Js.IR.BuiltinMetadata

open System
open Js.IR.SemanticDomains
open Js.IR.Types

type BuiltinResultRootKind =
    | ResultIsRoot
    | ResultIsNonRoot
    | ResultRootUnknown
    | ResultIsRawAddress

type BuiltinIntegerResultRange =
    | UnsignedIntegerResult of bitWidth: int

type FSharpArrayReadValueMode =
    | ArrayReadValue
    | ArrayReadRawValue

type FSharpArrayBoundsMode =
    | ArrayCheckedBounds
    | ArrayRawBounds
    | ArrayKnownLengthBounds
    | ArrayUncheckedBounds

type FSharpArrayReadSemantics = {
    ValueMode: FSharpArrayReadValueMode
    Bounds: FSharpArrayBoundsMode
}

type FSharpByteArrayReadWidth =
    | ByteArrayReadU8
    | ByteArrayReadU16BE
    | ByteArrayReadU32BE

type FSharpByteArrayBoundsMode =
    | ByteArrayRawBounds
    | ByteArrayKnownLengthBounds
    | ByteArrayUncheckedBounds

type FSharpByteArrayReadSemantics = {
    Width: FSharpByteArrayReadWidth
    Bounds: FSharpByteArrayBoundsMode
}

/// The heap-reference arguments of a builtin: the ones at these indexes, or all.
type BuiltinRootArgs =
    | RootArgsAt of int list
    | AllRootArgs

/// An effectful, non-safepointing native memory operation. Raw writes have
/// no managed write barrier and return zero. Reads are unsigned, even for MMIO.
type RawMemoryAccess =
    | RawRead of Width
    | RawWrite of Width

/// Facts about a builtin supplied by a language pack (Js.IR.Backend.install).
/// The tables in this file name the generic runtime's builtins; a pack describes
/// its own here instead of adding names to them. Empty unless a pack is installed.
type PackBuiltinFacts = {
    Domain: SemanticDomain
    /// The arguments that are heap references (roots at the call): builtinRootArgMask.
    RootArgs: BuiltinRootArgs
    /// resultRootKind.
    Result: BuiltinResultRootKind
    /// A pure read the linear-IR CSE may merge (and so the LowIR CSE): isLinearCseBuiltinName.
    LinearCse: bool
    /// A read only the LowIR CSE merges: isLowIrCseBuiltinName (true also when LinearCse is).
    LowIrCse: bool
    /// The result is a dummy (a write): hasOnlyDummyResult.
    DummyResult: bool
    RawMemory: RawMemoryAccess option
    /// A store simple enough for the LowIR direct-call inliner: isSimpleDirectInlineEffectBuiltinName.
    DirectInlineEffect: bool
    /// tryIntegerResultRange.
    IntegerRange: BuiltinIntegerResultRange option
}

/// A builtin of this domain with no root argument and nothing else known.
let packBuiltinFactsOf (domain: SemanticDomain) : PackBuiltinFacts =
    { Domain = domain
      RootArgs = RootArgsAt []
      Result = ResultRootUnknown
      LinearCse = false
      LowIrCse = false
      DummyResult = false
      RawMemory = None
      DirectInlineEffect = false
      IntegerRange = None }

let mutable private packBuiltinFacts =
    Collections.Generic.Dictionary<string, PackBuiltinFacts>(StringComparer.Ordinal)

/// Replace the installed pack builtin facts. Called by Js.IR.Backend.install.
let setPackBuiltinFacts (facts: (string * PackBuiltinFacts) list) =
    // Existing compilations may still read the prior pack's facts. Publish
    // a complete additive table instead of clearing one visible to readers.
    let next = Collections.Generic.Dictionary<string, PackBuiltinFacts>(facts.Length, StringComparer.Ordinal)
    for (name, fact) in facts do next.[name] <- fact
    packBuiltinFacts <- next

let tryPackBuiltinFacts (name: string) =
    match packBuiltinFacts.TryGetValue name with
    | true, fact -> Some fact
    | false, _ -> None

let tryRawMemoryAccess name =
    match packBuiltinFacts.TryGetValue name with
    | true, facts -> facts.RawMemory
    | _ -> None

/// How a heap constructor holds its operands. Each form describes a layout the collector knows.
type HeapRecordKind =
    /// A record: 32-bit fields, traced or raw as the root mask says (at most 65,533 fields).
    | RecordSlots
    /// A slots block: one 32-bit slot per operand, every slot traced; 32-bit length.
    | SlotsBlock
    /// A bytes block: one element of this many bytes per operand, never traced; 32-bit length.
    | BytesBlock of elementWidth: int
    /// A weak-key record: a record (root mask as above) whose FIRST field is a weak reference and
    /// whose LAST field is the collector's (raw). The referent of the first field is not kept alive by
    /// it; after a collection in which the referent died the field holds 0. The first operand is still
    /// a reference while the record is being built. (An identity table drops its dead keys with it.)
    | WeakKeyRecord
    /// Closure: a literal function-table Smi at +4, then companion, name, call metadata and captures.
    | ClosureSlots of smiFunctionIndex: int64

/// What a pack says about a constructor that allocates a heap record.
type PackHeapRecord = {
    Domain: SemanticDomain
    Kind: HeapRecordKind
}

let mutable private packHeapRecords : string -> PackHeapRecord option = fun _ -> None

let mutable private ensureInstalledHook : unit -> unit = ignore

/// Register a callback invoked when a builtin lookup misses because a language pack is still lazy.
let setEnsureInstalledHook (hook: unit -> unit) =
    ensureInstalledHook <- hook

/// Materialize any lazily registered language packs.
let ensurePackInstalled () =
    ensureInstalledHook ()

/// Replace the installed recognizer of heap-record constructors. Called by Js.IR.Backend.install.
let setPackHeapRecords (recognize: string -> PackHeapRecord option) =
    packHeapRecords <- recognize

/// The heap record this constructor name allocates, if it is one.
let tryHeapRecordConstructor (name: string) = packHeapRecords name

let private hasPrefix (prefix: string) (value: string) =
    value.StartsWith(prefix, StringComparison.Ordinal)

let private knownSharedAbiBuiltinNames =
    Set.ofList [
        "browser_buffer_append"
        "browser_buffer_builder_abort"
        "browser_buffer_builder_begin"
        "browser_buffer_builder_byte"
        "browser_buffer_builder_bytes"
        "browser_buffer_builder_code_unit"
        "browser_buffer_copy_bytes"
        "browser_buffer_copy_utf16"
        "browser_buffer_copy_utf8"
        "browser_buffer_utf8_len"
        "browser_view_copy_from_bytes"
        "browser_view_copy_to_bytes"
        "browser_view_stage_canvas_shm"
        "browser_buffer_builder_commit"
        "browser_buffer_from_string"
        "browser_buffer_length"
        "browser_buffer_release"
        "browser_buffer_retain"
        "browser_buffer_slice"
        "browser_buffer_u8"
        "browser_engine_mark"
        "browser_engine_query"
        "browser_font_shm_copy"
        "browser_font_shm_length"
        "dynamic_function_error"
        "dynamic_function_part"
        "error_capture_stack"
        "engine_error_frames"
        "script_source_url"
        "obj_alloc_default"
        "browser_canvas_command"
        "browser_canvas_get_context_2d"
        "browser_canvas_set_arg_f64"
        "browser_canvas_set_style_f64"
        "browser_canvas_set_style_text"
        "browser_dom_add_class"
        "browser_dom_append_child"
        "browser_dom_attach_shadow_root"
        "browser_dom_attribute_count"
        "browser_dom_attribute_name_chain"
        "browser_dom_body_handle"
        "browser_dom_child_nodes_count"
        "browser_dom_child_nodes_nth"
        "browser_dom_children_count"
        "browser_dom_children_nth"
        "browser_dom_clone_node"
        "browser_dom_contains"
        "browser_dom_create_comment"
        "browser_dom_create_document_fragment"
        "browser_dom_create_element"
        "browser_dom_create_shadow_root"
        "browser_dom_create_text_node"
        "browser_dom_current_script_handle"
        "browser_dom_document_element_handle"
        "browser_dom_first_child"
        "browser_dom_get_attribute_chain"
        "browser_dom_get_computed_style_property_chain"
        "browser_dom_get_element_by_id"
        "browser_dom_get_elements_by_class_name_count"
        "browser_dom_get_elements_by_class_name_nth"
        "browser_dom_get_elements_by_tag_name_count"
        "browser_dom_get_elements_by_tag_name_nth"
        "browser_dom_get_style_property_chain"
        "browser_dom_has_attribute"
        "browser_dom_has_class"
        "browser_dom_head_handle"
        "browser_dom_history"
        "browser_dom_host_handle_of_get"
        "browser_dom_host_handle_of_set"
        "browser_dom_inner_html_chain"
        "browser_dom_insert_adjacent_html"
        "browser_dom_insert_before"
        "browser_dom_last_child"
        "browser_dom_location_component_chain"
        "browser_dom_match_media"
        "browser_url_parse"
        "browser_take_resolved_modules"
        "browser_dom_matches"
        "browser_dom_navigate"
        "browser_dom_next_sibling"
        "browser_dom_node_for_handle_get"
        "browser_dom_node_for_handle_set"
        "browser_dom_node_name_chain"
        "browser_dom_node_type"
        "browser_dom_outer_html_chain"
        "browser_dom_parent_node"
        "browser_dom_parse_html"
        "browser_dom_previous_sibling"
        "browser_dom_query_selector"
        "browser_dom_query_selector_all_count"
        "browser_dom_query_selector_all_nth"
        "browser_dom_ready_state"
        "browser_dom_remove_attribute"
        "browser_dom_remove_child"
        "browser_dom_remove_class"
        "browser_dom_replace_child"
        "browser_dom_script_did_load_get"
        "browser_dom_script_did_load_set"
        "browser_dom_scroll_by"
        "browser_dom_scroll_to"
        "browser_dom_set_attribute"
        "browser_dom_set_inner_html"
        "browser_dom_set_style"
        "browser_dom_set_text_content"
        "browser_dom_tag_name_chain"
        "browser_dom_text_content_chain"
        "browser_dom_toggle_class"
        "browser_dom_viewport_height"
        "browser_dom_viewport_width"
        "browser_event_current_type"
        "browser_event_default_prevented"
        "browser_event_f32_i32"
        "browser_event_i32"
        "browser_event_u16"
        "browser_event_u8"
        "browser_fetch_body_release"
        "browser_fetch_body_retain"
        "browser_fetch_complete_get"
        "browser_fetch_complete_set"
        "browser_fetch_message_chain"
        "browser_fetch_response_factory_get"
        "browser_fetch_response_factory_set"
        "browser_host_async_ready"
        "browser_host_event_loop_budget_ms"
        "browser_host_now_ms"
        "browser_host_timer_publish_hints"
        "browser_host_timer_callback_debug_enabled"
        "browser_host_timer_callback_enter"
        "browser_host_timer_callback_leave"
        "browser_host_timer_callback_register_name"
        "browser_host_timer_callback_register_value"
        "browser_host_wait_ms"
        "browser_wasm_command"
        "browser_vm_sweep_async"
        "browser_vm_next_event"
        "browser_vm_finish_event"
        "browser_vm_yield_active"
        "browser_vm_has_navigation"
        "browser_media_load_src"
        "browser_media_mse_append"
        "browser_media_mse_attach"
        "browser_media_mse_create"
        "browser_media_mse_end"
        "browser_media_pause"
        "browser_media_play"
        "browser_rtc_add_ice_candidate"
        "browser_rtc_close"
        "browser_rtc_create_answer"
        "browser_rtc_create_dc"
        "browser_rtc_create_offer"
        "browser_rtc_create_peer_connection"
        "browser_rtc_dc_send"
        "browser_rtc_dispatch_get"
        "browser_rtc_dispatch_set"
        "browser_rtc_enable_media"
        "browser_rtc_rpc"
        "browser_rtc_set_local_desc"
        "browser_rtc_set_remote_desc"
        "browser_rtc_take_event"
        "browser_test_report_begin"
        "browser_test_report_code_unit"
        "browser_test_report_commit"
        "browser_timer_run_for_get"
        "browser_timer_run_for_set"
        "browser_ws_close"
        "browser_ws_connect_chains"
        "browser_ws_dispatch_get"
        "browser_ws_dispatch_set"
        "browser_ws_send_chain"
        "dom_ring_create"
        "dom_ring_push2"
        "dom_ring_push3"
        "dom_ring_push4"
        "dom_ring_read"
        "dom_thin_child_at"
        "dom_thin_child_count"
        "dom_thin_clone_node"
        "dom_thin_contains"
        "dom_thin_get_attribute"
        "dom_thin_get_element_by_id"
        "dom_thin_handle_to_id"
        "dom_thin_has_attribute"
        "dom_thin_has_class"
        "dom_thin_id_to_handle"
        "dom_thin_image_state"
        "dom_thin_inner_html_get"
        "dom_thin_inner_html_set"
        "dom_thin_form_value_get"
        "dom_thin_form_value_set"
        "dom_thin_is_connected"
        "dom_thin_matches"
        "dom_thin_next_sibling"
        "dom_thin_node_kind"
        "dom_thin_parent"
        "dom_thin_prev_sibling"
        "dom_thin_query_all_count"
        "dom_thin_query_all_nth"
        "dom_thin_query_scoped"
        "dom_thin_query_selector"
        "dom_thin_style_get"
        "dom_thin_tag_name"
        "dom_thin_template_content"
        "dom_thin_text_content"
        "dom_thin_toggle_class"
        "dom_weak_get"
        "dom_weak_set"
        "fsharp_dom_append_child"
        "fsharp_dom_class_list_add"
        "fsharp_dom_class_list_contains"
        "fsharp_dom_class_list_get"
        "fsharp_dom_class_list_remove"
        "fsharp_dom_class_list_toggle"
        "fsharp_dom_class_name_get"
        "fsharp_dom_class_name_set"
        "fsharp_dom_first_child_get"
        "fsharp_dom_get_fetch_dispatch_count"
        "fsharp_dom_get_first_child"
        "fsharp_dom_get_input_dispatch_count"
        "fsharp_dom_get_layout_height"
        "fsharp_dom_get_layout_width"
        "fsharp_dom_get_pending_script_source"
        "fsharp_dom_get_text_content"
        "fsharp_dom_last_child_get"
        "fsharp_dom_next_sibling_get"
        "fsharp_dom_parent_node_get"
        "fsharp_dom_remove_child"
        "fsharp_dom_set_pending_script_source"
        "fsharp_dom_style_get"
        "fsharp_dom_text_content_get"
        "fsharp_dom_text_content_set"
        "hidden_slot_get"
        "hidden_slot_get_ic"
        "hidden_slot_set"
        "arr_get_proto"
        "shared_record_alloc"
        "shared_record_layout_remember"
        "json_buffer_byte"
        "json_buffer_retain_slice"
        "program_result_begin"
        "program_result_code_unit"
        "program_result_commit"
        "runtime_host_collate"
        "runtime_host_date_now_ms"
        "runtime_host_locale_tag_valid"
        "runtime_host_locale_upper"
        "runtime_host_locale_lower"
        "runtime_host_now_ms"
    ]

let private knownNonRootDomResultBuiltinNames =
    Set.ofList [
        "dom_ring_create"
        "dom_ring_push2"
        "dom_ring_push3"
        "dom_ring_push4"
        "dom_ring_read"
        "dom_thin_child_at"
        "dom_thin_child_count"
        "dom_thin_clone_node"
        "dom_thin_contains"
        "dom_thin_get_attribute"
        "dom_thin_get_element_by_id"
        "dom_thin_handle_to_id"
        "dom_thin_has_attribute"
        "dom_thin_has_class"
        "dom_thin_id_to_handle"
        "dom_thin_image_state"
        "dom_thin_inner_html_get"
        "dom_thin_inner_html_set"
        "dom_thin_form_value_get"
        "dom_thin_form_value_set"
        "dom_thin_is_connected"
        "dom_thin_matches"
        "dom_thin_next_sibling"
        "dom_thin_node_kind"
        "dom_thin_parent"
        "dom_thin_prev_sibling"
        "dom_thin_query_all_count"
        "dom_thin_query_all_nth"
        "dom_thin_query_scoped"
        "dom_thin_query_selector"
        "dom_thin_style_get"
        "dom_thin_tag_name"
        "dom_thin_template_content"
        "dom_thin_text_content"
        "dom_thin_toggle_class"
        "dom_weak_set"
    ]

/// The JS runtime's builtins of the string-method, function, promise, regex, object, array, math
/// and number families, with their heap-reference arguments (builtinRootArgMask).
let private javaScriptBuiltinRootArgs =
    let at indexes names = names |> List.map (fun name -> name, RootArgsAt indexes)
    let all names = names |> List.map (fun name -> name, AllRootArgs)
    let table = Collections.Generic.Dictionary<string, BuiltinRootArgs>(StringComparer.Ordinal)
    let entries =
        List.concat [
            // The pre-built RangeError throwers (TypedPtr.PrebuiltRangeError: no arguments, no
            // return) QuoteLang's Str.create / Str.sub call on a bad length. The JS pack states their
            // facts; classified here as well for a host without it (a native runtime, where
            // LowCodeGen calls the heap-exhausted handler instead).
            at [] [ "js_throw_range_error"; "js_throw_dataview_range_error"; "js_throw_invalid_string_length"
                    "js_throw_out_of_memory"; "js_throw_stack_overflow" ]
            // String methods
            at [] [ "str_alloc_uninitialized" ]
            at [0] [
                "method_str_at"; "method_str_charAt"; "method_str_charCodeAt"; "method_str_codePointAt"
                "method_str_substring"; "method_str_substr"; "method_str_slice"; "method_str_toString"
                "method_str_toUpperCase"; "method_str_toLowerCase"; "method_str_trim"; "method_str_trimStart"
                "method_str_trimEnd"; "method_str_repeat"; "str_repeat_fill"; "str_well_formed"
              ]
            at [0; 1] [
                "method_str_indexOf"; "method_str_lastIndexOf"; "method_str_includes"; "method_str_split"
                "method_str_split_remove_empty"
              ]
            at [0; 1] [ "method_str_startsWith"; "method_str_endsWith" ]
            at [0; 1; 2] [ "method_str_replace" ]
            at [0; 2] [ "method_str_padStart"; "method_str_padEnd" ]
            // Function
            all [ "fn_apply"; "fn_apply_protected"
                  "fn_call0"; "fn_call1"; "fn_call2"; "fn_call3"; "fn_call4" ]
            all [ "js_private_get"; "js_private_set" ]
            at [0] [ "fn_is_page_function" ]
            // Promise
            at [0] [ "promise_get_state_any"; "promise_get_value_any" ]
            // RegExp
            at [] [ "regexVmRun"; "regex_legacy_capture" ]
            at [0] [ "regex_is_global"; "regex_get_last_index"; "regex_get_source"; "regex_get_flags_bits" ]
            at [0; 1] [
                "regex_set_last_index"; "regex_compile"; "regex_exec_from"; "regex_exec_with_mode"; "regex_linear_exec"; "regex_test"
                "regex_match_all"; "regex_find_all_pos"
              ]
            // Object
            at [] [ "obj_create_default" ]
            at [0] [
                "obj_create"; "obj_tostring_tag"; "obj_get_prototype"; "obj_keys"; "obj_symbol_keys"; "obj_values"
                "obj_entries"; "obj_prevent_extensions"; "obj_is_extensible"; "obj_keys_enum"; "obj_keys_enum_proto"
                "to_number"; "to_string"; "js_not"; "js_value_kind"; "json_stringify_fast"
              ]
            at [0; 1] [
                "obj_set_prototype"; "obj_get_by_name"; "baseline_named_get"; "obj_get_by_val"; "obj_get_accessor_setter"
                "obj_get_prop_flags"; "obj_assign"; "obj_delete_by_name"; "obj_delete_by_key"; "objDeleteOwnByNameFast"
                "js_in"; "js_bitor"; "reflect_delete_property"; "js_object_set_prototype_static"
              ]
            at [0] [ "obj_get_by_hash" ]
            at [0; 1; 2] [ "obj_set_prop"; "obj_set_accessor_setter"; "obj_set_by_val"; "obj_define_own_data_by_name"; "baseline_named_set" ]
            at [0; 1] [ "obj_set_prop_flags" ]
            at [0; 1; 2; 3] [ "objDefineOwnPropertyByNameFlags" ]
            // Array
            at [] [ "arr_alloc"; "arr_alloc_empty_capacity"; "arr_set_ctx"; "method_arr_push_ctx" ]
            at [0] [
                "arr_shape"; "arr_len"; "arr_len_smi"; "arr_get"; "arr_get_index"; "arr_has_index"; "arr_fixup_alloc"
                "arr_pop"; "arr_is_array"; "method_arr_pop"; "method_arr_shift"; "method_arr_reverse"; "method_arr_slice"
                "method_arr_splice"; "method_arr_sort_numeric"; "method_arr_flat"
              ]
            at [0; 1] [
                "arr_push"; "array_spread_append"; "iter_take"; "method_arr_push"; "method_arr_unshift"
                "method_arr_indexOf"; "method_arr_indexOf_from"; "method_arr_includes"; "method_arr_concat"
                "method_arr_fill"; "method_arr_join"
              ]
            at [0; 2] [ "arr_set"; "arr_copy_dense_range" ]
            // Math
            at [0] [
                "math_abs"; "math_floor"; "math_ceil"; "math_round"; "math_sqrt"; "math_sin"; "math_cos"; "math_tan"
                "math_log"; "math_log2"; "math_log10"; "math_exp"; "math_cbrt"; "math_asin"; "math_acos"; "math_atan"
                "math_sinh"; "math_cosh"; "math_tanh"; "math_log1p"; "math_expm1"; "math_asinh"; "math_acosh"; "math_atanh"
                "math_clz32"; "math_random"
              ]
            all [ "math_pow"; "math_atan2"; "math_hypot"; "math_imul" ]
            // Number: no heap-reference argument
            at [] [ "number_isNaN"; "number_isFinite"; "number_isInteger"; "number_isSafeInteger" ]
            at [0] [ "number_to_int_raw" ]
        ]
    for name, rootArgs in entries do
        if not (table.ContainsKey name) then
            table.[name] <- rootArgs
    table

let private isJavaScriptFamilyBuiltinName name =
    javaScriptBuiltinRootArgs.ContainsKey name

let tryFSharpArrayReadBuiltinName =
    function
    | "fsharp_array_get_index" ->
        Some { ValueMode = ArrayReadValue; Bounds = ArrayCheckedBounds }
    | "fsharp_array_get_index_raw" ->
        Some { ValueMode = ArrayReadRawValue; Bounds = ArrayRawBounds }
    | "fsharp_array_get_index_raw_known_length" ->
        Some { ValueMode = ArrayReadRawValue; Bounds = ArrayKnownLengthBounds }
    | "fsharp_array_get_index_raw_unchecked" ->
        Some { ValueMode = ArrayReadRawValue; Bounds = ArrayUncheckedBounds }
    | _ ->
        None

let fSharpArrayReadBuiltinName semantics =
    match semantics.ValueMode, semantics.Bounds with
    | ArrayReadValue, ArrayCheckedBounds -> Some "fsharp_array_get_index"
    | ArrayReadRawValue, ArrayRawBounds -> Some "fsharp_array_get_index_raw"
    | ArrayReadRawValue, ArrayKnownLengthBounds -> Some "fsharp_array_get_index_raw_known_length"
    | ArrayReadRawValue, ArrayUncheckedBounds -> Some "fsharp_array_get_index_raw_unchecked"
    | ArrayReadValue, _
    | ArrayReadRawValue, ArrayCheckedBounds -> None

let isFSharpImmutableFieldGetBuiltinName = function
    | name when tryFSharpArrayReadBuiltinName name |> Option.isSome -> true
    | "fsharp_private_immutable_field_get"
    | "fsharp_private_immutable_field_get_unchecked"
    | "fsharp_private_immutable_field_get_raw"
    | "fsharp_private_immutable_field_get_smi" -> true
    | _ -> false

let tryFSharpByteArrayReadBuiltinName =
    function
    | "fsharp_byte_array_get_u8_raw" ->
        Some { Width = ByteArrayReadU8; Bounds = ByteArrayRawBounds }
    | "fsharp_byte_array_get_u8_known_length" ->
        Some { Width = ByteArrayReadU8; Bounds = ByteArrayKnownLengthBounds }
    | "fsharp_byte_array_get_u8_unchecked" ->
        Some { Width = ByteArrayReadU8; Bounds = ByteArrayUncheckedBounds }
    | "fsharp_byte_array_get_u16_be_unchecked" ->
        Some { Width = ByteArrayReadU16BE; Bounds = ByteArrayUncheckedBounds }
    | "fsharp_byte_array_get_u32_be_unchecked" ->
        Some { Width = ByteArrayReadU32BE; Bounds = ByteArrayUncheckedBounds }
    | _ ->
        None

let fSharpByteArrayReadBuiltinName semantics =
    match semantics.Width, semantics.Bounds with
    | ByteArrayReadU8, ByteArrayRawBounds -> Some "fsharp_byte_array_get_u8_raw"
    | ByteArrayReadU8, ByteArrayKnownLengthBounds -> Some "fsharp_byte_array_get_u8_known_length"
    | ByteArrayReadU8, ByteArrayUncheckedBounds -> Some "fsharp_byte_array_get_u8_unchecked"
    | ByteArrayReadU16BE, ByteArrayUncheckedBounds -> Some "fsharp_byte_array_get_u16_be_unchecked"
    | ByteArrayReadU32BE, ByteArrayUncheckedBounds -> Some "fsharp_byte_array_get_u32_be_unchecked"
    | ByteArrayReadU16BE, _
    | ByteArrayReadU32BE, _ -> None

let private isStringScalarAccessBuiltinName name =
    match name with
    | "js_string_length_value"
    | "js_string_char_code_at" -> true
    | _ -> false


let isFSharpByteArrayGetU8KnownLengthBuiltinName (name: string) =
    match tryFSharpByteArrayReadBuiltinName name with
    | Some { Width = ByteArrayReadU8; Bounds = ByteArrayKnownLengthBounds } -> true
    | _ -> false

let isFSharpByteArrayGetU8RawOrUncheckedBuiltinName (name: string) =
    match tryFSharpByteArrayReadBuiltinName name with
    | Some { Width = ByteArrayReadU8; Bounds = ByteArrayRawBounds }
    | Some { Width = ByteArrayReadU8; Bounds = ByteArrayUncheckedBounds } -> true
    | _ -> false

let tryIntegerResultRange (name: string) =
    match tryPackBuiltinFacts name with
    | Some fact -> fact.IntegerRange
    | None -> None

let isSimpleDirectInlineEffectBuiltinName (name: string) =
    match tryPackBuiltinFacts name with
    | Some fact -> fact.DirectInlineEffect
    | None -> false

let isLinearCseBuiltinName (name: string) =
    match name with
    | _ when packBuiltinFacts.Count > 0 && packBuiltinFacts.ContainsKey name -> packBuiltinFacts.[name].LinearCse
    | _ when isStringScalarAccessBuiltinName name -> true
    | _ -> false

let isLowIrCseBuiltinName (name: string) =
    if packBuiltinFacts.Count > 0 && packBuiltinFacts.ContainsKey name then
        packBuiltinFacts.[name].LowIrCse
    elif isLinearCseBuiltinName name then
        true
    else
        match name with
        | "arr_get_index"
        | "arr_len_smi"
        | "str_eq" -> true
        | _ -> false

let hasOnlyDummyResult (name: string) =
    match name with
    | _ when packBuiltinFacts.Count > 0 && packBuiltinFacts.ContainsKey name -> packBuiltinFacts.[name].DummyResult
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

    let tryPackMask () =
        match tryPackBuiltinFacts name with
        | Some { RootArgs = RootArgsAt indexes } -> Some(only indexes)
        | Some { RootArgs = AllRootArgs } -> Some(all())
        | None -> None

    let tryKnownMask () =
        match name with
        | "heap_abs_from_ref"
        | "gc_ref_to_addr" ->
            Some(only [0])
        | "hidden_slot_get" | "hidden_slot_get_ic" | "arr_get_proto" -> Some(only [0])
        | "hidden_slot_set" -> Some(only [0; 2])
        | "shared_record_layout_remember" -> Some(only [0])
        | "shared_record_alloc" -> Some(none())
        | "allocNumber"
        | "allocString"
        | "json_buffer_byte"
        | "json_buffer_retain_slice"
        | "stringEqual" ->
            Some(none())
        | "str_concat"
        | "runtime_host_collate"
        | "runtime_host_locale_tag_valid"
        | "runtime_host_locale_upper"
        | "runtime_host_locale_lower" -> Some(all())
        | "debug_arr_raw_len" ->
            Some(only [0])
        // Language-neutral BigIntCore builtins
        | "bi_from_i64" | "bi_from_float" -> Some(none())
        | "bi_from_smi" | "bi_to_smi_or_self" | "bi_from_string_raw" | "bi_negate"
        | "bi_not" | "bi_shift" | "bi_truncate" | "bi_compare_float"
        | "bi_float_bits" | "bi_string_raw" | "bi_string" -> Some(only [0])
        | "bi_shift_by" | "bi_bitop" | "bi_addsub" | "bi_compare"
        | "bi_mul" | "bi_divrem_raw" | "bi_pow_raw" | "bi_divrem"
        | "bi_pow" | "bi_binary" -> Some(only [0; 1])
        | _ ->
            None

    let tryJavaScriptMask () =
        match javaScriptBuiltinRootArgs.TryGetValue name with
        | true, RootArgsAt indexes -> Some(only indexes)
        | true, AllRootArgs -> Some(all())
        | false, _ -> None

    let tryStringScalarMask () =
        if isStringScalarAccessBuiltinName name then Some(only [0]) else None

    [ tryPackMask
      tryKnownMask
      tryJavaScriptMask
      tryStringScalarMask ]
    |> List.tryPick (fun tryMask -> tryMask())
    |> Option.defaultValue (none())

let resultRootKind (name: string) =
    match name with
    | _ when packBuiltinFacts.Count > 0 && packBuiltinFacts.ContainsKey name -> packBuiltinFacts.[name].Result
    | "heap_ref_from_abs_ptr" -> ResultIsRoot
    // The reference half of an address carried across a safepoint
    // (LowCodeGen rematerializeAddressesAcrossSafepoints).
    | "gc_addr_to_ref" -> ResultIsRoot
    | "dom_weak_get" -> ResultIsRoot
    // The checked allocators of the storage primitives: the new block.
    | "heap_slots_alloc" | "heap_bytes_alloc" -> ResultIsRoot
    // Language-neutral arbitrary-precision integer service (BigIntCore).
    | "bi_from_i64" | "bi_from_float" | "bi_from_smi" | "bi_to_smi_or_self"
    | "bi_from_string_raw" | "bi_negate" | "bi_not" | "bi_shift" | "bi_shift_by"
    | "bi_truncate" | "bi_bitop" | "bi_addsub" | "bi_mul" | "bi_divrem_raw"
    | "bi_pow_raw" | "bi_string_raw" | "bi_string" | "bi_divrem" | "bi_pow"
    | "bi_binary" -> ResultIsRoot
    // A JS tagged result may be either an immediate or a moving heap reference.
    | "hidden_slot_get" | "hidden_slot_get_ic" | "arr_get_proto" | "shared_record_alloc"
    | "obj_create" | "obj_create_default" | "obj_get_prototype"
    | "obj_get_by_val" | "baseline_named_get" | "fn_apply"
    | "fn_call0" | "fn_call1" | "fn_call2" | "fn_call3" | "fn_call4"
    | "js_private_get" | "js_private_set"
    | "to_number" | "to_string" | "num_from_f64_bits" -> ResultIsRoot

    // Builtins in this group return raw integers, Smis, tags, lengths,
    // predicate bits, or dummy write results. Treating them as roots can poison
    // precise GC root frames because raw scalar values may look like compressed
    // heap references.
    | "AllocPtr"
    | "AllocBytes"
    | "HeapExhausted"
    | "HeapBase"
    | "CtxPtr"
    | "CodeAddr"
    | "MemCopy"
    | "gc_ref_to_addr"
    | "gc_protect_range"
    | "gc_clock"
    | "gc_next_ref"
    | "gc_next_ref_strided"
    | "gc_copy"
    | "gc_release_range"
    | "gc_heap_exhausted"
    | "runtime_host_collate"
    | "runtime_host_locale_tag_valid"
    | "runtime_host_locale_upper"
    | "runtime_host_locale_lower"
    // The new slot index: an integer held across the collecting property-array growth.
    // As a root, a multiple of 8 reads as a heap offset and the collector rewrites it.
    | "objSetNamedObjectPropFillNewShape"
    // 1 or 0: whether a shared record's hidden storage has its fixed layout.
    | "shared_record_layout_remember"
    | "heap_abs_from_ref" -> ResultIsNonRoot
    | _ when Set.contains name knownNonRootDomResultBuiltinNames -> ResultIsNonRoot
    | _ when isStringScalarAccessBuiltinName name -> ResultIsNonRoot
    | "js_value_kind"
    | "arr_shape"
    | "arr_len"
    | "arr_len_smi"
    | "arr_has_index"
    | "arr_copy_dense_range"
    | "method_arr_push"
    | "debug_arr_raw_len"
    | "number_to_int_raw"
    | "js_array_length_value"
    | "bi_compare"
    | "bi_compare_float"
    | "bi_float_bits" -> ResultIsNonRoot

    | _ -> ResultRootUnknown

/// The value kind of a builtin's result, when the metadata states one (None: unknown).
let resultValueKind (name: string) : ValueKind option =
    match name with
    | "heap_ref_from_abs_ptr" | "gc_addr_to_ref" | "heap_slots_alloc" | "heap_bytes_alloc" ->
        Some ValueKind.Ref
    | "AllocPtr" | "AllocPtrSet" | "AllocBytes" | "HeapBase" | "CtxPtr" | "CodeAddr" | "gc_ref_to_addr" | "heap_abs_from_ref" ->
        Some ValueKind.RawAddr
    | _ ->
        match resultRootKind name with
        | ResultIsRoot -> Some ValueKind.Value
        | ResultIsNonRoot -> Some ValueKind.Int
        | ResultIsRawAddress -> Some ValueKind.RawAddr
        | ResultRootUnknown -> None

/// The builtin a compiled function implements: its name without a "$<n>" suffix.
let builtinNameOfFunction (name: string) =
    let i = name.LastIndexOf '$'
    if i > 0 && i < name.Length - 1 && name.Substring(i + 1) |> Seq.forall Char.IsDigit then name.Substring(0, i) else name

let semanticDomain (name: string) =
    match name with
    | _ when packBuiltinFacts.Count > 0 && packBuiltinFacts.ContainsKey name -> packBuiltinFacts.[name].Domain
    | _ when (tryHeapRecordConstructor name).IsSome -> (tryHeapRecordConstructor name).Value.Domain
    | "NewArray"
    | "ArrayGet"
    | "ArraySet"
    | "NewRecord"
    | "FieldGet"
    | "FieldSet" -> SourceNeutralSemantics

    | _ when Set.contains name knownSharedAbiBuiltinNames -> SharedAbiSemantics
    | "str_eq"
    | "str_concat"
    | "str_fromCharCode" -> SharedAbiSemantics

    | "AllocPtr"
    | "AllocBytes"
    | "AllocPtrSet"
    | "HeapExhausted"
    | "heap_slots_alloc"
    | "heap_bytes_alloc"
    | "HeapBase"
    | "CtxPtr"
    | "CodeAddr"
    | "MemCopy"
    | "gc_protect_range"
    | "gc_clock"
    | "gc_next_ref"
    | "gc_next_ref_strided"
    | "gc_copy"
    | "gc_release_range"
    | "gc_heap_exhausted"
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
    | "microtask_checkpoint"
    | "microtask_enqueue"
    | "runtime_scratch_root0"
    | "runtime_scratch_root1"
    | "runtime_scratch_root2"
    | "runtime_scratch_root3"
    | "bi_from_i64" | "bi_from_float" | "bi_from_smi" | "bi_to_smi_or_self"
    | "bi_from_string_raw" | "bi_negate" | "bi_not" | "bi_shift" | "bi_shift_by"
    | "bi_truncate" | "bi_bitop" | "bi_addsub" | "bi_compare" | "bi_compare_float"
    | "bi_mul" | "bi_divrem_raw" | "bi_pow_raw" | "bi_float_bits" | "bi_string_raw"
    | "bi_string" | "bi_divrem" | "bi_pow" | "bi_binary" -> RuntimeSemantics

    | _ when isJavaScriptFamilyBuiltinName name -> JavaScriptSemantics
    | "load_global_this"
    | "global_set_by_val"
    | "load_array_prototype"
    | "load_string_prototype"
    | "parseInt"
    | "parseInt_radix"
    | "parseFloat"
    | "to_number"
    | "to_string"
    | "console_log"
    | "console_log_val"
    | "console_log_space"
    | "console_log_newline"
    | "follow_fwd"
    | "invoke_accessor_getter"
    | "invoke_accessor_setter"
    | "proxy_check_in"
    | "proxy_create"
    | "is_regex"
    | "regex_compile"
    | "str_search_re"
    | "str_match_re"
    | "symbol_alloc"
    | "symbol_wellknown"
    | "symbol_publish_context"
    | "error_publish_context"
    | "typeof_to_str"
    | "runtime_length"
    | "num_to_str"
    | "num_toFixed"
    | "num_toString_radix"
    | "num_from_f64_bits" -> JavaScriptSemantics

    | _ -> UnknownSemantics
