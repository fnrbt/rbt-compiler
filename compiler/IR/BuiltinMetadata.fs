/// Central metadata for runtime/compiler builtin names.
///
/// This module is intentionally independent of HighLang so lower IRs can share
/// the same builtin classification without creating compile-order cycles.
module Js.IR.BuiltinMetadata

open System
open Js.IR.SemanticDomains

type BuiltinResultRootKind =
    | ResultIsRoot
    | ResultIsNonRoot
    | ResultRootUnknown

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

type FSharpArrayWriteSemantics =
    | ArrayWriteValue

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

type FSharpByteArrayWriteSemantics =
    | ByteArrayWriteU8

type FSharpStringScalarBoundsMode =
    | StringCheckedBounds
    | StringUncheckedBounds

type FSharpStringScalarAccess =
    | StringLengthValue of FSharpStringScalarBoundsMode
    | StringCharCodeAt of FSharpStringScalarBoundsMode

type JavaScriptStringScalarAccess =
    | JsStringLengthValue
    | JsStringCharCodeAt

type StringCaseConversionSemantics =
    | StringToLower
    | StringToUpper

type FSharpStringBuiltin =
    | FSharpStringRootArgs of int list

type FSharpFloatBuiltin =
    | FSharpFloatUnary
    | FSharpFloatBinary
    | FSharpFloatOpcodeBinary

type JavaScriptStringMethod =
    | JsStringReceiverOnly
    | JsStringWithSearchValue
    | JsStringWithOneStringLikeArgument
    | JsStringWithTwoStringLikeArguments
    | JsStringWithPadFillArgument

type JavaScriptArrayBuiltin =
    | JsArrayNoRootArgs
    | JsArrayReceiverOnly
    | JsArrayReceiverAndValue
    | JsArrayReceiverAndIndexValue

type JavaScriptMathBuiltin =
    | JsMathUnaryInput
    | JsMathBinaryInput

type JavaScriptNumberBuiltin =
    | JsNumberPredicate
    | JsNumberToIntRaw

type JavaScriptFunctionBuiltin =
    | JsFunctionApply

type JavaScriptPromiseBuiltin =
    | JsPromiseNoRootArgs
    | JsPromiseReceiverOnly
    | JsPromiseReceiverAndValue

type JavaScriptRegexBuiltin =
    | JsRegexNoRootArgs
    | JsRegexReceiverOnly
    | JsRegexReceiverAndValue

type JavaScriptObjectBuiltin =
    | JsObjectNoRootArgs
    | JsObjectRootArgs of int list

type FSharpCharPredicateSemantics =
    | CharIsWhitespaceAscii
    | CharIsDigitAscii
    | CharIsHexDigitAscii
    | CharIsLetterAscii
    | CharIsLetterOrDigitAscii
    | CharIsCssIdentStartAscii
    | CharIsCssIdentCharAscii
    | CharIsHtmlIdentStartAscii
    | CharIsHtmlIdentCharAscii
    | CharIsHtmlAttrNameAscii

type FSharpCompactFieldFactKind =
    | CompactFieldRef
    | CompactFieldSmi
    | CompactImmutableFieldRef
    | CompactImmutableFieldSmi

type FSharpPrivateFieldSmiOperation =
    | PrivateFieldGetSmi
    | PrivateFieldGetSmiUnchecked
    | PrivateFieldSetSmi
    | PrivateFieldSetSmiUnchecked
    | PrivateFieldAddSmiUnchecked

type FreshAggregateProjectionShape =
    | FixedSlotProjection of slot: int64
    | IndexedSlotProjection
    | IndexedSlotWithKnownLengthProjection

let private hasPrefix (prefix: string) (value: string) =
    value.StartsWith(prefix, StringComparison.Ordinal)

let private knownFSharpBuiltinNames =
    Set.ofList [
        "fsharp_array_alloc"
        "fsharp_array_alloc_raw"
        "fsharp_array_alloc_root"
        "fsharp_array_get_index"
        "fsharp_array_get_index_raw"
        "fsharp_array_get_index_raw_known_length"
        "fsharp_array_get_index_raw_unchecked"
        "fsharp_array_len_smi"
        "fsharp_array_new"
        "fsharp_array_set"
        "fsharp_array_wb"
        "fsharp_array_backed_pop"
        "fsharp_byte_array_alloc"
        "fsharp_byte_array_get_u16_be_unchecked"
        "fsharp_byte_array_get_u32_be_unchecked"
        "fsharp_byte_array_get_u8_known_length"
        "fsharp_byte_array_get_u8_raw"
        "fsharp_byte_array_get_u8_unchecked"
        "fsharp_byte_array_len_smi"
        "fsharp_byte_array_new"
        "fsharp_byte_array_set_u8"
        "fsharp_char_is_css_ident_char_ascii"
        "fsharp_char_is_css_ident_start_ascii"
        "fsharp_char_is_digit_ascii"
        "fsharp_char_is_hex_digit_ascii"
        "fsharp_char_is_html_attr_name_ascii"
        "fsharp_char_is_html_ident_char_ascii"
        "fsharp_char_is_html_ident_start_ascii"
        "fsharp_char_is_letter_ascii"
        "fsharp_char_is_letter_or_digit_ascii"
        "fsharp_char_is_whitespace_ascii"
        "fsharp_char_to_string"
        "fsharp_compact_field_get"
        "fsharp_compact_field_get_smi"
        "fsharp_compact_field_set_smi"
        "fsharp_float_abs"
        "fsharp_float_acos"
        "fsharp_float_arith"
        "fsharp_float_asin"
        "fsharp_float_atan"
        "fsharp_float_atan2"
        "fsharp_float_box_raw"
        "fsharp_float_cbrt"
        "fsharp_float_ceil"
        "fsharp_float_compare_raw"
        "fsharp_float_cos"
        "fsharp_float_exp"
        "fsharp_float_floor"
        "fsharp_float_from_value_raw"
        "fsharp_float_log"
        "fsharp_float_log10"
        "fsharp_float_log2"
        "fsharp_float_parse_ok_raw"
        "fsharp_float_pow"
        "fsharp_float_round"
        "fsharp_float_sin"
        "fsharp_float_sqrt"
        "fsharp_float_tan"
        "fsharp_float_to_string"
        "fsharp_float_unbox_raw"
        "fsharp_float_to_int_raw"
        "fsharp_float_trunc"
        "fsharp_future_helper"
        "fsharp_int64_to_string"
        "fsharp_int64_parse_ok_raw"
        "fsharp_int64_parse_radix_ok_raw"
        "fsharp_int64_parse_radix_raw"
        "fsharp_int64_parse_raw"
        "fsharp_object_new"
        "fsharp_regex_empty_match"
        "fsharp_uint64_parse_ok_raw"
        "fsharp_uint64_parse_radix_ok_raw"
        "fsharp_list_cons"
        "fsharp_list_head"
        "fsharp_list_tail"
        "fsharp_private_field_add_smi_unchecked"
        "fsharp_private_field_get_smi"
        "fsharp_private_field_get_smi_unchecked"
        "fsharp_private_field_set_smi"
        "fsharp_private_field_set_smi_unchecked"
        "fsharp_private_field_set_unchecked"
        "fsharp_private_immutable_field_get"
        "fsharp_private_immutable_field_get_raw"
        "fsharp_private_immutable_field_get_smi"
        "fsharp_private_immutable_field_get_unchecked"
        "fsharp_private_union_tag"
        "fsharp_ref_field_wb"
        "fsharp_resize_array_get_index"
        "fsharp_resize_array_index_of"
        "fsharp_resize_array_index_of_from"
        "fsharp_resize_array_len_smi"
        "fsharp_resize_array_new"
        "fsharp_resize_array_pop"
        "fsharp_resize_array_push"
        "fsharp_resize_array_set"
        "fsharp_resize_array_splice"
        "fsharp_string_builder_to_string"
        "fsharp_string_char_code_at"
        "fsharp_string_char_code_at_unchecked"
        "fsharp_string_contains"
        "fsharp_string_ends_with"
        "fsharp_string_ends_with_lit"
        "fsharp_string_ends_with_lower_lit"
        "fsharp_string_eq_lit"
        "fsharp_string_eq_lit_value"
        "fsharp_string_eq_lower_lit"
        "fsharp_string_index_of"
        "fsharp_string_index_of_char"
        "fsharp_string_length_unchecked_value"
        "fsharp_string_length_value"
        "fsharp_string_replace"
        "fsharp_string_split_parts"
        "fsharp_string_split_parts_remove_empty"
        "fsharp_string_starts_with"
        "fsharp_string_starts_with_lit"
        "fsharp_string_starts_with_lower_lit"
        "fsharp_string_substring"
        "fsharp_string_to_lower"
        "fsharp_string_to_upper"
        "fsharp_string_trim"
        "fsharp_string_trim_end"
        "fsharp_string_trim_start"
        "fsharp_tuple_new"
        "fsharp_ucd_bidi_class"
        "fsharp_ucd_bidi_mirroring_glyph"
        "fsharp_ucd_bidi_paired_bracket"
        "fsharp_ucd_bidi_paired_bracket_type"
        "fsharp_ucd_canonical_combining_class"
        "fsharp_ucd_canonical_compose"
        "fsharp_ucd_canonical_decomposition"
        "fsharp_ucd_compatibility_decomposition"
        "fsharp_ucd_copy_to_byte_array"
        "fsharp_ucd_data_length"
        "fsharp_ucd_east_asian_width"
        "fsharp_ucd_general_category"
        "fsharp_ucd_grapheme_cluster_break"
        "fsharp_ucd_indic_positional_category"
        "fsharp_ucd_indic_syllabic_category"
        "fsharp_ucd_is_alphabetic"
        "fsharp_ucd_is_bidi_control"
        "fsharp_ucd_is_default_ignorable"
        "fsharp_ucd_is_emoji"
        "fsharp_ucd_is_emoji_component"
        "fsharp_ucd_is_emoji_modifier"
        "fsharp_ucd_is_emoji_modifier_base"
        "fsharp_ucd_is_emoji_presentation"
        "fsharp_ucd_is_extended_pictographic"
        "fsharp_ucd_is_grapheme_base"
        "fsharp_ucd_is_grapheme_extend"
        "fsharp_ucd_is_id_continue"
        "fsharp_ucd_is_id_start"
        "fsharp_ucd_is_join_control"
        "fsharp_ucd_is_lowercase"
        "fsharp_ucd_is_math"
        "fsharp_ucd_is_noncharacter"
        "fsharp_ucd_is_uppercase"
        "fsharp_ucd_is_variation_selector"
        "fsharp_ucd_is_white_space"
        "fsharp_ucd_is_xid_continue"
        "fsharp_ucd_is_xid_start"
        "fsharp_ucd_joining_group"
        "fsharp_ucd_joining_type"
        "fsharp_ucd_line_break"
        "fsharp_ucd_nfc_quick_check"
        "fsharp_ucd_nfd_quick_check"
        "fsharp_ucd_nfkc_quick_check"
        "fsharp_ucd_nfkd_quick_check"
        "fsharp_ucd_script"
        "fsharp_ucd_sentence_break"
        "fsharp_ucd_simple_lowercase"
        "fsharp_ucd_simple_titlecase"
        "fsharp_ucd_simple_uppercase"
        "fsharp_ucd_vertical_orientation"
        "fsharp_ucd_word_break"
        "fsharp_union_tag"
    ]

let private knownSharedAbiBuiltinNames =
    Set.ofList [
        "browser_buffer_append"
        "browser_buffer_builder_abort"
        "browser_buffer_builder_begin"
        "browser_buffer_builder_byte"
        "browser_buffer_builder_code_unit"
        "browser_buffer_builder_commit"
        "browser_buffer_length"
        "browser_buffer_release"
        "browser_buffer_retain"
        "browser_buffer_slice"
        "browser_buffer_u8"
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
        "browser_host_timer_arm"
        "browser_host_timer_callback_debug_enabled"
        "browser_host_timer_callback_enter"
        "browser_host_timer_callback_leave"
        "browser_host_timer_callback_register_name"
        "browser_host_timer_callback_register_value"
        "browser_host_timer_clear"
        "browser_host_timer_take_due"
        "browser_host_wait_ms"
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
        "browser_rtc_set_local_desc"
        "browser_rtc_set_remote_desc"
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
        "dom_thin_inner_html_get"
        "dom_thin_inner_html_set"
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
        "json_buffer_byte"
        "json_buffer_retain_slice"
        "program_result_begin"
        "program_result_code_unit"
        "program_result_commit"
        "runtime_host_date_now_ms"
        "runtime_host_now_ms"
    ]

let private knownJavaScriptBuiltinNames =
    Set.ofList [
        "js_add_slow"
        "js_add_slow_runtime"
        "js_arg_count"
        "js_args_base"
        "abstractEqual"
        "allocNumber"
        "allocString"
        "dyn_prop_get"
        "dyn_prop_set"
        "dyn_prop_set_direct"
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
        "js_construct_apply"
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
        "js_object_constructor"
        "js_object_create"
        "js_object_create_static_native"
        "js_object_define_properties"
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
        "js_throw_type_error_null"
        "js_throw_type_error_undefined"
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
        "typeofOp"
    ]

let isJavaScriptBuiltinName name =
    Set.contains name knownJavaScriptBuiltinNames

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
        "dom_thin_inner_html_get"
        "dom_thin_inner_html_set"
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

let isFSharpPackedAggregateConstructorName (name: string) =
    name = "fsharp_array_new"
    || hasPrefix "fsharp_array_new:" name
    || name = "fsharp_tuple_new"
    || hasPrefix "fsharp_tuple_new:" name
    || name = "fsharp_list_cons"
    || hasPrefix "fsharp_list_cons:" name
    || hasPrefix "fsharp_record_new:" name
    || hasPrefix "fsharp_union_new:" name

let isFSharpListConsConstructorName (name: string) =
    name = "fsharp_list_cons"
    || hasPrefix "fsharp_list_cons:" name

let tryFreshAggregateProjectionShape =
    function
    | "fsharp_list_head" -> Some(FixedSlotProjection 0L)
    | "fsharp_list_tail" -> Some(FixedSlotProjection 1L)
    | "fsharp_union_tag"
    | "fsharp_private_union_tag" -> Some(FixedSlotProjection 0L)
    | "fsharp_compact_field_get"
    | "fsharp_compact_field_get_smi"
    | "fsharp_private_field_get_smi"
    | "fsharp_private_field_get_smi_unchecked"
    | "fsharp_private_immutable_field_get"
    | "fsharp_private_immutable_field_get_unchecked"
    | "fsharp_private_immutable_field_get_raw"
    | "fsharp_private_immutable_field_get_smi"
    | "arr_get_index"
    | "fsharp_array_get_index"
    | "fsharp_array_get_index_raw"
    | "fsharp_array_get_index_raw_unchecked" -> Some IndexedSlotProjection
    | "fsharp_array_get_index_raw_known_length" -> Some IndexedSlotWithKnownLengthProjection
    | _ -> None

let isFreshAggregateLengthReadBuiltinName =
    function
    | "arr_len_smi"
    | "fsharp_array_len_smi" -> true
    | _ -> false

let isFSharpLinearAggregateConstructorName (name: string) =
    isFSharpPackedAggregateConstructorName name
    || name = "fsharp_resize_array_new"

let isFSharpByteArrayConstructorName (name: string) =
    name = "fsharp_byte_array_new"

let isFSharpAggregateAllocationConstructorName (name: string) =
    isFSharpPackedAggregateConstructorName name
    || isFSharpByteArrayConstructorName name

let private fsharpStaticStringPairSetContainsPrefix = "fsharp_static_string_pair_set_contains:"
let private fsharpStaticStringStringMapTryFindPrefix = "fsharp_static_string_string_map_tryfind:"

let isFSharpStaticStringPairSetContainsName (name: string) =
    hasPrefix fsharpStaticStringPairSetContainsPrefix name

let isFSharpStaticStringStringMapTryFindName (name: string) =
    hasPrefix fsharpStaticStringStringMapTryFindPrefix name

let isFSharpStaticStringLookupName (name: string) =
    isFSharpStaticStringPairSetContainsName name
    || isFSharpStaticStringStringMapTryFindName name

let tryFSharpCharPredicateBuiltinName =
    function
    | "fsharp_char_is_whitespace_ascii" -> Some CharIsWhitespaceAscii
    | "fsharp_char_is_digit_ascii" -> Some CharIsDigitAscii
    | "fsharp_char_is_hex_digit_ascii" -> Some CharIsHexDigitAscii
    | "fsharp_char_is_letter_ascii" -> Some CharIsLetterAscii
    | "fsharp_char_is_letter_or_digit_ascii" -> Some CharIsLetterOrDigitAscii
    | "fsharp_char_is_css_ident_start_ascii" -> Some CharIsCssIdentStartAscii
    | "fsharp_char_is_css_ident_char_ascii" -> Some CharIsCssIdentCharAscii
    | "fsharp_char_is_html_ident_start_ascii" -> Some CharIsHtmlIdentStartAscii
    | "fsharp_char_is_html_ident_char_ascii" -> Some CharIsHtmlIdentCharAscii
    | "fsharp_char_is_html_attr_name_ascii" -> Some CharIsHtmlAttrNameAscii
    | _ -> None

let fSharpCharPredicateBuiltinName =
    function
    | CharIsWhitespaceAscii -> "fsharp_char_is_whitespace_ascii"
    | CharIsDigitAscii -> "fsharp_char_is_digit_ascii"
    | CharIsHexDigitAscii -> "fsharp_char_is_hex_digit_ascii"
    | CharIsLetterAscii -> "fsharp_char_is_letter_ascii"
    | CharIsLetterOrDigitAscii -> "fsharp_char_is_letter_or_digit_ascii"
    | CharIsCssIdentStartAscii -> "fsharp_char_is_css_ident_start_ascii"
    | CharIsCssIdentCharAscii -> "fsharp_char_is_css_ident_char_ascii"
    | CharIsHtmlIdentStartAscii -> "fsharp_char_is_html_ident_start_ascii"
    | CharIsHtmlIdentCharAscii -> "fsharp_char_is_html_ident_char_ascii"
    | CharIsHtmlAttrNameAscii -> "fsharp_char_is_html_attr_name_ascii"

let isFSharpCharPredicateName (name: string) =
    tryFSharpCharPredicateBuiltinName name |> Option.isSome

let tryFSharpStringCaseConversionBuiltinName =
    function
    | "fsharp_string_to_lower" -> Some StringToLower
    | "fsharp_string_to_upper" -> Some StringToUpper
    | _ -> None

let fSharpStringCaseConversionBuiltinName =
    function
    | StringToLower -> "fsharp_string_to_lower"
    | StringToUpper -> "fsharp_string_to_upper"

let tryJavaScriptStringCaseConversionBuiltinName =
    function
    | "method_str_toLowerCase" -> Some StringToLower
    | "method_str_toUpperCase" -> Some StringToUpper
    | _ -> None

let javaScriptStringCaseConversionBuiltinName =
    function
    | StringToLower -> "method_str_toLowerCase"
    | StringToUpper -> "method_str_toUpperCase"

let tryJavaScriptStringMethodBuiltinName =
    function
    | "method_str_at"
    | "method_str_charAt"
    | "method_str_charCodeAt"
    | "method_str_codePointAt"
    | "method_str_substring"
    | "method_str_substr"
    | "method_str_slice"
    | "method_str_toString"
    | "method_str_toUpperCase"
    | "method_str_toLowerCase"
    | "method_str_trim"
    | "method_str_trimStart"
    | "method_str_trimEnd"
    | "method_str_repeat" ->
        Some JsStringReceiverOnly
    | "method_str_indexOf"
    | "method_str_lastIndexOf"
    | "method_str_includes"
    | "method_str_split"
    | "method_str_split_remove_empty" ->
        Some JsStringWithSearchValue
    | "method_str_startsWith"
    | "method_str_endsWith" ->
        Some JsStringWithOneStringLikeArgument
    | "method_str_replace" ->
        Some JsStringWithTwoStringLikeArguments
    | "method_str_padStart"
    | "method_str_padEnd" ->
        Some JsStringWithPadFillArgument
    | _ ->
        None

let isJavaScriptStringMethodBuiltinName name =
    tryJavaScriptStringMethodBuiltinName name |> Option.isSome

let tryJavaScriptArrayBuiltinName =
    function
    | "arr_alloc"
    | "arr_alloc_empty_capacity"
    | "arr_set_ctx"
    | "method_arr_push_ctx" ->
        Some JsArrayNoRootArgs
    | "arr_shape"
    | "arr_len"
    | "arr_len_smi"
    | "arr_get"
    | "arr_get_index"
    | "arr_has_index"
    | "arr_fixup_alloc"
    | "arr_pop"
    | "arr_is_array"
    | "method_arr_pop"
    | "method_arr_shift"
    | "method_arr_reverse"
    | "method_arr_slice"
    | "method_arr_splice"
    | "method_arr_sort_numeric"
    | "method_arr_flat" ->
        Some JsArrayReceiverOnly
    | "arr_push"
    | "array_spread_append"
    | "method_arr_push"
    | "method_arr_unshift"
    | "method_arr_indexOf"
    | "method_arr_indexOf_from"
    | "method_arr_includes"
    | "method_arr_concat"
    | "method_arr_fill"
    | "method_arr_join" ->
        Some JsArrayReceiverAndValue
    | "arr_set" ->
        Some JsArrayReceiverAndIndexValue
    | _ ->
        None

let isJavaScriptArrayBuiltinName name =
    tryJavaScriptArrayBuiltinName name |> Option.isSome

let tryJavaScriptMathBuiltinName =
    function
    | "math_abs"
    | "math_floor"
    | "math_ceil"
    | "math_round"
    | "math_sqrt"
    | "math_sin"
    | "math_cos"
    | "math_tan"
    | "math_log"
    | "math_log2"
    | "math_log10"
    | "math_exp"
    | "math_cbrt"
    | "math_asin"
    | "math_acos"
    | "math_atan"
    | "math_sinh"
    | "math_cosh"
    | "math_tanh"
    | "math_log1p"
    | "math_expm1"
    | "math_asinh"
    | "math_acosh"
    | "math_atanh"
    | "math_clz32"
    | "math_random" ->
        Some JsMathUnaryInput
    | "math_pow"
    | "math_atan2"
    | "math_hypot"
    | "math_imul" ->
        Some JsMathBinaryInput
    | _ ->
        None

let isJavaScriptMathBuiltinName name =
    tryJavaScriptMathBuiltinName name |> Option.isSome

let tryJavaScriptNumberBuiltinName =
    function
    | "number_isNaN"
    | "number_isFinite"
    | "number_isInteger"
    | "number_isSafeInteger" ->
        Some JsNumberPredicate
    | "number_to_int_raw" ->
        Some JsNumberToIntRaw
    | _ ->
        None

let isJavaScriptNumberBuiltinName name =
    tryJavaScriptNumberBuiltinName name |> Option.isSome

let tryJavaScriptFunctionBuiltinName =
    function
    | "fn_apply"
    | "fn_apply_protected" ->
        Some JsFunctionApply
    | _ ->
        None

let isJavaScriptFunctionBuiltinName name =
    tryJavaScriptFunctionBuiltinName name |> Option.isSome

let tryJavaScriptPromiseBuiltinName =
    function
    | "promise_create" ->
        Some JsPromiseNoRootArgs
    | "promise_get_state"
    | "promise_get_value"
    | "promise_get_continuation"
    | "promise_get_state_any"
    | "promise_get_value_any" ->
        Some JsPromiseReceiverOnly
    | "promise_set_continuation"
    | "promise_resolve"
    | "promise_reject"
    | "promise_set_continuation_any"
    | "promise_resolve_any"
    | "promise_reject_any" ->
        Some JsPromiseReceiverAndValue
    | _ ->
        None

let isJavaScriptPromiseBuiltinName name =
    tryJavaScriptPromiseBuiltinName name |> Option.isSome

let tryJavaScriptRegexBuiltinName =
    function
    | "regexVmRun" ->
        Some JsRegexNoRootArgs
    | "regex_is_global"
    | "regex_get_last_index"
    | "regex_get_source"
    | "regex_get_flags_bits" ->
        Some JsRegexReceiverOnly
    | "regex_set_last_index"
    | "regex_compile"
    | "regex_exec_from"
    | "regex_linear_exec"
    | "regex_test"
    | "regex_match_all"
    | "regex_find_all_pos" ->
        Some JsRegexReceiverAndValue
    | _ ->
        None

let isJavaScriptRegexBuiltinName name =
    tryJavaScriptRegexBuiltinName name |> Option.isSome

let tryJavaScriptObjectBuiltinName =
    function
    | "obj_create_default" ->
        Some JsObjectNoRootArgs
    | "obj_create"
    | "obj_tostring_tag"
    | "obj_get_prototype"
    | "obj_keys"
    | "obj_symbol_keys"
    | "obj_values"
    | "obj_entries"
    | "obj_prevent_extensions"
    | "obj_is_extensible"
    | "obj_keys_enum"
    | "obj_keys_enum_proto" ->
        Some(JsObjectRootArgs [0])
    | "obj_set_prototype"
    | "obj_get_by_name"
    | "obj_get_by_val"
    | "obj_get_val_coercible"
    | "obj_get_accessor_setter"
    | "obj_get_prop_flags"
    | "obj_assign"
    | "obj_delete_by_name"
    | "obj_delete_by_key"
    | "objDeleteOwnByNameFast" ->
        Some(JsObjectRootArgs [0; 1])
    | "obj_get_by_hash" ->
        Some(JsObjectRootArgs [0])
    | "obj_set_prop"
    | "obj_set_accessor_setter"
    | "obj_set_by_val"
    | "obj_define_own_data_by_name" ->
        Some(JsObjectRootArgs [0; 1; 2])
    | "obj_set_prop_flags" ->
        Some(JsObjectRootArgs [0; 1])
    | "objDefineOwnPropertyByNameFlags" ->
        Some(JsObjectRootArgs [0; 1; 2; 3])
    | _ ->
        None

let isJavaScriptObjectBuiltinName name =
    tryJavaScriptObjectBuiltinName name |> Option.isSome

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

let tryFSharpArrayWriteBuiltinName =
    function
    | "fsharp_array_set" -> Some ArrayWriteValue
    | _ -> None

let fSharpArrayWriteBuiltinName =
    function
    | ArrayWriteValue -> "fsharp_array_set"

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

let tryFSharpByteArrayWriteBuiltinName =
    function
    | "fsharp_byte_array_set_u8" -> Some ByteArrayWriteU8
    | _ -> None

let fSharpByteArrayWriteBuiltinName =
    function
    | ByteArrayWriteU8 -> "fsharp_byte_array_set_u8"

let tryFSharpStringScalarAccessBuiltinName =
    function
    | "fsharp_string_length_value" -> Some(StringLengthValue StringCheckedBounds)
    | "fsharp_string_length_unchecked_value" -> Some(StringLengthValue StringUncheckedBounds)
    | "fsharp_string_char_code_at" -> Some(StringCharCodeAt StringCheckedBounds)
    | "fsharp_string_char_code_at_unchecked" -> Some(StringCharCodeAt StringUncheckedBounds)
    | _ -> None

let fSharpStringScalarAccessBuiltinName =
    function
    | StringLengthValue StringCheckedBounds -> "fsharp_string_length_value"
    | StringLengthValue StringUncheckedBounds -> "fsharp_string_length_unchecked_value"
    | StringCharCodeAt StringCheckedBounds -> "fsharp_string_char_code_at"
    | StringCharCodeAt StringUncheckedBounds -> "fsharp_string_char_code_at_unchecked"

let fSharpStringLengthBuiltinName bounds =
    fSharpStringScalarAccessBuiltinName (StringLengthValue bounds)

let fSharpStringCharCodeAtBuiltinName bounds =
    fSharpStringScalarAccessBuiltinName (StringCharCodeAt bounds)

let isFSharpStringScalarAccessBuiltinName name =
    tryFSharpStringScalarAccessBuiltinName name |> Option.isSome

let tryFSharpStringBuiltinName =
    function
    | "fsharp_string_builder_to_string"
    | "fsharp_string_char_code_at"
    | "fsharp_string_char_code_at_unchecked"
    | "fsharp_string_ends_with_lit"
    | "fsharp_string_ends_with_lower_lit"
    | "fsharp_string_eq_lit"
    | "fsharp_string_eq_lit_value"
    | "fsharp_string_eq_lower_lit"
    | "fsharp_string_index_of_char"
    | "fsharp_string_length_unchecked_value"
    | "fsharp_string_length_value"
    | "fsharp_string_starts_with_lit"
    | "fsharp_string_starts_with_lower_lit"
    | "fsharp_string_substring"
    | "fsharp_string_to_lower"
    | "fsharp_string_to_upper"
    | "fsharp_string_trim"
    | "fsharp_string_trim_end"
    | "fsharp_string_trim_start" ->
        Some(FSharpStringRootArgs [0])
    | "fsharp_string_contains"
    | "fsharp_string_ends_with"
    | "fsharp_string_index_of"
    | "fsharp_string_starts_with" ->
        Some(FSharpStringRootArgs [0; 1])
    | "fsharp_string_replace"
    | "fsharp_string_split_parts"
    | "fsharp_string_split_parts_remove_empty" ->
        Some(FSharpStringRootArgs [0; 1; 2])
    | _ ->
        None

let isFSharpStringBuiltinName name =
    tryFSharpStringBuiltinName name |> Option.isSome

let tryFSharpFloatBuiltinName =
    function
    | "fsharp_float_abs"
    | "fsharp_float_acos"
    | "fsharp_float_asin"
    | "fsharp_float_atan"
    | "fsharp_float_cbrt"
    | "fsharp_float_ceil"
    | "fsharp_float_cos"
    | "fsharp_float_exp"
    | "fsharp_float_floor"
    | "fsharp_float_from_value_raw"
    | "fsharp_float_log"
    | "fsharp_float_log10"
    | "fsharp_float_log2"
    | "fsharp_float_round"
    | "fsharp_float_sin"
    | "fsharp_float_sqrt"
    | "fsharp_float_tan"
    | "fsharp_float_unbox_raw"
    | "fsharp_float_to_int_raw"
    | "fsharp_float_trunc" ->
        Some FSharpFloatUnary
    | "fsharp_float_atan2"
    | "fsharp_float_pow" ->
        Some FSharpFloatBinary
    | "fsharp_float_arith"
    | "fsharp_float_compare_raw" ->
        Some FSharpFloatOpcodeBinary
    | _ ->
        None

let isFSharpFloatBuiltinName name =
    tryFSharpFloatBuiltinName name |> Option.isSome

let tryJavaScriptStringScalarAccessBuiltinName =
    function
    | "js_string_length_value" -> Some JsStringLengthValue
    | "js_string_char_code_at" -> Some JsStringCharCodeAt
    | _ -> None

let isJavaScriptStringScalarAccessBuiltinName name =
    tryJavaScriptStringScalarAccessBuiltinName name |> Option.isSome

let isStringScalarAccessBuiltinName name =
    isFSharpStringScalarAccessBuiltinName name
    || isJavaScriptStringScalarAccessBuiltinName name

let isFSharpByteArrayGetU8UncheckedBuiltinName (name: string) =
    match tryFSharpByteArrayReadBuiltinName name with
    | Some { Width = ByteArrayReadU8; Bounds = ByteArrayUncheckedBounds } -> true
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

let tryIntegerResultRange name =
    match tryFSharpByteArrayReadBuiltinName name with
    | Some { Width = ByteArrayReadU8 } -> Some(UnsignedIntegerResult 8)
    | Some { Width = ByteArrayReadU16BE } -> Some(UnsignedIntegerResult 16)
    | Some { Width = ByteArrayReadU32BE } -> Some(UnsignedIntegerResult 32)
    | None ->
        match tryFSharpStringScalarAccessBuiltinName name with
        | Some(StringCharCodeAt _) -> Some(UnsignedIntegerResult 16)
        | Some(StringLengthValue _)
        | None -> None

let tryFSharpPrivateFieldSmiBuiltinName =
    function
    | "fsharp_private_field_get_smi" -> Some PrivateFieldGetSmi
    | "fsharp_private_field_get_smi_unchecked" -> Some PrivateFieldGetSmiUnchecked
    | "fsharp_private_field_set_smi" -> Some PrivateFieldSetSmi
    | "fsharp_private_field_set_smi_unchecked" -> Some PrivateFieldSetSmiUnchecked
    | "fsharp_private_field_add_smi_unchecked" -> Some PrivateFieldAddSmiUnchecked
    | _ -> None

let fSharpPrivateFieldSmiBuiltinName =
    function
    | PrivateFieldGetSmi -> "fsharp_private_field_get_smi"
    | PrivateFieldGetSmiUnchecked -> "fsharp_private_field_get_smi_unchecked"
    | PrivateFieldSetSmi -> "fsharp_private_field_set_smi"
    | PrivateFieldSetSmiUnchecked -> "fsharp_private_field_set_smi_unchecked"
    | PrivateFieldAddSmiUnchecked -> "fsharp_private_field_add_smi_unchecked"

let isFSharpPrivateFieldGetSmiUncheckedBuiltinName (name: string) =
    tryFSharpPrivateFieldSmiBuiltinName name = Some PrivateFieldGetSmiUnchecked

let isFSharpPrivateFieldSetSmiUncheckedBuiltinName (name: string) =
    tryFSharpPrivateFieldSmiBuiltinName name = Some PrivateFieldSetSmiUnchecked

let private isFSharpPrivateFieldSmiFactBuiltinName name =
    match tryFSharpPrivateFieldSmiBuiltinName name with
    | Some PrivateFieldGetSmi
    | Some PrivateFieldGetSmiUnchecked
    | Some PrivateFieldSetSmi
    | Some PrivateFieldSetSmiUnchecked -> true
    | Some PrivateFieldAddSmiUnchecked
    | None -> false

let tryFSharpCompactFieldFactKind =
    function
    | "fsharp_compact_field_get_smi" -> Some CompactFieldSmi
    | "fsharp_compact_field_set_smi" -> Some CompactFieldSmi
    | name when isFSharpPrivateFieldSmiFactBuiltinName name -> Some CompactFieldSmi
    | "fsharp_private_field_set_unchecked" -> Some CompactFieldRef
    | "fsharp_private_immutable_field_get_smi" -> Some CompactImmutableFieldSmi
    | "fsharp_private_immutable_field_get"
    | "fsharp_private_immutable_field_get_unchecked"
    | "fsharp_private_immutable_field_get_raw" -> Some CompactImmutableFieldRef
    | "fsharp_compact_field_get" -> Some CompactFieldRef
    | _ -> None

let isFSharpCompactFieldFactKindImmutable =
    function
    | CompactImmutableFieldRef
    | CompactImmutableFieldSmi -> true
    | CompactFieldRef
    | CompactFieldSmi -> false

let fSharpCompactFieldFactKindLabel =
    function
    | CompactFieldRef -> "ref"
    | CompactFieldSmi -> "smi"
    | CompactImmutableFieldRef -> "immut-ref"
    | CompactImmutableFieldSmi -> "immut-smi"

let isFSharpCompactFieldGetBuiltinName =
    function
    | "fsharp_compact_field_get"
    | "fsharp_compact_field_get_smi"
    | "fsharp_private_field_get_smi_unchecked"
    | "fsharp_private_field_get_smi"
    | "fsharp_private_immutable_field_get"
    | "fsharp_private_immutable_field_get_unchecked"
    | "fsharp_private_immutable_field_get_raw"
    | "fsharp_private_immutable_field_get_smi" -> true
    | _ -> false

let isFSharpCompactFieldSetBuiltinName =
    function
    | "fsharp_compact_field_set_smi"
    | "fsharp_private_field_set_smi_unchecked"
    | "fsharp_private_field_set_smi"
    | "fsharp_private_field_set_unchecked" -> true
    | _ -> false

let isSmiProducingBuiltinName =
    function
    | "arr_len_smi"
    | "fsharp_array_len_smi"
    | "fsharp_byte_array_len_smi" -> true
    | name ->
        tryFSharpCompactFieldFactKind name = Some CompactFieldSmi
        || tryFSharpCompactFieldFactKind name = Some CompactImmutableFieldSmi

let isSimpleDirectInlineEffectBuiltinName =
    function
    | name when
        tryFSharpPrivateFieldSmiBuiltinName name = Some PrivateFieldSetSmiUnchecked
        || tryFSharpPrivateFieldSmiBuiltinName name = Some PrivateFieldAddSmiUnchecked -> true
    | "fsharp_private_field_set_unchecked"
        -> true
    | _ -> false

let isLinearInlinePureBuiltinName (name: string) =
    match name with
    | "arr_get_index"
    | "fsharp_array_get_index"
    | "fsharp_array_get_index_raw"
    | "fsharp_array_get_index_raw_unchecked"
    | "fsharp_byte_array_get_u8_raw"
    | "fsharp_byte_array_get_u8_known_length"
    | "fsharp_byte_array_get_u8_unchecked"
    | "fsharp_byte_array_get_u16_be_unchecked"
    | "fsharp_byte_array_get_u32_be_unchecked"
    | "arr_len_smi"
    | "fsharp_array_len_smi"
    | "fsharp_byte_array_len_smi"
    | "fsharp_list_head"
    | "fsharp_list_tail"
    | "fsharp_union_tag"
    | "fsharp_private_union_tag"
    | "fsharp_compact_field_get"
    | "fsharp_compact_field_get_smi"
    | "fsharp_private_immutable_field_get"
    | "fsharp_private_immutable_field_get_smi"
    | "fsharp_private_field_get_smi_unchecked"
    | "fsharp_private_field_get_smi"
    | "fsharp_string_index_of_char"
    | "fsharp_string_eq_lower_lit"
    | "fsharp_string_eq_lit"
    | "fsharp_string_eq_lit_value"
    | "fsharp_string_starts_with"
    | "fsharp_string_starts_with_lower_lit"
    | "fsharp_string_ends_with"
    | "fsharp_string_ends_with_lower_lit"
    | "str_eq" -> true
    | _ when isFSharpCharPredicateName name -> true
    | _ when isStringScalarAccessBuiltinName name -> true
    | _ when isFSharpStaticStringStringMapTryFindName name -> true
    | _ -> false

let preservesCompactFieldFactsBuiltinName (name: string) =
    isLinearInlinePureBuiltinName name
    || name = "fsharp_private_immutable_field_get_unchecked"
    || name = "fsharp_private_immutable_field_get_raw"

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
    | _ when isStringScalarAccessBuiltinName name -> true
    | _ -> false

let isLowIrCseBuiltinName (name: string) =
    if isLinearCseBuiltinName name then
        true
    else
        match name with
        | "arr_get_index"
        | "fsharp_resize_array_get_index"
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
        | "fsharp_resize_array_len_smi"
        | "fsharp_array_len_smi"
        | "fsharp_byte_array_len_smi"
        | "fsharp_ucd_data_length"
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
    | "fsharp_ucd_copy_to_byte_array"
    | "fsharp_resize_array_set"
    | "fsharp_resize_array_splice"
    | "arr_set"
    | "hidden_slot_set"
    | "method_arr_push"
    | "fsharp_resize_array_push" -> true
    | _ -> false

let builtinRootArgMask (name: string) (argCount: int) =
    let only indexes =
        let indexSet = Set.ofList indexes
        Array.init argCount (fun i -> Set.contains i indexSet)
    let all () = Array.create argCount true
    let none () = Array.create argCount false

    let tryKnownMask () =
        match name with
        | "heap_abs_from_ref" ->
            Some(only [0])
        | "allocNumber"
        | "allocString"
        | "fsharp_float_box_raw"
        | "json_buffer_byte"
        | "json_buffer_retain_slice"
        | "stringEqual" ->
            Some(none())
        | "str_concat" ->
            Some(all())
        | "fsharp_float_parse_ok_raw"
        | "fsharp_float_to_string"
        | "fsharp_int64_parse_ok_raw"
        | "fsharp_int64_parse_raw" ->
            Some(only [0])
        | "fsharp_int64_parse_radix_ok_raw"
        | "fsharp_int64_parse_radix_raw" ->
            Some(only [0])
        | "fsharp_uint64_parse_ok_raw" ->
            Some(only [0])
        | "fsharp_uint64_parse_radix_ok_raw" ->
            Some(only [0])
        | _ ->
            None

    let tryJavaScriptStringMethodMask () =
        match tryJavaScriptStringMethodBuiltinName name with
        | Some JsStringReceiverOnly ->
            Some(only [0])
        | Some JsStringWithSearchValue
        | Some JsStringWithOneStringLikeArgument ->
            Some(only [0; 1])
        | Some JsStringWithTwoStringLikeArguments ->
            Some(only [0; 1; 2])
        | Some JsStringWithPadFillArgument ->
            Some(only [0; 2])
        | None ->
            None

    let tryJavaScriptFamilyMask () =
        match tryJavaScriptFunctionBuiltinName name with
        | Some JsFunctionApply ->
            Some(all())
        | None ->
            match tryJavaScriptPromiseBuiltinName name with
            | Some JsPromiseNoRootArgs ->
                Some(none())
            | Some JsPromiseReceiverOnly ->
                Some(only [0])
            | Some JsPromiseReceiverAndValue ->
                Some(only [0; 1])
            | None ->
                match tryJavaScriptRegexBuiltinName name with
                | Some JsRegexNoRootArgs ->
                    Some(none())
                | Some JsRegexReceiverOnly ->
                    Some(only [0])
                | Some JsRegexReceiverAndValue ->
                    Some(only [0; 1])
                | None ->
                    match tryJavaScriptObjectBuiltinName name with
                    | Some JsObjectNoRootArgs ->
                        Some(none())
                    | Some(JsObjectRootArgs indexes) ->
                        Some(only indexes)
                    | None ->
                        match tryJavaScriptArrayBuiltinName name with
                        | Some JsArrayNoRootArgs ->
                            Some(none())
                        | Some JsArrayReceiverOnly ->
                            Some(only [0])
                        | Some JsArrayReceiverAndValue ->
                            Some(only [0; 1])
                        | Some JsArrayReceiverAndIndexValue ->
                            Some(only [0; 2])
                        | None ->
                            None

    let tryJavaScriptMathMask () =
        match tryJavaScriptMathBuiltinName name with
        | Some JsMathUnaryInput ->
            Some(only [0])
        | Some JsMathBinaryInput ->
            Some(all())
        | None ->
            None

    let tryLegacyStringMask () =
        match name with
        | _ when isFSharpStringBuiltinName name ->
            match tryFSharpStringBuiltinName name with
            | Some(FSharpStringRootArgs indexes) ->
                Some(only indexes)
            | None ->
                None
        | _ when isJavaScriptStringScalarAccessBuiltinName name ->
            Some(only [0])
        | _ ->
            None

    let tryFSharpScalarMask () =
        match name with
        | _ when isFSharpFloatBuiltinName name ->
            match tryFSharpFloatBuiltinName name with
            | Some FSharpFloatUnary ->
                Some(only [0])
            | Some FSharpFloatBinary ->
                Some(all())
            | Some FSharpFloatOpcodeBinary ->
                Some(only [1; 2])
            | None ->
                None
        | "fsharp_resize_array_len_smi"
        | "fsharp_array_len_smi"
        | "fsharp_byte_array_len_smi"
        | "fsharp_resize_array_get_index"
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
            Some(only [0])
        | "fsharp_resize_array_push" ->
            Some(only [0; 1])
        | "fsharp_resize_array_index_of"
        | "fsharp_resize_array_index_of_from" ->
            Some(only [0; 1])
        | "fsharp_array_backed_pop"
        | "fsharp_resize_array_pop" ->
            Some(only [0])
        | "fsharp_resize_array_splice" ->
            Some(only [0])
        | "fsharp_resize_array_set"
        | "fsharp_array_set"
        | "fsharp_byte_array_set_u8"
        | "fsharp_private_field_set_unchecked" ->
            Some(only [0; 2])
        | "fsharp_ucd_copy_to_byte_array" ->
            Some(only [0])
        | _ ->
            None

    [ tryKnownMask
      tryJavaScriptStringMethodMask
      tryJavaScriptFamilyMask
      tryJavaScriptMathMask
      tryLegacyStringMask
      tryFSharpScalarMask ]
    |> List.tryPick (fun tryMask -> tryMask())
    |> Option.defaultValue (none())

let resultRootKind (name: string) =
    match name with
    | "heap_ref_from_abs_ptr" -> ResultIsRoot
    | "dom_weak_get" -> ResultIsRoot

    // Builtins in this group return raw integers, Smis, tags, lengths,
    // predicate bits, or dummy write results. Treating them as roots can poison
    // precise GC root frames because raw scalar values may look like compressed
    // heap references.
    | "AllocPtr"
    | "AllocBytes"
    | "HeapBase"
    | "CtxPtr"
    | "MemCopy"
    | "heap_abs_from_ref" -> ResultIsNonRoot
    | _ when Set.contains name knownNonRootDomResultBuiltinNames -> ResultIsNonRoot
    | _ when isFSharpStaticStringPairSetContainsName name -> ResultIsNonRoot
    | _ when isFSharpCharPredicateName name -> ResultIsNonRoot
    | _ when isStringScalarAccessBuiltinName name -> ResultIsNonRoot
    | "js_value_kind"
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
    | "fsharp_string_index_of"
    | "fsharp_string_contains"
    | "arr_shape"
    | "arr_len"
    | "arr_len_smi"
    | "fsharp_resize_array_len_smi"
    | "fsharp_resize_array_index_of"
    | "fsharp_resize_array_index_of_from"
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
    | "fsharp_resize_array_push"
    | "fsharp_resize_array_set"
    | "fsharp_resize_array_splice"
    | "debug_arr_raw_len"
    | "number_to_int_raw"
    | "fsharp_int64_parse_ok_raw"
    | "fsharp_int64_parse_radix_ok_raw"
    | "fsharp_int64_parse_radix_raw"
    | "fsharp_int64_parse_raw"
    | "fsharp_uint64_parse_ok_raw"
    | "fsharp_uint64_parse_radix_ok_raw"
    | "fsharp_float_from_value_raw"
    | "fsharp_float_parse_ok_raw"
    | "fsharp_float_unbox_raw"
    | "fsharp_float_to_int_raw"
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
    | "fsharp_byte_array_set_u8"
    | "fsharp_ucd_copy_to_byte_array"
    | "fsharp_ucd_data_length" -> ResultIsNonRoot

    | _ -> ResultRootUnknown

let semanticDomain (name: string) =
    match name with
    | _ when Set.contains name knownFSharpBuiltinNames -> FSharpSemantics
    | _ when isFSharpPackedAggregateConstructorName name -> FSharpSemantics
    | _ when isFSharpByteArrayConstructorName name -> FSharpSemantics
    | _ when isFSharpStaticStringLookupName name -> FSharpSemantics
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
    | "microtask_enqueue"
    | "runtime_scratch_root0"
    | "runtime_scratch_root1"
    | "runtime_scratch_root2"
    | "runtime_scratch_root3" -> RuntimeSemantics

    | _ when isJavaScriptArrayBuiltinName name -> JavaScriptSemantics
    | _ when isJavaScriptStringMethodBuiltinName name -> JavaScriptSemantics
    | _ when isJavaScriptObjectBuiltinName name -> JavaScriptSemantics
    | _ when isJavaScriptBuiltinName name -> JavaScriptSemantics
    | _ when isJavaScriptFunctionBuiltinName name -> JavaScriptSemantics
    | _ when isJavaScriptPromiseBuiltinName name -> JavaScriptSemantics
    | _ when isJavaScriptNumberBuiltinName name -> JavaScriptSemantics
    | _ when isJavaScriptMathBuiltinName name -> JavaScriptSemantics
    | _ when isJavaScriptRegexBuiltinName name -> JavaScriptSemantics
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
