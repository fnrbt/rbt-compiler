/// Metadata for the F# pack's runtime builtins (js/FSharpRuntime/ and the ones the F# code
/// generator emits inline): what the generic backend needs to know about each of them - semantic
/// domain, heap-reference arguments and result, and whether the CSE passes may merge it. Supplied
/// through the pack (Backend.LanguagePack.BuiltinFacts): the generic tables in
/// compiler/IR/BuiltinMetadata.fs name no F# builtin.
module Js.FSharpBackend.BuiltinFacts

open Js.IR
open Js.IR.SemanticDomains
open Js.IR.BuiltinMetadata

let private fsharp = packBuiltinFactsOf FSharpSemantics

let private group (fact: PackBuiltinFacts) (names: string list) = names |> List.map (fun name -> name, fact)

let facts : (string * PackBuiltinFacts) list =
    List.concat [
      // String(char[]): argument 0 is the compact code-unit array, the result a string.
      // JS callback export can collect and retains the source closure and name.
      group { fsharp with RootArgs = RootArgsAt [ 0; 2 ]; Result = ResultIsRoot }
          ("fsharp_js_export" :: [ for n in 0 .. 6 -> sprintf "fsharp_js_export%d" n ])
      group { fsharp with Result = ResultIsRoot } [ "fsharp_js_new_array" ]
      group { fsharp with RootArgs = RootArgsAt [ 0 ]; Result = ResultIsRoot } [ "fsharp_string_from_char_array" ]
      // .NET's text of a double from its JavaScript text (argument 0) and the number (argument 1).
      group { fsharp with RootArgs = RootArgsAt [ 0; 1 ]; Result = ResultIsRoot } [ "fsharp_float_text_dotnet" ]
      // A builder's length and one code unit of it, read without joining it (no allocation).
      group { fsharp with RootArgs = RootArgsAt [ 0 ]; Result = ResultIsNonRoot } [ "fsharp_string_builder_length"; "fsharp_string_builder_char_at" ]
      // The collection count, behind the identity table.
      group { fsharp with Result = ResultIsNonRoot } [ "fsharp_gc_count" ]
      // The fold of an ordinal ignore-case comparison: a string in, a string out.
      group { fsharp with RootArgs = RootArgsAt [ 0 ]; Result = ResultIsRoot } [ "fsharp_string_ordinal_ignore_case_fold" ]
      // WebUtility.HtmlDecode: a string in, a string out.
      group { fsharp with RootArgs = RootArgsAt [ 0 ]; Result = ResultIsRoot } [ "fsharp_html_decode" ]
      // Native runtime (FSharpNativeRuntime): a string in, a byte count out; raw memory in, a
      // string out; a decoded code point and width out.
      group { fsharp with RootArgs = RootArgsAt [ 0 ]; Result = ResultIsNonRoot } [ "fsharp_string_utf8_length"; "fsharp_string_utf8_encode" ]
      group { fsharp with Result = ResultIsRoot } [ "fsharp_string_from_utf8" ]
      group { fsharp with Result = ResultIsNonRoot } [ "fsharp_utf8_decode_at" ]
      group { fsharp with RootArgs = RootArgsAt [ 0 ]; Result = ResultIsNonRoot } [ "fsharp_native_unicode_lookup" ]
      group { fsharp with RootArgs = RootArgsAt [ 0; 1 ]; Result = ResultIsRoot } [ "fsharp_native_string_case" ]
      // Char.ToUpperInvariant / ToLowerInvariant above U+007F: a code point in, a code point out.
      group { fsharp with Result = ResultIsNonRoot } [ "fsharp_char_to_upper_dotnet"; "fsharp_char_to_lower_dotnet" ]
      // A new array, a string, a boxed number (an integral one may be a Smi): a JS value.
      group { fsharp with Result = ResultIsRoot } [
          "fsharp_array_alloc"
          "fsharp_array_alloc_raw"
          "fsharp_array_alloc_root"
          "fsharp_array_new"
          "fsharp_byte_array_alloc"
          "fsharp_byte_array_new"
          "fsharp_char_to_string"
          "fsharp_float_box_raw"
          "fsharp_int64_to_string"
          "fsharp_resize_array_new"
          "fsharp_string_alloc" ]
      // The builtins named in the generic tables before the pack mechanism, with what those said.
      group fsharp [
          "fsharp_array_wb"
          "fsharp_list_cons"
          "fsharp_ref_field_wb"
          "fsharp_tuple_new" ]
      // The Unicode character database: a code point in, a property value (an integer) out ...
      group { fsharp with Result = ResultIsNonRoot } [
          "fsharp_ucd_bidi_class"
          "fsharp_ucd_bidi_mirroring_glyph"
          "fsharp_ucd_bidi_paired_bracket"
          "fsharp_ucd_bidi_paired_bracket_type"
          "fsharp_ucd_canonical_combining_class"
          "fsharp_ucd_canonical_compose"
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
          "fsharp_ucd_word_break" ]
      // ... or, for a decomposition, an array of code points.
      group { fsharp with Result = ResultIsRoot } [
          "fsharp_ucd_canonical_decomposition"
          "fsharp_ucd_compatibility_decomposition" ]
      // A string, or the element popped off a JS array: a JS value.
      group { fsharp with RootArgs = RootArgsAt [0]; Result = ResultIsRoot } [
          "fsharp_array_backed_pop"
          "fsharp_float_to_string"
          "fsharp_string_builder_to_string"
          "fsharp_string_substring"
          "fsharp_string_to_lower"
          "fsharp_string_to_upper"
          "fsharp_string_trim"
          "fsharp_string_trim_end"
          "fsharp_string_trim_start" ]
      // An element of an array whose elements the collector scans (a raw-element array is read
      // with the _raw getters), or of a JS array: a JS value.
      group { fsharp with RootArgs = RootArgsAt [0]; Result = ResultIsRoot; LowIrCse = true } [
          "fsharp_array_get_index"
          "fsharp_resize_array_get_index" ]
      group { fsharp with RootArgs = RootArgsAt [0]; Result = ResultIsNonRoot; LowIrCse = true } [
          "fsharp_array_get_index_raw"
          "fsharp_array_get_index_raw_known_length"
          "fsharp_array_get_index_raw_unchecked"
          "fsharp_array_len_smi"
          "fsharp_byte_array_len_smi"
          "fsharp_resize_array_len_smi" ]
      group { fsharp with RootArgs = RootArgsAt [0; 2]; Result = ResultIsNonRoot; DummyResult = true } [
          "fsharp_array_set"
          "fsharp_byte_array_set_u8"
          "fsharp_resize_array_set" ]
      // A raw scalar into an array of raw elements: the stored value is an int, a char or a
      // bool, not a reference - as a root, a multiple of 8 reads as a heap offset and the
      // collector rewrites it (a loop counter stored with `a.[0] <- i` ended its loop).
      group { fsharp with RootArgs = RootArgsAt [0]; Result = ResultIsNonRoot; DummyResult = true } [
          "fsharp_array_set_raw" ]
      group { fsharp with RootArgs = RootArgsAt [0]; Result = ResultIsNonRoot; LowIrCse = true; IntegerRange = Some(UnsignedIntegerResult 16) } [
          "fsharp_byte_array_get_u16_be_unchecked" ]
      group { fsharp with RootArgs = RootArgsAt [0]; Result = ResultIsNonRoot; LowIrCse = true; IntegerRange = Some(UnsignedIntegerResult 32) } [
          "fsharp_byte_array_get_u32_be_unchecked" ]
      group { fsharp with RootArgs = RootArgsAt [0]; Result = ResultIsNonRoot; LowIrCse = true; IntegerRange = Some(UnsignedIntegerResult 8) } [
          "fsharp_byte_array_get_u8_known_length"
          "fsharp_byte_array_get_u8_raw"
          "fsharp_byte_array_get_u8_unchecked" ]
      group { fsharp with Result = ResultIsNonRoot; LinearCse = true; LowIrCse = true } [
          "fsharp_char_is_css_ident_char_ascii"
          "fsharp_char_is_css_ident_start_ascii"
          "fsharp_char_is_digit_ascii"
          "fsharp_char_is_hex_digit_ascii"
          "fsharp_char_is_html_attr_name_ascii"
          "fsharp_char_is_html_ident_char_ascii"
          "fsharp_char_is_html_ident_start_ascii"
          "fsharp_char_is_letter_ascii"
          "fsharp_char_is_letter_or_digit_ascii"
          "fsharp_char_is_whitespace_ascii" ]
      // The checked getters read a slot the collector scans and interpret what they load as a
      // tagged value (they follow a forwarded reference): a JS value. A list's tail is a cons
      // cell or the empty list's 0.
      group { fsharp with RootArgs = RootArgsAt [0]; Result = ResultIsRoot; LinearCse = true; LowIrCse = true } [
          "fsharp_compact_field_get"
          "fsharp_list_head"
          "fsharp_list_tail"
          "fsharp_private_immutable_field_get" ]
      // The unchecked getters load a slot as it is: what it holds - a reference, a raw integer, a
      // half of a double - is for the reader to state.
      group { fsharp with RootArgs = RootArgsAt [0]; LinearCse = true; LowIrCse = true } [
          "fsharp_private_immutable_field_get_raw"
          "fsharp_private_immutable_field_get_unchecked" ]
      group { fsharp with RootArgs = RootArgsAt [0]; Result = ResultIsNonRoot; LinearCse = true; LowIrCse = true } [
          "fsharp_compact_field_get_smi"
          "fsharp_private_field_get_smi"
          "fsharp_private_field_get_smi_unchecked"
          "fsharp_private_immutable_field_get_smi"
          "fsharp_private_union_tag"
          "fsharp_string_ends_with_lit"
          "fsharp_string_ends_with_lower_lit"
          "fsharp_string_eq_lit"
          "fsharp_string_eq_lit_value"
          "fsharp_string_eq_lower_lit"
          "fsharp_string_index_of_char"
          "fsharp_string_length_unchecked_value"
          "fsharp_string_length_value"
          "fsharp_string_starts_with_lit"
          "fsharp_string_starts_with_lower_lit"
          "fsharp_union_tag" ]
      group { fsharp with RootArgs = RootArgsAt [0]; Result = ResultIsNonRoot; DummyResult = true } [
          "fsharp_compact_field_set_smi"
          "fsharp_private_field_set_smi"
          "fsharp_resize_array_splice"
          "fsharp_ucd_copy_to_byte_array" ]
      // Float arithmetic on two tagged numbers: a tagged number.
      group { fsharp with RootArgs = RootArgsAt [1; 2]; Result = ResultIsRoot } [
          "fsharp_float_arith" ]
      group { fsharp with RootArgs = RootArgsAt [1; 2]; Result = ResultIsNonRoot } [
          "fsharp_float_compare_raw" ]
      group { fsharp with RootArgs = RootArgsAt [0]; Result = ResultIsNonRoot } [
          "fsharp_float_from_value_raw"
          "fsharp_float_parse_ok_raw"
          "fsharp_float_unbox_raw"
          "fsharp_int64_parse_ok_raw"
          "fsharp_int64_parse_radix_ok_raw"
          "fsharp_int64_parse_radix_raw"
          "fsharp_int64_parse_raw"
          "fsharp_uint64_parse_ok_raw"
          "fsharp_uint64_parse_radix_ok_raw" ]
      group { fsharp with RootArgs = RootArgsAt [0]; Result = ResultIsNonRoot; DirectInlineEffect = true } [
          "fsharp_private_field_add_smi_unchecked" ]
      group { fsharp with RootArgs = RootArgsAt [0]; Result = ResultIsNonRoot; DummyResult = true; DirectInlineEffect = true } [
          "fsharp_private_field_set_smi_unchecked" ]
      group { fsharp with RootArgs = RootArgsAt [0; 2]; Result = ResultIsNonRoot; DummyResult = true; DirectInlineEffect = true } [
          "fsharp_private_field_set_unchecked" ]
      group { fsharp with RootArgs = RootArgsAt [0; 1]; Result = ResultIsNonRoot; DummyResult = true } [
          "fsharp_resize_array_push" ]
      group { fsharp with RootArgs = RootArgsAt [0]; Result = ResultIsNonRoot; LinearCse = true; LowIrCse = true; IntegerRange = Some(UnsignedIntegerResult 16) } [
          "fsharp_string_char_code_at"
          "fsharp_string_char_code_at_unchecked" ]
      group { fsharp with RootArgs = RootArgsAt [0; 1]; Result = ResultIsNonRoot } [
          "fsharp_string_contains"
          "fsharp_string_index_of" ]
      group { fsharp with RootArgs = RootArgsAt [0]; Result = ResultIsNonRoot; LinearCse = true; LowIrCse = true } [
          "fsharp_string_hash" ]
      group { fsharp with RootArgs = RootArgsAt [0; 1]; Result = ResultIsNonRoot; LinearCse = true; LowIrCse = true } [
          "fsharp_string_compare_ordinal"
          "fsharp_string_equals"
          "fsharp_string_ends_with"
          "fsharp_string_starts_with" ]
      // String.Split as .NET does it: the string, the separators (a string or a string[]); a JS
      // array of the entries.
      group { fsharp with RootArgs = RootArgsAt [ 0; 1 ]; Result = ResultIsRoot } [ "fsharp_string_split_dotnet" ]
      // Double.Parse / TryParse: the string in, the double's bits (or the not-a-number mark) out.
      group { fsharp with RootArgs = RootArgsAt [ 0 ]; Result = ResultIsNonRoot } [ "fsharp_float_parse_dotnet_raw" ]
      group { fsharp with RootArgs = RootArgsAt [0; 1; 2]; Result = ResultIsRoot } [
          "fsharp_string_replace"
          "fsharp_string_split_parts"
          "fsharp_string_split_parts_remove_empty" ]
      group { fsharp with Result = ResultIsNonRoot; LowIrCse = true } [
          "fsharp_ucd_data_length" ]
    ]
