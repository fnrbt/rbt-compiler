/// Builtin names and recognizers only the F# pack and the F# front-end read: char predicates,
/// array and string accessor names, the private and compact record field facts the F# LowIR
/// passes use, and the fresh-aggregate projections of the F# linear passes. (The tables the
/// generic LowIR CSE rules read are still in compiler/IR/BuiltinMetadata.fs.)
module Js.FSharpBackend.BuiltinNames

open Js.IR.BuiltinMetadata

type FSharpArrayWriteSemantics =
    /// An element the collector traces (a slots block): the value is a reference by use.
    | ArrayWriteValue
    /// A raw 32-bit scalar (a bytes block of 4-byte elements): the value is not a root.
    | ArrayWriteScalar

type FSharpByteArrayWriteSemantics =
    | ByteArrayWriteU8

type FSharpStringScalarBoundsMode =
    | StringCheckedBounds
    | StringUncheckedBounds

type FSharpStringScalarAccess =
    | StringLengthValue of FSharpStringScalarBoundsMode
    | StringCharCodeAt of FSharpStringScalarBoundsMode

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

let fSharpArrayWriteBuiltinName =
    function
    | ArrayWriteValue -> "fsharp_array_set"
    | ArrayWriteScalar -> "fsharp_array_set_raw"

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

let isFSharpByteArrayGetU8UncheckedBuiltinName (name: string) =
    match tryFSharpByteArrayReadBuiltinName name with
    | Some { Width = ByteArrayReadU8; Bounds = ByteArrayUncheckedBounds } -> true
    | _ -> false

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

let isSmiProducingBuiltinName =
    function
    | "arr_len_smi"
    | "fsharp_array_len_smi"
    | "fsharp_byte_array_len_smi" -> true
    | name ->
        tryFSharpCompactFieldFactKind name = Some CompactFieldSmi
        || tryFSharpCompactFieldFactKind name = Some CompactImmutableFieldSmi
