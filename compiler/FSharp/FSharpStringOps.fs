/// The F# front-end's string tests against a literal and its case conversions: SemanticBuiltins
/// of the F# domain. The operations and their builtin names are here.
module Js.FSharpBackend.StringOps

open Js.IR
open Js.IR.SemanticDomains

module HL = Js.IR.HighLang

type FSharpStringLiteralTestOp =
    | FSharpStringEqLit
    | FSharpStringEqLitValue
    | FSharpStringStartsWithLit
    | FSharpStringEndsWithLit

type FSharpStringCaseConversionOp =
    | FSharpStringToLower
    | FSharpStringToUpper

let caseConversionBuiltinName = function
    | FSharpStringToLower -> "fsharp_string_to_lower"
    | FSharpStringToUpper -> "fsharp_string_to_upper"

let caseConversionBuiltinRef op =
    semanticBuiltinRef FSharpSemantics (caseConversionBuiltinName op)

let caseConversion op value =
    HL.SemanticBuiltin(caseConversionBuiltinRef op, [value])

/// The case conversion a SemanticBuiltin stands for, if it is one.
let tryCaseConversionBuiltin (builtin: SemanticBuiltinRef) =
    if builtin.Domain <> FSharpSemantics then
        None
    else
        match builtin.Name with
        | "fsharp_string_to_lower" -> Some FSharpStringToLower
        | "fsharp_string_to_upper" -> Some FSharpStringToUpper
        | _ -> None

let literalTestBuiltinName = function
    | FSharpStringEqLit -> "fsharp_string_eq_lit"
    | FSharpStringEqLitValue -> "fsharp_string_eq_lit_value"
    | FSharpStringStartsWithLit -> "fsharp_string_starts_with_lit"
    | FSharpStringEndsWithLit -> "fsharp_string_ends_with_lit"

/// The literal test a SemanticBuiltin stands for, if it is one.
let tryLiteralTestBuiltin (builtin: SemanticBuiltinRef) =
    if builtin.Domain <> FSharpSemantics then
        None
    else
        match builtin.Name with
        | "fsharp_string_eq_lit" -> Some FSharpStringEqLit
        | "fsharp_string_eq_lit_value" -> Some FSharpStringEqLitValue
        | "fsharp_string_starts_with_lit" -> Some FSharpStringStartsWithLit
        | "fsharp_string_ends_with_lit" -> Some FSharpStringEndsWithLit
        | _ -> None

let literalTestBuiltinRef op =
    semanticBuiltinRef FSharpSemantics (literalTestBuiltinName op)

/// The same test against the lower-cased input.
let lowercaseLiteralTestBuiltinRef = function
    | FSharpStringEqLit
    | FSharpStringEqLitValue ->
        Some(semanticBuiltinRef FSharpSemantics "fsharp_string_eq_lower_lit")
    | FSharpStringStartsWithLit ->
        Some(semanticBuiltinRef FSharpSemantics "fsharp_string_starts_with_lower_lit")
    | FSharpStringEndsWithLit ->
        Some(semanticBuiltinRef FSharpSemantics "fsharp_string_ends_with_lower_lit")
