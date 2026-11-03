/// The F# front-end's field accesses on its own heap records (private records, compact
/// records, the module record). They are SemanticBuiltins of the F# domain, from HighLang down;
/// the shared IR has no node for them. The operations and their builtin names are here.
module Js.FSharpBackend.FieldOps

open Js.IR
open Js.IR.SemanticDomains

module HL = Js.IR.HighLang

type FieldGetOp =
    | FSharpPrivateImmutableFieldGet
    | FSharpPrivateImmutableFieldGetUnchecked
    | FSharpPrivateImmutableFieldGetSmi
    | FSharpPrivateFieldGetSmi
    | FSharpPrivateFieldGetSmiUnchecked
    | FSharpCompactFieldGet
    | FSharpCompactFieldGetSmi

type FieldSetOp =
    | FSharpPrivateFieldSetUnchecked
    | FSharpPrivateFieldSetSmi
    | FSharpPrivateFieldSetSmiUnchecked
    | FSharpCompactFieldSetSmi

let fieldGetBuiltinName = function
    | FSharpPrivateImmutableFieldGet -> "fsharp_private_immutable_field_get"
    | FSharpPrivateImmutableFieldGetUnchecked -> "fsharp_private_immutable_field_get_unchecked"
    | FSharpPrivateImmutableFieldGetSmi -> "fsharp_private_immutable_field_get_smi"
    | FSharpPrivateFieldGetSmi -> "fsharp_private_field_get_smi"
    | FSharpPrivateFieldGetSmiUnchecked -> "fsharp_private_field_get_smi_unchecked"
    | FSharpCompactFieldGet -> "fsharp_compact_field_get"
    | FSharpCompactFieldGetSmi -> "fsharp_compact_field_get_smi"

let fieldSetBuiltinName = function
    | FSharpPrivateFieldSetUnchecked -> "fsharp_private_field_set_unchecked"
    | FSharpPrivateFieldSetSmi -> "fsharp_private_field_set_smi"
    | FSharpPrivateFieldSetSmiUnchecked -> "fsharp_private_field_set_smi_unchecked"
    | FSharpCompactFieldSetSmi -> "fsharp_compact_field_set_smi"

let private allGets =
    [ FSharpPrivateImmutableFieldGet; FSharpPrivateImmutableFieldGetUnchecked; FSharpPrivateImmutableFieldGetSmi
      FSharpPrivateFieldGetSmi; FSharpPrivateFieldGetSmiUnchecked; FSharpCompactFieldGet; FSharpCompactFieldGetSmi ]

let private allSets =
    [ FSharpPrivateFieldSetUnchecked; FSharpPrivateFieldSetSmi; FSharpPrivateFieldSetSmiUnchecked; FSharpCompactFieldSetSmi ]

let private getByName = allGets |> List.map (fun op -> fieldGetBuiltinName op, op) |> Map.ofList
let private setByName = allSets |> List.map (fun op -> fieldSetBuiltinName op, op) |> Map.ofList

let fieldGetRef op = HL.semanticBuiltinRef FSharpSemantics (fieldGetBuiltinName op)
let fieldSetRef op = HL.semanticBuiltinRef FSharpSemantics (fieldSetBuiltinName op)

/// `receiver.[slot]` read with `op`.
let fieldGet op (receiver: HL.Expr) (slot: HL.Expr) : HL.Expr =
    HL.SemanticBuiltin(fieldGetRef op, [ receiver; slot ])

/// `receiver.[slot] <- value` with `op`.
let fieldSet op (receiver: HL.Expr) (slot: HL.Expr) (value: HL.Expr) : HL.Expr =
    HL.SemanticBuiltin(fieldSetRef op, [ receiver; slot; value ])

/// A field read built by `fieldGet`: its operation, receiver and slot.
let (|FieldGet|_|) (expr: HL.Expr) =
    match expr with
    | HL.SemanticBuiltin(builtin, [ receiver; slot ]) when builtin.Domain = FSharpSemantics ->
        getByName |> Map.tryFind builtin.Name |> Option.map (fun op -> op, receiver, slot)
    | _ -> None
