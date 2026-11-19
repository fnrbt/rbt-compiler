/// The F# constructors that allocate a heap record, by name.
module Js.FSharpBackend.HeapRecords

open System
open Js.IR.SemanticDomains
open Js.IR.BuiltinMetadata

let private hasPrefix (prefix: string) (value: string) =
    value.StartsWith(prefix, StringComparison.Ordinal)

let private isArrayLiteralConstructorName (name: string) =
    name = "fsharp_array_new" || hasPrefix "fsharp_array_new:" name

let private isPackedAggregateConstructorName (name: string) =
    isArrayLiteralConstructorName name
    || name = "fsharp_tuple_new"
    || hasPrefix "fsharp_tuple_new:" name
    || name = "fsharp_list_cons"
    || hasPrefix "fsharp_list_cons:" name
    || hasPrefix "fsharp_record_new:" name
    || hasPrefix "fsharp_union_new:" name

/// The recognizer the pack installs. An F# array is a storage block (docs/HEAP-LAYOUTS.md): an
/// array of references a slots block, an array of raw 32-bit scalars (root mask 0) a bytes block
/// of 4-byte elements, a byte[] a bytes block of bytes. Records, tuples, cons cells and union
/// cases are records.
let recognize (name: string) : PackHeapRecord option =
    if isArrayLiteralConstructorName name then
        let kind =
            match Js.IR.LowIR.rootMaskOfConstructorName name with
            | Some 0L -> BytesBlock 4
            | _ -> SlotsBlock
        Some { Domain = FSharpSemantics; Kind = kind }
    elif isPackedAggregateConstructorName name then Some { Domain = FSharpSemantics; Kind = RecordSlots }
    elif hasPrefix "fsharp_weak_record_new:" name then Some { Domain = FSharpSemantics; Kind = WeakKeyRecord }
    elif name = "fsharp_byte_array_new" then Some { Domain = FSharpSemantics; Kind = BytesBlock 1 }
    else None

/// Aggregate allocations the linear passes follow: the records, and the resizable array.
let isLinearAggregateConstructorName (name: string) =
    isPackedAggregateConstructorName name
    || name = "fsharp_resize_array_new"
