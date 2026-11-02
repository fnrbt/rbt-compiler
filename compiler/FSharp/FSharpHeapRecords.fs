/// The F# constructors that allocate a heap record, by name.
module Js.FSharpBackend.HeapRecords

open System
open Js.IR.SemanticDomains
open Js.IR.BuiltinMetadata

let private hasPrefix (prefix: string) (value: string) =
    value.StartsWith(prefix, StringComparison.Ordinal)

let private isPackedAggregateConstructorName (name: string) =
    name = "fsharp_array_new"
    || hasPrefix "fsharp_array_new:" name
    || name = "fsharp_tuple_new"
    || hasPrefix "fsharp_tuple_new:" name
    || name = "fsharp_list_cons"
    || hasPrefix "fsharp_list_cons:" name
    || hasPrefix "fsharp_record_new:" name
    || hasPrefix "fsharp_union_new:" name

/// The recognizer the pack installs.
let recognize (name: string) : PackHeapRecord option =
    if isPackedAggregateConstructorName name then Some { Domain = FSharpSemantics; Kind = RecordSlots }
    elif name = "fsharp_byte_array_new" then Some { Domain = FSharpSemantics; Kind = RecordBytes }
    else None

/// Aggregate allocations the linear passes follow: the records, and the resizable array.
let isLinearAggregateConstructorName (name: string) =
    isPackedAggregateConstructorName name
    || name = "fsharp_resize_array_new"
