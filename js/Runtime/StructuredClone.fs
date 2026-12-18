/// StructuredClone diagnostic support.
///
/// The old managed serializer/deserializer walked and materialized JIT heap
/// values directly. Structured clone must be reintroduced as a JIT/QuoteLang
/// job over primitive buffers so JS values do not cross into managed code.
module Js.Runtime.StructuredClone

open System.Collections.Generic

// ============================================================================
// Property name registry: maps FNV-1a hash to property name.
// This remains only for TypeError/debug diagnostics that report a property hash.
// ============================================================================

let private lockObj = obj()
let private hashToName = Dictionary<int64, string>()

/// Register a property name with its FNV-1a hash if not already present.
let registerPropertyNameWithHash (hash: int64) (name: string) =
    lock lockObj (fun () ->
        if not (hashToName.ContainsKey hash) then
            hashToName.[hash] <- name)

/// Register a property name so diagnostics can resolve generated property hashes.
let registerPropertyName (name: string) =
    let hash = Builtins.hashPropertyName name
    lock lockObj (fun () ->
        hashToName.[hash] <- name)

/// Look up a property name by its FNV-1a hash.
let tryGetPropertyName (hash: int64) : string option =
    lock lockObj (fun () ->
        match hashToName.TryGetValue(hash) with
        | true, name -> Some name
        | _ -> None)
