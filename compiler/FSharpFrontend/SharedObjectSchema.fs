module Rbt.Compiler.FSharpFrontend.SharedObjectSchema

open System.Text

let private stableSlot (parts: string list) =
    let bytes = Encoding.UTF8.GetBytes(String.concat "/" parts)
    let mutable hash = 1469598103934665603UL
    for b in bytes do
        hash <- hash ^^^ uint64 b
        hash <- hash * 1099511628211UL
    20000L + int64 (hash &&& 0x3FFFFFFFUL)

let recordFieldSlot recordName fieldName =
    stableSlot ["record"; recordName; fieldName]
