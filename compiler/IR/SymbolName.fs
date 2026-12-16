/// Deterministic symbol naming helpers for static / AOT linking.
module Js.IR.SymbolName

open System.Text

[<Literal>]
let private Fnv1aOffsetBasis64 = 14695981039346656037UL

[<Literal>]
let private Fnv1aPrime64 = 1099511628211UL

/// Compute the standard 64-bit FNV-1a hash of the UTF-8 encoding of `text`.
let fnv1a64 (text: string) : uint64 =
    let bytes = Encoding.UTF8.GetBytes(if isNull text then "" else text)
    let mutable hash = Fnv1aOffsetBasis64
    for b in bytes do
        hash <- hash ^^^ uint64 b
        hash <- hash * Fnv1aPrime64
    hash

/// Sanitize an arbitrary string into a linker-safe ASCII identifier segment.
let sanitizeIdent (text: string) : string =
    if System.String.IsNullOrEmpty text then
        "sym"
    else
        let sb = StringBuilder(text.Length)
        let mutable prevUnderscore = false
        for ch in text do
            let isAlphaNum =
                (ch >= 'a' && ch <= 'z')
                || (ch >= 'A' && ch <= 'Z')
                || (ch >= '0' && ch <= '9')
            if isAlphaNum then
                sb.Append ch |> ignore
                prevUnderscore <- false
            elif not prevUnderscore && sb.Length > 0 then
                sb.Append '_' |> ignore
                prevUnderscore <- true
        let trimmed = sb.ToString().Trim('_')
        if trimmed.Length = 0 then
            "sym"
        elif trimmed.[0] >= '0' && trimmed.[0] <= '9' then
            "_" + trimmed
        else
            trimmed

/// Produce a deterministic, collision-resistant linker symbol name from a
/// category prefix and a qualified source/IR name.
let deterministicSymbol (prefix: string) (qualifiedName: string) : string =
    let pfx = sanitizeIdent prefix
    let body = sanitizeIdent qualifiedName
    let hash = fnv1a64 qualifiedName
    sprintf "%s_%s_%016x" pfx body hash
