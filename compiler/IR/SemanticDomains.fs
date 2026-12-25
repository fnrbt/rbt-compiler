/// Shared semantic-domain metadata used by HighLang, builtin classification,
/// and lower-IR validation.
module Js.IR.SemanticDomains

/// Coarse source/runtime semantics attached to IR operations.
/// This is intentionally separate from physical representation: an F# aggregate
/// may still use the same compact allocation machinery as JS objects/arrays, but
/// its optimizer-visible semantics must remain F#.
type SemanticDomain =
    | SourceNeutralSemantics
    | FSharpSemantics
    | JavaScriptSemantics
    | WasmSemantics
    | DinahSemantics
    | SharedAbiSemantics
    | RuntimeSemantics
    | MachineSemantics
    | UnknownSemantics

type SemanticBuiltinRef = {
    Domain: SemanticDomain
    Name: string
}

let semanticBuiltinRef domain name = {
    Domain = domain
    Name = name
}

let semanticDomainName = function
    | SourceNeutralSemantics -> "source-neutral"
    | FSharpSemantics -> "fsharp"
    | JavaScriptSemantics -> "javascript"
    | WasmSemantics -> "wasm"
    | DinahSemantics -> "dinah"
    | SharedAbiSemantics -> "shared-abi"
    | RuntimeSemantics -> "runtime"
    | MachineSemantics -> "machine"
    | UnknownSemantics -> "unknown"

let semanticDomainMismatchErrors
    (classify: string -> SemanticDomain)
    (context: string)
    (legacyBuiltinLabel: string option)
    (legacyBuiltinName: 'T -> string option)
    (semanticBuiltin: 'T -> SemanticBuiltinRef option)
    (node: 'T)
    =
    [
        match legacyBuiltinLabel, legacyBuiltinName node with
        | Some label, Some name ->
            sprintf "%s: legacy %s builtin '%s' has no explicit semantic domain" context label name
        | _ ->
            ()

        match semanticBuiltin node with
        | Some builtin ->
            let classifiedDomain = classify builtin.Name
            if classifiedDomain <> UnknownSemantics && classifiedDomain <> builtin.Domain then
                sprintf
                    "%s: builtin '%s' has explicit %s semantics but is classified as %s"
                    context
                    builtin.Name
                    (semanticDomainName builtin.Domain)
                    (semanticDomainName classifiedDomain)
        | None ->
            ()
    ]
