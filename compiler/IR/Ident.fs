/// Namespaced identifiers: (name, namespace)
/// Namespace 0 = source (user JS), namespace 1+ = compiler-generated.
/// Makes collision between user names and compiler temporaries structurally impossible.
module Js.IR.Ident

type Ident = string * int

[<Literal>]
let Source = 0
[<Literal>]
let Gen = 1

let src (name: string) : Ident = (name, Source)
let gen (name: string) : Ident = (name, Gen)
let name ((n, _): Ident) : string = n
let ns ((_, ns): Ident) : int = ns
let isSource ((_, ns): Ident) : bool = ns = Source
let isGen ((_, ns): Ident) : bool = ns <> Source
let toLabel ((n, ns): Ident) : string =
    if ns = Source then n else sprintf "%s$%d" n ns
