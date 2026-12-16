/// The F# pack's runtime builtins for hosts without the JS engine (native JIT and AOT): the subset
/// of js/FSharpRuntime/FSharpRuntimeBuiltins.fs that does not need the JS runtime, as
/// NativeBuiltins packs. The bodies are the same QuoteLang over the heap primitives in compiler/;
/// where the JS one throws a JS error, this one calls the heap-exhausted handler.
///
/// `register ()` installs the F# language pack's runtime packs (and the generic heap pack they
/// build on) with NativeBuiltins; a host then compiles them with NativeBuiltins.compileJit (JIT)
/// or NativeBuiltins.compileAot (AOT module).
module Js.FSharpBackend.NativeRuntime

open Js.QuoteLang.QuoteLang
open Js.Runtime

/// F# arrays are the backend's storage blocks (docs/HEAP-LAYOUTS.md, TypedPtr.Offsets): an array
/// of references is a slots block, an array of raw 32-bit scalars a bytes block of 4-byte
/// elements, a byte[] a bytes block of bytes. The front end passes the length Smi-encoded
/// (arr_alloc's ABI) after checking it against the largest length it allows.
let arrayPack : NativeBuiltins.Pack =
    { Name = "fsharp-arrays"
      Define = fun batch ->
        NativeBuiltins.define batch "fsharp_array_alloc_root" <@ fun (len: Val) ->
            heap_slots_alloc (int64 (decodeSmi len))
        @>
        NativeBuiltins.define batch "fsharp_array_alloc_raw" <@ fun (len: Val) ->
            heap_bytes_alloc (int64 (decodeSmi len)) 4L
        @>
        NativeBuiltins.define batch "fsharp_byte_array_alloc" <@ fun (len: Val) ->
            heap_bytes_alloc (int64 (decodeSmi len)) 1L
        @> }

/// Every pack of the F# runtime, the generic ones they use first.
let packs : NativeBuiltins.Pack list = [ NativeBuiltins.heapPack; arrayPack ]

/// Install the F# runtime packs with NativeBuiltins (idempotent). Hosts that compile F# programs
/// natively (test-native, rbtc) call this once, next to installing the F# language pack.
let register () =
    for p in packs do
        NativeBuiltins.install p
