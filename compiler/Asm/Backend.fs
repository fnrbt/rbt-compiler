/// The structured-assembly backend handle (`IBackend`), now target-driven:
/// one implementation over the current target's IMasm. StructuredAsm encodes
/// branches, jumps, calls and patch sites through `MasmBackend.Masm`.
/// See docs/BACKENDS.md.
module Js.Asm.Backend

open Js.Asm.BackendInterface

/// The backend for one target: a thin handle on its IMasm.
type MasmBackend(masm: IMasm) =
    member _.Masm = masm
    interface IBackend with
        member _.Name = masm.Name

let private backends = System.Collections.Concurrent.ConcurrentDictionary<Target.Arch, MasmBackend>()

let forTarget (arch: Target.Arch) : IBackend =
    backends.GetOrAdd(arch, fun a -> MasmBackend(Masm.forTarget a)) :> IBackend

/// The backend of `Target.current`.
let current () : IBackend = forTarget Target.current

/// The IMasm behind a backend handle (the current target's for foreign implementations).
let masmOf (backend: IBackend) : IMasm =
    match backend with
    | :? MasmBackend as b -> b.Masm
    | _ -> Masm.current ()

/// OBSOLETE alias kept so existing construction sites compile: it is the
/// CURRENT target's backend, whatever the name says. Use `Backend.current ()`.
[<System.Obsolete("X64Backend is the current target's backend; use Backend.current ()")>]
type X64Backend() =
    inherit MasmBackend(Masm.current ())
