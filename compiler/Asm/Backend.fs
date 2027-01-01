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

#if RBT
let private x64Backend = MasmBackend(Masm.forTarget Target.X64)
let private arm64Backend = MasmBackend(Masm.forTarget Target.Arm64)
let private ppc64beBackend = MasmBackend(Masm.forTarget Target.Ppc64BE)
let private ppc32beBackend = MasmBackend(Masm.forTarget Target.Ppc32BE)

let forTarget (arch: Target.Arch) : IBackend =
    match arch with
    | Target.X64 -> x64Backend :> IBackend
    | Target.Arm64 -> arm64Backend :> IBackend
    | Target.Ppc64BE -> ppc64beBackend :> IBackend
    | Target.Ppc32BE -> ppc32beBackend :> IBackend
#else
let private backends = System.Collections.Concurrent.ConcurrentDictionary<Target.Arch, MasmBackend>()

let forTarget (arch: Target.Arch) : IBackend =
    backends.GetOrAdd(arch, fun a -> MasmBackend(Masm.forTarget a)) :> IBackend
#endif

/// The backend of `Target.current`.
let current () : IBackend = forTarget Target.current

/// The IMasm behind a backend handle (the current target's for foreign implementations).
let masmOf (backend: IBackend) : IMasm =
#if RBT
    match backend.Name with
    | "x64" -> X64Masm.instance
    | "arm64" -> Arm64Masm.instance
    | "ppc64-be" -> PpcCodeGen.ppc64Instance
    | "ppc32-be" -> PpcCodeGen.ppc32Instance
    | _ -> Masm.current ()
#else
    match backend with
    | :? MasmBackend as b -> b.Masm
    | _ -> Masm.current ()
#endif

/// OBSOLETE alias kept so existing construction sites compile: it is the
/// CURRENT target's backend, whatever the name says. Use `Backend.current ()`.
[<System.Obsolete("X64Backend is the current target's backend; use Backend.current ()")>]
type X64Backend() =
    inherit MasmBackend(Masm.current ())
