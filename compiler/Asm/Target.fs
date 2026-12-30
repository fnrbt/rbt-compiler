/// Code-generation target selection.
///
/// Every encoder in Js.Asm keeps the x64 *semantics* of its name (see
/// docs/AARCH64-PORT.md) and chooses its *encoding* from `Target.current`.
/// The default is the architecture of the running process; RBT_TARGET_ARCH
/// (x64 | arm64) overrides it so encoder tests can run cross-target. Code that
/// is executed must match the process architecture.
module Js.Asm.Target

open System
#if !RBT
open System.Runtime.InteropServices
#endif

type Arch =
    | X64
    | Arm64

let private processArch =
#if RBT
#if RBT_ARM64
    Arm64
#else
    X64
#endif
#else
    match RuntimeInformation.ProcessArchitecture with
    | Architecture.X64 -> X64
    | Architecture.Arm64 -> Arm64
    | other -> failwithf "Unsupported process architecture %A (supported: x64, arm64)" other
#endif

#if !RBT
let private parseArch (s: string) =
    match s.Trim().ToLowerInvariant() with
    | "x64" | "x86-64" | "x86_64" | "amd64" -> Some X64
    | "arm64" | "aarch64" -> Some Arm64
    | _ -> None
#endif

/// The architecture of the running process.
let host = processArch

/// Set once before loading the backend in a compiler-only process. The
/// execution host, not this process, validates its instruction set.
let mutable private externalRuntime = false
let useExternalRuntime () = externalRuntime <- true
let hasExternalRuntime () = externalRuntime

/// The architecture code is encoded for. Mutable only so tests can encode
/// for the other target; never switch it while code is being emitted.
let mutable current =
#if RBT
    processArch
#else
    match Environment.GetEnvironmentVariable "RBT_TARGET_ARCH" with
    | null | "" -> processArch
    | s ->
        match parseArch s with
        | Some a -> a
        | None -> failwithf "RBT_TARGET_ARCH=%s: expected x64 or arm64" s
#endif

let inline isArm64 () = current = Arm64
let inline isX64 () = current = X64

/// Run `f` with `current` temporarily set to `arch` (tests only).
let withTarget (arch: Arch) (f: unit -> 'T) : 'T =
    let saved = current
    current <- arch
    try f () finally current <- saved

#if RBT
let isMacOS = false
let isLinux = false
#else
let isMacOS = RuntimeInformation.IsOSPlatform OSPlatform.OSX
let isLinux = RuntimeInformation.IsOSPlatform OSPlatform.Linux
#endif
