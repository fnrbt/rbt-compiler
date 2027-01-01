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

type Endianness =
    | LittleEndian
    | BigEndian

type Arch =
    | X64
    | Arm64
    | Ppc64BE
    | Ppc32BE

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

let parseArch (s: string) =
    match s.Trim().ToLowerInvariant() with
    | "x64" | "x86-64" | "x86_64" | "amd64" -> Some X64
    | "arm64" | "aarch64" -> Some Arm64
    | "ppc64" | "ppc64-be" | "ppc64be" | "powerpc64" -> Some Ppc64BE
    | "ppc32" | "ppc32-be" | "ppc32be" | "ppc" | "powerpc" -> Some Ppc32BE
    | _ -> None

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
        | None -> failwithf "RBT_TARGET_ARCH=%s: expected x64, arm64, ppc64, or ppc32" s
#endif

let inline isArm64 () = current = Arm64
let inline isX64 () = current = X64
let inline isPpc64 () = current = Ppc64BE
let inline isPpc32 () = current = Ppc32BE
let inline isPpc () = current = Ppc64BE || current = Ppc32BE
let inline is32Bit () = current = Ppc32BE

/// Byte order of `arch`.
let inline endiannessFor (arch: Arch) : Endianness =
    match arch with
    | Ppc64BE | Ppc32BE -> BigEndian
    | X64 | Arm64 -> LittleEndian

/// Byte order of `Target.current`.
let inline endianness () : Endianness = endiannessFor current
let inline isBigEndian () : bool = endianness () = BigEndian

/// Machine word / pointer size in bytes for `arch` (4 on 32-bit Ppc32BE, 8 on X64/Arm64/Ppc64BE).
let inline wordSizeFor (arch: Arch) : int =
    match arch with
    | Ppc32BE -> 4
    | X64 | Arm64 | Ppc64BE -> 8

/// Machine word / pointer size in bytes for `Target.current`.
let inline wordSize () : int = wordSizeFor current

/// Run `f` with `current` temporarily set to `arch` (tests only).
let withTarget (arch: Arch) (f: unit -> 'T) : 'T =
    let saved = current
    current <- arch
    try f () finally current <- saved

// ============================================================================
// x86_64 ISA Feature Flags (BMI1 / BMI2 / LZCNT) with Safe Baseline Fallback
// ============================================================================

let private parseFeatureEnv (name: string) (defaultVal: bool) : bool =
#if RBT
    ignore name
    defaultVal
#else
    match Environment.GetEnvironmentVariable name with
    | "0" | "false" | "FALSE" -> false
    | "1" | "true" | "TRUE" -> true
    | _ -> defaultVal
#endif

let mutable x64Bmi1Enabled : bool =
#if RBT
    false
#else
    parseFeatureEnv "RBT_X64_BMI1" (processArch = X64 && System.Runtime.Intrinsics.X86.Bmi1.IsSupported)
#endif

let mutable x64Bmi2Enabled : bool =
#if RBT
    false
#else
    parseFeatureEnv "RBT_X64_BMI2" (processArch = X64 && System.Runtime.Intrinsics.X86.Bmi2.IsSupported)
#endif

let mutable x64LzcntEnabled : bool =
#if RBT
    false
#else
    parseFeatureEnv "RBT_X64_LZCNT" (processArch = X64 && System.Runtime.Intrinsics.X86.Lzcnt.IsSupported)
#endif

/// Run `f` with x86_64 BMI1/BMI2 feature flags temporarily overridden (tests/benchmarks).
let withX64Bmi (bmi1: bool) (bmi2: bool) (f: unit -> 'T) : 'T =
    let s1 = x64Bmi1Enabled
    let s2 = x64Bmi2Enabled
    x64Bmi1Enabled <- bmi1
    x64Bmi2Enabled <- bmi2
    try f () finally
        x64Bmi1Enabled <- s1
        x64Bmi2Enabled <- s2

#if RBT
let isMacOS = false
let isLinux = false
#else
let isMacOS = RuntimeInformation.IsOSPlatform OSPlatform.OSX
let isLinux = RuntimeInformation.IsOSPlatform OSPlatform.Linux
#endif
