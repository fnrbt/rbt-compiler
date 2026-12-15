/// Crossings between JIT code and native (C ABI / .NET unmanaged) code.
///
/// JIT code uses x64 call semantics on every target (return address pushed on
/// the stack, SysV argument registers, result in RAX). On x64 that *is* the C
/// ABI, so both functions are the identity. On AArch64 the C ABI (AAPCS64)
/// returns through LR and keeps SP 16-aligned, so every crossing goes through
/// an adapter thunk. See docs/AARCH64-PORT.md, "Native boundary".
///
/// RULE: every native function address that JIT code calls must be passed
/// through `jitCallable`, and every JIT entry address that native/.NET code
/// calls (Marshal.GetDelegateForFunctionPointer, function-pointer callbacks)
/// through `nativeCallable`.
module Js.Asm.NativeAbi

open Js.Asm

/// The address JIT code may `call` to run native function `target`
/// (SysV-style args RDI,RSI,RDX,RCX,R8,R9 → x0..x5; result → RAX/XMM0).
/// TODO(runtime agent): AArch64 thunks.
let jitCallable (target: int64) : int64 =
    if Target.isArm64 () then failwith "NativeAbi.jitCallable: AArch64 thunk not implemented yet"
    else target

/// The address native/.NET code may call (as an ordinary C function) to enter
/// JIT code at `entry`. TODO(runtime agent): AArch64 adapters.
let nativeCallable (entry: int64) : int64 =
    if Target.isArm64 () then failwith "NativeAbi.nativeCallable: AArch64 adapter not implemented yet"
    else entry

let nativeCallablePtr (entry: nativeint) : nativeint = nativeint (nativeCallable (int64 entry))
let jitCallablePtr (target: nativeint) : nativeint = nativeint (jitCallable (int64 target))
