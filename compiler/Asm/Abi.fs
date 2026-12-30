/// Per-target register file and native calling convention.
///
/// The abstract registers of `Machine.Reg` have no roles; this module gives
/// them roles for the current target. JIT-internal roles (allocation pointer,
/// heap base, ...) are chosen by the JIT convention (compiler/CodeGen/
/// JitConvention.fs) from the abstract file and are the same on every target;
/// the *native* roles below differ.
///
/// Native calls: JIT code calls C / .NET-unmanaged functions directly with
/// `Masm.callReg` (no thunks). Arguments go in `Abi.arg i`, the result comes
/// back in `Abi.ret` / `Abi.fret`. The stack pointer is `stackAlign`-aligned at
/// every call (on AArch64 it is always aligned, see `pushSize`). Native code
/// enters JIT entry stubs the same way, so entry stubs save `calleeSaved`
/// registers they clobber (via `Masm.push`) and return with `Masm.ret`.
module Js.Asm.Abi

open Js.Asm.Machine

type TargetAbi =
    { Name: string
      /// Abstract register number -> physical register number.
      Physical: int[]
      /// Abstract FP register number -> physical FP/vector register number.
      FPhysical: int[]
      /// Integer argument registers of the native calling convention, in order.
      Args: Reg list
      /// Integer return register (second word of a two-word result: `Ret2`).
      Ret: Reg
      Ret2: Reg
      /// FP argument / return registers.
      FArgs: FReg list
      FRet: FReg
      /// Abstract registers a native callee preserves.
      CalleeSaved: Reg list
      /// Abstract registers a native callee may clobber.
      CallerSaved: Reg list
      /// Stack alignment required at native calls.
      StackAlign: int
      /// Granule of every stack-pointer adjustment: 8 on x64, 16 on AArch64
      /// (AArch64 faults on SP-based access when SP is not 16-aligned).
      StackGranule: int
      /// Bytes pushed by a call instruction (the return address): 8 on x64
      /// (on the stack), 0 on AArch64 (in the link register).
      CallPushBytes: int
      /// Bytes the caller must reserve above the return address for the callee
      /// (Win64 "shadow space": 32; 0 elsewhere). Allocate it with the call's
      /// alignment padding, below any stack arguments.
      ShadowSpace: int }

/// x64 SysV. Abstract numbering equals x64 numbering (R0=RAX ... R15).
let x64 =
    { Name = "x64-sysv"
      Physical = Array.init 16 id
      FPhysical = Array.init 16 id
      Args = [ Reg.R7; Reg.R6; Reg.R2; Reg.R1; Reg.R8; Reg.R9 ]   // rdi rsi rdx rcx r8 r9
      Ret = Reg.R0                                                 // rax
      Ret2 = Reg.R2                                                // rdx
      FArgs = [ FReg.F0; FReg.F1; FReg.F2; FReg.F3; FReg.F4; FReg.F5; FReg.F6; FReg.F7 ]
      FRet = FReg.F0
      CalleeSaved = [ Reg.R3; Reg.FP; Reg.R12; Reg.R13; Reg.R14; Reg.R15 ]
      CallerSaved = [ Reg.R0; Reg.R1; Reg.R2; Reg.R6; Reg.R7; Reg.R8; Reg.R9; Reg.R10; Reg.R11 ]
      StackAlign = 16
      StackGranule = 8
      CallPushBytes = 8
      ShadowSpace = 0 }

/// x64 Windows (Microsoft x64). Args rcx rdx r8 r9; rsi/rdi are callee-saved
/// (so the abstract saved sets differ from SysV: code must take them from
/// `Abi.calleeSaved ()` / `Abi.callerSaved ()`, never assume). XMM6-15 are
/// callee-saved too: JIT code that calls native code with live F6..F15 must
/// treat them as preserved; entry stubs that clobber them must save them.
let x64Win =
    { x64 with
        Name = "x64-win64"
        Args = [ Reg.R1; Reg.R2; Reg.R8; Reg.R9 ]                 // rcx rdx r8 r9
        Ret2 = Reg.R2
        FArgs = [ FReg.F0; FReg.F1; FReg.F2; FReg.F3 ]
        CalleeSaved = [ Reg.R3; Reg.FP; Reg.R6; Reg.R7; Reg.R12; Reg.R13; Reg.R14; Reg.R15 ]
        CallerSaved = [ Reg.R0; Reg.R1; Reg.R2; Reg.R8; Reg.R9; Reg.R10; Reg.R11 ]
        ShadowSpace = 32 }

/// AArch64 AAPCS64 (Linux and Apple; Apple differences don't affect us: we
/// never pass variadic or small stack arguments).
/// Abstract -> physical: R0→x8 R1→x3 R2→x2 R3→x19 SP→sp FP→x29 R6→x1 R7→x0
///                      R8→x4 R9→x5 R10→x9 R11→x10 R12→x20 R13→x21 R14→x22 R15→x23
/// Caller-saved abstract registers map to caller-saved physical registers and
/// callee-saved to callee-saved, so the same abstract sets hold on both targets.
/// Reserved for backend sequences (never abstract): x16, x17 (IP0/IP1), x14,
/// x15; v16, v17. x18 (platform register) is never touched. x30 = LR.
let arm64 =
    { Name = "aarch64-aapcs64"
      Physical = Arm64Asm.Regs.abstractMap
      FPhysical = Array.init 16 id
      Args = [ Reg.R7; Reg.R6; Reg.R2; Reg.R1; Reg.R8; Reg.R9 ]   // x0 x1 x2 x3 x4 x5
      Ret = Reg.R7                                                 // x0  (== Args.[0]!)
      Ret2 = Reg.R6                                                // x1
      FArgs = [ FReg.F0; FReg.F1; FReg.F2; FReg.F3; FReg.F4; FReg.F5; FReg.F6; FReg.F7 ]
      FRet = FReg.F0
      CalleeSaved = [ Reg.R3; Reg.FP; Reg.R12; Reg.R13; Reg.R14; Reg.R15 ]
      CallerSaved = [ Reg.R0; Reg.R1; Reg.R2; Reg.R6; Reg.R7; Reg.R8; Reg.R9; Reg.R10; Reg.R11 ]
      StackAlign = 16
      StackGranule = 16
      CallPushBytes = 0
      ShadowSpace = 0 }

let forTarget (arch: Target.Arch) =
    match arch with
#if RBT
    | Target.X64 -> x64
#else
    | Target.X64 -> if System.OperatingSystem.IsWindows() then x64Win else x64
#endif
    | Target.Arm64 -> arm64

let current () = forTarget Target.current

/// Native integer argument register `i` (0-based; at most 4 are portable:
/// Win64 has 4 argument registers).
let arg (i: int) = (current ()).Args.[i]
/// Native integer return register. NOTE: equals `arg 0` on AArch64.
let ret () = (current ()).Ret
let ret2 () = (current ()).Ret2
let farg (i: int) = (current ()).FArgs.[i]
let fret () = (current ()).FRet
let calleeSaved () = (current ()).CalleeSaved
let callerSaved () = (current ()).CallerSaved
let physical (r: Reg) = (current ()).Physical.[int r]
/// Win64 shadow space the caller reserves at every native call (else 0).
let shadowSpace () = (current ()).ShadowSpace

/// Stack bytes occupied by `Masm.push` of `n` registers: 8n on x64, 8n
/// rounded up to 16 on AArch64 (the padding sits ABOVE the pushed registers,
/// so pushed register k is at [SP + 8k] on both targets — see `Masm.push`).
let pushSize (n: int) =
    let g = (current ()).StackGranule
    let raw = n * 8
    (raw + g - 1) / g * g

/// Round a stack adjustment up to the target's granule.
let roundStack (bytes: int) =
    let g = (current ()).StackGranule
    (bytes + g - 1) / g * g

/// Padding to add below `depthBytes` of pushed data so SP is aligned for a
/// native call (x64 tracks depth explicitly; on AArch64 SP is always aligned).
let callAlignPad (depthBytes: int) =
    let a = (current ()).StackAlign
    ((a - depthBytes % a) % a)
