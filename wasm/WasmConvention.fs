/// The wasm JIT register and frame convention, stated once.
///
/// Every role below is an abstract `Machine.Reg` / `FReg`; the same roles hold
/// on every target. Roles were chosen from the `Abi` caller-/callee-saved sets
/// so that a native call (bridges, tier hook, host imports) preserves exactly
/// what the convention says it preserves:
///   * callee-saved (survive native calls and JIT calls): the instance and the
///     two linear-memory cache registers;
///   * caller-saved (clobbered by any call): the result/scratch registers, the
///     virtual-operand pools.
///
/// Native roles (argument i, return value) are never taken from here; they
/// come from `Abi` (on AArch64 `Abi.ret ()` is `Abi.arg 0`).
module WasmEngine.WasmConvention

open Js.Asm
open Js.Asm.Machine
open Js.Asm.BackendInterface

// ============================================================================
// Register roles of baseline bodies (JIT-internal)
// ============================================================================

/// The instance (the CPS tier's runtime context). Callee-saved.
let instance = Reg.R3
/// Cached linear-memory base and length (bodies with private memory). Callee-saved;
/// a body that uses them saves and restores the caller's values in its frame.
let memBase = Reg.R12
let memLen = Reg.R13
/// JIT-internal result register of every wasm entry (baseline, CPS, adapters).
let result = Reg.R0
/// Scratch registers (caller-saved, never hold a virtual operand).
let scratch1 = Reg.R1
let scratch2 = Reg.R2
let scratch3 = Reg.R10
let scratch4 = Reg.R11
/// Float scratch (never hold a virtual operand).
let fscratch0 = FReg.F0
let fscratch1 = FReg.F1

/// Virtual operand-stack caches (caller-saved: flushed before any call).
let gpPool = [| Reg.R8; Reg.R9; Reg.R6; Reg.R7 |]
let fpPool = [| FReg.F2; FReg.F3; FReg.F4; FReg.F5; FReg.F6; FReg.F7 |]

do
    // Scratch registers are clobbered freely, so a native callee may clobber
    // them too. The pools are flushed before every call; where the native ABI
    // makes a pool register callee-saved (rsi/rdi on Win64), native entries
    // save it (`nativeEntrySaved`).
    let callerSaved = Abi.callerSaved ()
    for r in [ result; scratch1; scratch2; scratch3; scratch4 ] do
        if not (List.contains r callerSaved) then failwithf "wasm convention: %A must be caller-saved" r
    let calleeSaved = Abi.calleeSaved ()
    for r in [ instance; memBase; memLen ] do
        if not (List.contains r calleeSaved) then failwithf "wasm convention: %A must be callee-saved" r

/// Callee-saved registers (of the native ABI) a native -> JIT entry must save
/// because wasm JIT code may clobber them: every callee-saved register except
/// FP (saved by `enterFrame`).
let nativeEntrySaved () = Abi.calleeSaved () |> List.filter (fun r -> r <> Reg.FP)

// ============================================================================
// Checked internal call frame
// ============================================================================

/// Displacement (from FP after `enterFrame`) of the i-th word the caller
/// reserved before the call: slot 0 = target, 1 = instance, 2 = logical depth,
/// 3 + i = argument i.
let callerSlot (index: int) = 16 + 8 * index
let targetSlot = callerSlot 0
let instanceSlot = callerSlot 1
let depthSlot = callerSlot 2
let argSlot (index: int) = callerSlot (3 + index)
/// Words of the call header above the arguments.
let headerWords = 3

/// Before `enterFrame` (at the first instruction of a callee): displacement
/// from SP of the caller's slot `index` (the return address occupies
/// `CallPushBytes` on x64 and nothing on AArch64).
let entrySpSlot (index: int) = (Abi.current ()).CallPushBytes + 8 * index

/// Stack bytes a caller reserves for `words` outgoing call words.
let outgoingBytes (words: int) = Abi.roundStack (8 * words)

// ============================================================================
// Native calls
// ============================================================================

/// Call the native function whose address is in `target` (not an argument
/// register) with SP aligned per `Abi` (`Masm.alignSp`) and the Win64 shadow
/// space reserved. `spSave` must be a callee-saved register not otherwise
/// live; SP is restored from it afterwards. The result is in `Abi.ret ()`.
let nativeCall (target: Reg) (spSave: Reg) : byte[] =
    let shadow = Abi.shadowSpace ()
    Array.concat [
        Masm.mov W64 spSave Reg.SP
        Masm.alignSp ()
        (if shadow > 0 then Masm.adjustSp -shadow else [||])
        Masm.callReg target
        Masm.mov W64 Reg.SP spSave ]

/// Native call from a frame whose SP is `FP - spBelowFp` before and after
/// the call: SP is recomputed from FP (through `scratch4`, dead after a
/// native call), so no callee-saved register is needed.
let nativeCallInFrame (target: Reg) (spBelowFp: int) : byte[] =
    let shadow = Abi.shadowSpace ()
    Array.concat [
        Masm.alignSp ()
        (if shadow > 0 then Masm.adjustSp -shadow else [||])
        Masm.callReg target
        Masm.lea scratch4 (Mem.at Reg.FP -spBelowFp)
        Masm.mov W64 Reg.SP scratch4 ]

/// Move a 64-bit value into native argument register `i` (no-op when equal).
let moveToArg (i: int) (src: Reg) : byte[] =
    let dst = Abi.arg i
    if dst = src then [||] else Masm.mov W64 dst src

/// The native result into the JIT result register.
let nativeResultToResult () : byte[] =
    let r = Abi.ret ()
    if r = result then [||] else Masm.mov W64 result r
