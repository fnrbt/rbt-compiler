/// Runtime support for symmetric continuation tiering (Wave 31B):
/// - GC-safe float64 boxing directly in a RuntimeContext nursery (invoking GC trampoline if full)
/// - Lazy JIT compilation of `CpsFunDef` residuals via the full syntactic CPS -> Linearity -> LowIR -> LowCodeGen pipeline
/// - Scoped host installation helper `withJitResidualCompiler`
module Js.Runtime.TierTransferRuntime

#nowarn "9"

open System
open System.Runtime.InteropServices
open Js.IR
open Js.IR.Types
open Js.IR.CpsConvert
open Js.IR.JitConvention

[<UnmanagedFunctionPointer(CallingConvention.Cdecl)>]
type private GcTrampolineDelegate = delegate of int64 * int64 -> int64

/// Allocate and initialize a 16-byte `HeapNumber` in `ctxAddr`'s nursery (header `0x4200u`,
/// float64 bits at offset +4, slack at +12), invoking `gcTrampolineAddr` if the nursery is full.
/// Returns the 32-bit heap reference relative to `Context.HeapBase`.
let boxFloat64InContext (ctxAddr: int64) (gcTrampolineAddr: int64) (rawBits: int64) : int64 =
    let mutable allocPtr = Marshal.ReadInt64(nativeint (ctxAddr + int64 Context.AllocPtr))
    let mutable allocEnd = Marshal.ReadInt64(nativeint (ctxAddr + int64 Context.AllocEnd))
    if allocPtr + int64 HeapNumber.size > allocEnd then
        if gcTrampolineAddr = 0L then
            failwith "TierTransferRuntime.boxFloat64InContext: nursery full and no GC trampoline provided"
        let del = Marshal.GetDelegateForFunctionPointer<GcTrampolineDelegate>(nativeint gcTrampolineAddr)
        ignore (del.Invoke(0L, 0L))
        allocPtr <- Marshal.ReadInt64(nativeint (ctxAddr + int64 Context.AllocPtr))
        allocEnd <- Marshal.ReadInt64(nativeint (ctxAddr + int64 Context.AllocEnd))
        if allocPtr + int64 HeapNumber.size > allocEnd then
            failwithf "TierTransferRuntime.boxFloat64InContext: out of nursery space after GC (%d + %d > %d)"
                allocPtr HeapNumber.size allocEnd
    let heapBase = Marshal.ReadInt64(nativeint (ctxAddr + int64 Context.HeapBase))
    Marshal.WriteInt32(nativeint allocPtr, 0x4200)
    Marshal.WriteInt64(nativeint (allocPtr + int64 HeapNumber.bitsSlot), rawBits)
    Marshal.WriteInt32(nativeint (allocPtr + 12L), 0)
    Marshal.WriteInt64(nativeint (ctxAddr + int64 Context.AllocPtr), allocPtr + int64 HeapNumber.size)
    allocPtr - heapBase

/// Lazily compile a residual `CpsFunDef` into executable code in `jit` and return its entry address.
let compileResidualInJit
    (jit: Js.Asm.Jit.JitCompiler)
    (builtins: BuiltinRegistry)
    (jsCallConvention: bool)
    (optOpts: CpsOptimize.OptimizeOptions)
    (funDef: CpsFunDef)
    : int64 =
    let cpsProg : CpsProgram =
        { Functions = [ funDef ]
          Main = CpsHalt(CpsConst 0L) }
    let optProg, _ = CpsOptimize.optimizeProgramWithOptions optOpts cpsProg
    let linProg = Linearity.linearizeProgram optProg
    let lowProg = LowerToLowIR.lowerProgram linProg jsCallConvention false
    let entryLabel = Ident.toLabel funDef.Name
    let code, sites, labels =
        LowCodeGen.compileFunctionsToBytesWithSitesWithConv
            (Js.Asm.Backend.current ())
            builtins
            lowProg
            jsCallConvention
            entryLabel
    let baseAddr = jit.WriteCodeWithSites(code, sites)
    let entryOffset =
        match Map.tryFind entryLabel labels with
        | Some off -> off
        | None -> failwithf "TierTransferRuntime.compileResidualInJit: missing entry label '%s'" entryLabel
    int64 (baseAddr + nativeint entryOffset)

/// Run `action` with `TierTransferCore.defaultResidualCompiler` (and optional `defaultFloatBoxer`
/// and `defaultHeapBaseProvider`) bound to `jit`, restoring previous hooks in a `finally` block.
let withJitResidualCompiler
    (jit: Js.Asm.Jit.JitCompiler)
    (builtins: BuiltinRegistry)
    (jsCallConvention: bool)
    (optOpts: CpsOptimize.OptimizeOptions)
    (floatBoxerOpt: (int64 -> int64) option)
    (action: unit -> 'T)
    : 'T =
    let savedCompiler = TierTransferCore.defaultResidualCompiler
    let savedBoxer = TierTransferCore.defaultFloatBoxer
    TierTransferCore.defaultResidualCompiler <- Some (compileResidualInJit jit builtins jsCallConvention optOpts)
    match floatBoxerOpt with
    | Some boxer -> TierTransferCore.defaultFloatBoxer <- Some boxer
    | None -> ()
    try action ()
    finally
        TierTransferCore.defaultResidualCompiler <- savedCompiler
        TierTransferCore.defaultFloatBoxer <- savedBoxer

/// Variant of `withJitResidualCompiler` that also installs `TierTransferCore.defaultHeapBaseProvider`
/// for `UnboxJsInt` / `UnboxJsFloat64` packet adjustments.
let withJitResidualCompilerAndHeap
    (jit: Js.Asm.Jit.JitCompiler)
    (builtins: BuiltinRegistry)
    (jsCallConvention: bool)
    (optOpts: CpsOptimize.OptimizeOptions)
    (floatBoxerOpt: (int64 -> int64) option)
    (heapBaseProvider: unit -> int64)
    (action: unit -> 'T)
    : 'T =
    let savedHeap = TierTransferCore.defaultHeapBaseProvider
    TierTransferCore.defaultHeapBaseProvider <- Some heapBaseProvider
    try withJitResidualCompiler jit builtins jsCallConvention optOpts floatBoxerOpt action
    finally TierTransferCore.defaultHeapBaseProvider <- savedHeap
