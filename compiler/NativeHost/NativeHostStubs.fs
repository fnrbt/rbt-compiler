/// Machine-code stubs of the native-host runtime, written once in the target-neutral macro
/// assembler and emitted either into a JIT region (absolute addresses) or as a relocatable AOT
/// module (symbols).
///
///   rt_proc_entry   first code of a fresh stack entered by process_switch: [SP] = R15 value,
///                   R3 = absolute address of a closure of the new heap (taking unit). Calls the
///                   closure through the function table; a closure that returns traps (a process
///                   ends by switching away, never by returning).
///   rt_gc           the collector entry the compiled code calls when its semispace is full
///                   (AotCompileOptions.GcTrampolineSymbol): native ABI, arg 0 = the frame
///                   pointer, arg 1 = SP. Calls `rt_gc_collect` with the internal convention.
///   rt_closure_entry  native ABI door into an F# closure (see closureEntry).
///   rt_kernel_start the image entry the UEFI stub calls (see kernelStart).
///   rt_oom          the heap-exhausted entry (AotCompileOptions.HeapExhaustedSymbol): the two
///                   words the compiled code pushed are the reason and an auxiliary word; they are
///                   recorded in the native host block (OomReason/OomAux) and the stub traps.
module Js.NativeHostBackend.Stubs

open Js.IR
open Js.IR.JitConvention
open Js.Runtime.NativeHostLayout
open Js.Asm
open Js.Asm.Machine
open Js.Asm.StructuredAsm
open Js.Asm.BackendInterface
module Mc = Js.IR.HeapCodegen.Mc

/// How a stub reaches something outside itself.
type Target =
    | Absolute of int64
    | Symbol of string

let private loadAddress (reg: Reg) (target: Target) =
    match target with
    | Absolute addr -> MovAddrSlot(reg, addr)
    | Symbol sym -> MovSymAddr(reg, sym)

let private callTarget (target: Target) =
    match target with
    | Absolute addr -> CallAddr addr
    | Symbol sym -> CallExternalSym sym

/// Trap code of a closure that returned into rt_proc_entry, and of rt_oom.
[<Literal>]
let ProcReturnedTrap = 0x50

[<Literal>]
let HeapExhaustedTrap = 0x51

let procEntry (funcTable: Target) : S =
    seqList [
        Instr(Mc.pop [ Reg.R15 ])
        // R1 := the closure's reference, R0 := its function's code address.
        Instr(Mc.mov Reg.R1 Reg.R3)
        Instr(Mc.sub Reg.R1 heapBase)
        Instr(Mc.ld32 Reg.R0 Reg.R3 (int Js.IR.LowerToLowIR.ClosureLayout.FuncIdxOffset))
        Instr(Mc.andImm Reg.R0 ~~~7)
        loadAddress Reg.R2 funcTable
        Instr(Mc.add Reg.R0 Reg.R2)
        Instr(Mc.ld64 Reg.R0 Reg.R0 0)
        // Internal convention: slot 0 = the closure, slot 1 = unit.
        Instr(Masm.alignSp ())
        Instr(Masm.adjustSp -16)
        Instr(Mc.st64 Reg.SP 0 Reg.R1)
        Instr(Mc.st64Imm Reg.SP 8 0L)
        Instr(Masm.callReg Reg.R0)
        Instr(Masm.trap ProcReturnedTrap) ]

/// Offsets in a closure entry record (outside any heap; written by the host).
module ClosureRecord =
    /// RuntimeContext address of the heap the closure lives in.
    let Context = 0
    /// Index of the closure in that heap's strong root table (it moves; the table follows it).
    let RootIndex = 8
    let Size = 16

/// rt_closure_entry: native ABI, arg 0 = a closure entry record, arg 1 / arg 2 = the closure's
/// arguments. Saves the native callee-saved registers, enters the record's heap (R14, R12),
/// calls the closure with (arg 1, arg 2) by the internal convention, writes the allocation
/// pointer back, restores and returns the closure's result in the native return register.
let closureEntry (funcTable: Target) : S =
    let saved = Abi.calleeSaved () |> List.filter (fun r -> r <> Reg.FP)
    // The previous Context.EntryRBP, in the word below the saved registers.
    let oldEntry = -(Abi.pushSize saved.Length) - 8
    let caught = "rt_closure_entry_caught"
    let out = "rt_closure_entry_out"
    let chain = Context.ExceptionHandlerChain
    let body =
      seqList [
        Instr(Masm.enterFrame ())
        Instr(Mc.push saved)
        Instr(Masm.adjustSp -8)
        Instr(Masm.alignSp ())
        // The arguments live in saved registers while the frame is built.
        Instr(Mc.mov Reg.R3 (Abi.arg 0))
        Instr(Mc.mov Reg.R13 (Abi.arg 1))
        Instr(Mc.mov Reg.R15 (Abi.arg 2))
        Instr(Mc.ld64 Reg.R2 Reg.R3 ClosureRecord.Context)
        Instr(Masm.lea heapBase (Mem.at Reg.R2 Js.IR.RuntimeContextLayout.ContextSize))
        Instr(Mc.ld64 allocPtr Reg.R2 Context.AllocPtr)
        Instr(Mc.zero Reg.R0)
        Context.storeField NativeHost.EntryThrew Reg.R0
        // Outermost entry of this heap: EntryRBP := this frame when it is 0 (put back on exit).
        Context.loadField Reg.R0 Context.EntryRBP
        Instr(Mc.st64 Reg.FP oldEntry Reg.R0)
        Instr(Mc.select (CZero Reg.R0) Reg.R0 Reg.FP Reg.R0)
        Context.storeField Context.EntryRBP Reg.R0
        // A catch frame: an exception the closure does not catch ends here, not in the frame of
        // whatever native code is below us.
        Instr(Masm.adjustSp (CatchFrame.size () - 32))
        Instr(CatchFrame.reserveBytes ())
        Context.loadField Reg.R2 chain
        CatchFrame.storeAtStackTop CatchFrame.prevSlot Reg.R2
        LeaLabel(Reg.R1, caught)
        CatchFrame.storeAtStackTop CatchFrame.handlerSlot Reg.R1
        CatchFrame.storeAtStackTop CatchFrame.savedFramePtrSlot Reg.FP
        Instr(Mc.mov Reg.R2 Reg.SP)
        Context.storeField chain Reg.R2
        // Argument slots (closure, a, b) and the call through the function table.
        Instr(Masm.adjustSp -32)
        Instr(Mc.st64 Reg.SP 8 Reg.R13)
        Instr(Mc.st64 Reg.SP 16 Reg.R15)
        Instr(Mc.ld64 Reg.R0 Reg.R3 ClosureRecord.RootIndex)
        Instr(Mc.ld64 Reg.R2 heapBase (NativeHost.fromHeapBase NativeHost.RootBase))
        Instr(Mc.ld64x Reg.R0 Reg.R2 Reg.R0 8 0)
        Instr(Masm.mov W32 Reg.R0 Reg.R0)
        Instr(Mc.st64 Reg.SP 0 Reg.R0)
        Instr(Mc.add Reg.R0 heapBase)
        Instr(Mc.ld32 Reg.R0 Reg.R0 (int Js.IR.LowerToLowIR.ClosureLayout.FuncIdxOffset))
        Instr(Mc.andImm Reg.R0 ~~~7)
        loadAddress Reg.R2 funcTable
        Instr(Mc.add Reg.R0 Reg.R2)
        Instr(Mc.ld64 Reg.R0 Reg.R0 0)
        Instr(Masm.callReg Reg.R0)
        Instr(Masm.adjustSp 32)
        // Unlink the catch frame (SP is at it).
        CatchFrame.loadFrom Reg.R2 Reg.SP CatchFrame.prevSlot
        Context.storeField chain Reg.R2
        Goto out ]
    LabelBlock [
            ("rt_closure_entry_main", body)
            (caught, seqList [
                // Unwound here: FP is ours again, the chain is already unlinked; the exception
                // stays in Context.ExceptionValue.
                Instr(Masm.movImm W64 Reg.R0 1L)
                Context.storeField NativeHost.EntryThrew Reg.R0
                Instr(Mc.zero result)
                Goto out ])
            (out, seqList [
                Context.syncAllocPtr ()
                Instr(Mc.ld64 Reg.R1 Reg.FP oldEntry)
                Context.storeField Context.EntryRBP Reg.R1
                Instr(Mc.mov (Abi.ret ()) result)
                Instr(Masm.lea Reg.SP (Mem.at Reg.FP (-(Abi.pushSize saved.Length))))
                Instr(Mc.pop saved)
                Instr(Masm.leaveFrame ())
                Ret ]) ]

let gcGlue (collector: Target) : S =
    seqList [
        Instr(Masm.enterFrame ())
        Instr(Masm.alignSp ())
        Instr(Masm.adjustSp -16)
        Instr(Mc.st64 Reg.SP 0 (Abi.arg 0))
        Instr(Mc.st64 Reg.SP 8 (Abi.arg 1))
        callTarget collector
        Instr(Masm.leaveFrame ())
        Ret ]

let oomStub : S =
    seqList [
        // [SP] = return address; the two words above it are the ones the compiled code pushed.
        Instr(Mc.ld64 Reg.R0 Reg.SP 8)
        Instr(Mc.st64 heapBase (NativeHost.fromHeapBase NativeHost.OomReason) Reg.R0)
        Instr(Mc.ld64 Reg.R0 Reg.SP 16)
        Instr(Mc.st64 heapBase (NativeHost.fromHeapBase NativeHost.OomAux) Reg.R0)
        Instr(Masm.trap HeapExhaustedTrap) ]

/// Where rt_kernel_start puts the boot heap and the kernel stack.
type KernelWindow = {
    /// First byte of the window (4 KiB aligned); memory the firmware leaves free.
    Start: int64
    /// Window size, the kernel stack included.
    Bytes: int64
    /// The kernel stack: the last StackBytes of the window (its top = Start + Bytes).
    StackBytes: int64
    CleanerCap: int64
    RootCount: int64
}

module KernelWindow =
    /// 2 MiB .. 10 MiB (fsc's kernel boot heap), the last 1 MiB of it the kernel stack.
    let standard = { Start = 0x20_0000L; Bytes = 0x80_0000L; StackBytes = 0x10_0000L; CleanerCap = 256L; RootCount = 64L }

    /// The window's fixed addresses: heap base, context, start of the tables, stack top.
    let addresses (w: KernelWindow) =
        let hb = w.Start + 4096L
        let ctx = hb - int64 Js.IR.RuntimeContextLayout.ContextSize
        let heapEnd = w.Start + w.Bytes - w.StackBytes
        let tables = (heapEnd - (w.CleanerCap * 24L + w.RootCount * 8L)) &&& ~~~7L
        hb, ctx, heapEnd, tables, w.Start + w.Bytes

/// rt_kernel_start (arg 0 = boot information, arg 1 = the image entry `<main>`): interrupts off,
/// direction flag clear, the boot heap window laid out exactly as rt_heap_window_init does
/// (header page and tables zeroed, heap literals copied from `literals` / the size word at
/// `literalsSize` to heap offset PermanentAreaOffset, the two semispaces after them), host
/// BootInfo set, RSP := the kernel stack top, then `<main>(context)` with FP = 0. Never returns:
/// if `<main>` does, the CPU halts. Self-contained (no runtime builtin is called).
let kernelStart (window: KernelWindow) (literals: Target) (literalsSize: Target) : S =
    if Js.Asm.Target.current <> Js.Asm.Target.X64 then failwith "rt_kernel_start: x64 only"
    let hb, ctx, heapEnd, tables, stackTop = KernelWindow.addresses window
    if tables <= hb + 4096L then failwith "rt_kernel_start: window too small"
    let halt = "rt_kernel_start_halt"
    let imm r (v: int64) = Instr(Masm.movImm W64 r v)
    let ctxStore field (r: Reg) = Instr(Mc.st64 Reg.R13 field r)
    let ctxStoreImm field (v: int64) = seqList [ imm Reg.R0 v; ctxStore field Reg.R0 ]
    seqList [
        Instr [| 0xFAuy; 0xFCuy |]                                  // cli; cld
        Instr(Mc.mov Reg.R3 (Abi.arg 0))
        Instr(Mc.mov Reg.R15 (Abi.arg 1))
        // Zero the header page and the null word, then the tables.
        imm Reg.R7 window.Start
        imm Reg.R0 0L
        imm Reg.R1 (hb + PermanentAreaOffset - window.Start)
        Instr(Masm.fillBytes Reg.R7 Reg.R0 Reg.R1)
        imm Reg.R7 tables
        imm Reg.R1 (heapEnd - tables)
        Instr(Masm.fillBytes Reg.R7 Reg.R0 Reg.R1)
        // The permanent area: the image's heap literals.
        loadAddress Reg.R6 literals
        loadAddress Reg.R1 literalsSize
        Instr(Mc.ld64 Reg.R1 Reg.R1 0)
        Instr(Mc.mov Reg.R9 Reg.R1)
        imm Reg.R7 (hb + PermanentAreaOffset)
        Instr(Masm.copyBytes Reg.R7 Reg.R6 Reg.R1)
        // R10 := end of the permanent area (8-aligned) = semispace A; R11 := semispace size.
        Instr(Mc.addImm Reg.R9 7)
        Instr(Mc.andImm Reg.R9 ~~~7)
        imm Reg.R10 (hb + PermanentAreaOffset)
        Instr(Mc.add Reg.R10 Reg.R9)
        imm Reg.R11 tables
        Instr(Mc.sub Reg.R11 Reg.R10)
        Instr(Mc.shrImm Reg.R11 1)
        Instr(Mc.andImm Reg.R11 ~~~7)
        // The context.
        imm Reg.R13 ctx
        ctxStore Context.AllocPtr Reg.R10
        ctxStore Context.YoungFromBase Reg.R10
        ctxStore Context.YoungSize Reg.R11
        Instr(Mc.mov Reg.R2 Reg.R10)
        Instr(Mc.add Reg.R2 Reg.R11)
        ctxStore Context.AllocEnd Reg.R2
        ctxStore Context.YoungToBase Reg.R2
        Instr(Mc.add Reg.R2 Reg.R11)
        imm Reg.R0 hb
        Instr(Mc.sub Reg.R2 Reg.R0)
        ctxStore Context.YoungLimit Reg.R2
        ctxStore Context.HeapBase Reg.R0
        // The host block.
        ctxStoreImm NativeHost.Magic NativeHost.MagicValue
        ctxStoreImm NativeHost.CleanerBase tables
        ctxStoreImm NativeHost.CleanerCap window.CleanerCap
        ctxStoreImm NativeHost.FiredBase (tables + window.CleanerCap * 16L)
        ctxStoreImm NativeHost.RootBase (tables + window.CleanerCap * 24L)
        ctxStoreImm NativeHost.RootCount window.RootCount
        ctxStoreImm NativeHost.PermStart (hb + PermanentAreaOffset)
        ctxStore NativeHost.PermEnd Reg.R10
        ctxStore NativeHost.BootInfo Reg.R3
        // Enter the heap and the kernel stack, run <main>(ctx).
        imm heapBase hb
        Instr(Mc.mov allocPtr Reg.R10)
        imm Reg.SP stackTop
        Instr(Mc.zero Reg.FP)
        Instr(Mc.mov (Abi.arg 0) Reg.R13)
        Instr(Masm.callReg Reg.R15)
        LabelBlock [ (halt, seqList [ Instr [| 0xFAuy; 0xF4uy |]; Goto halt ]) ] ]

/// The stubs of an AOT runtime module, as (symbol, body). References symbols only:
/// `__rbt_functable`, `__rbt_heap_literals`, `__rbt_heap_literals_size` (osimg has weak
/// defaults) and the collector `collector` (`rt_gc_collect` of the native runtime pack; for an
/// image that must never collect, None makes rt_gc trap like rt_oom).
let aotStubs (window: KernelWindow) (collector: string option) : (string * S) list =
    let funcTable = Symbol "__rbt_functable"
    [ "rt_proc_entry", procEntry funcTable
      "rt_closure_entry", closureEntry funcTable
      "rt_gc", (match collector with
                | Some sym -> gcGlue (Symbol sym)
                | None -> Instr(Masm.trap HeapExhaustedTrap))
      "rt_oom", oomStub
      "rt_kernel_start", kernelStart window (Symbol "__rbt_heap_literals") (Symbol "__rbt_heap_literals_size") ]

let private assemble (stubs: (string * S) list) =
    let body = LabelBlock stubs
    let cfg = lowerToCfg "native_host_stubs" Map.empty body
    emitWithRelocations (Js.Asm.Backend.current ()) cfg

/// Write the stubs into `jit`; returns each stub's address.
let compileJit (jit: Jit.JitCompiler) (stubs: (string * S) list) : Map<string, int64> =
    let code, externals, relocs, labels, _ = assemble stubs
    if not (List.isEmpty relocs) then
        failwithf "native-host stubs: symbolic references in a JIT build: %A" (relocs |> List.map _.Symbol)
    let baseAddr = int64 (jit.WriteCodeWithSites(code, externals))
    stubs |> List.map (fun (name, _) -> name, baseAddr + int64 (Map.find name labels)) |> Map.ofList

/// The stubs as a relocatable module exporting each stub under its name.
let compileAot (stubs: (string * S) list) : AotObject.AotModule =
    let code, externals, relocs, labels, _ = assemble stubs
    if not (List.isEmpty externals) then
        failwith "native-host stubs: absolute addresses in an AOT build"
    let offsets = stubs |> List.map (fun (name, _) -> name, Map.find name labels) |> List.sortBy snd
    let symbols =
        offsets
        |> List.mapi (fun i (name, off) ->
            let next = if i + 1 < offsets.Length then snd offsets.[i + 1] else code.Length
            ({ Name = name; Section = ".text"; Offset = off; Size = next - off; IsExported = true; Align = 16 } : AotObject.SymbolDef))
        |> Array.ofList
    { Arch = Js.Asm.Target.current
      Text = code
      Rodata = [||]
      Data = [||]
      Symbols = symbols
      Relocations = Array.ofList relocs
      DataRelocations = [||]
      GcTable = [||] }

/// The native-host runtime stubs as one relocatable AOT module (for osimg link).
let runtimeModule (window: KernelWindow) (collector: string option) : AotObject.AotModule =
    compileAot (aotStubs window collector)
