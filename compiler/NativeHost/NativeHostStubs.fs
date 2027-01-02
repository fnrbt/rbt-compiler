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
    // x64's `ret` into this stub consumed only the entry address; on AArch64 process_switch
    // consumed both header words and loaded R15.
    let popR15 = if Js.Asm.Target.current = Js.Asm.Target.X64 then Instr(Mc.pop [ Reg.R15 ]) else Nil
    seqList [
        popR15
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
    // On AArch64 SP is a legal destination of Alu Add, not Lea.
    let spToSaved =
        let disp = -(Abi.pushSize saved.Length)
        if Js.Asm.Target.current = Js.Asm.Target.X64 then Masm.lea Reg.SP (Mem.at Reg.FP disp)
        else Masm.alu AluOp.Add W64 Reg.SP Reg.FP (Operand.Imm(int64 disp))
    let body =
      seqList [
        Instr(Masm.enterFrame ())
        Instr(Mc.push saved)
        Instr(Masm.adjustSp (-(Abi.roundStack 8)))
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
                Instr spToSaved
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

let oomStub () : S =
    let off = (Abi.current ()).CallPushBytes
    seqList [
        // [SP + CallPushBytes] and [SP + CallPushBytes + 8] are the two words the compiled code pushed.
        Instr(Mc.ld64 Reg.R0 Reg.SP off)
        Instr(Mc.st64 heapBase (NativeHost.fromHeapBase NativeHost.OomReason) Reg.R0)
        Instr(Mc.ld64 Reg.R0 Reg.SP (off + 8))
        Instr(Mc.st64 heapBase (NativeHost.fromHeapBase NativeHost.OomAux) Reg.R0)
        Instr(Masm.trap HeapExhaustedTrap) ]

/// Boot information words rt_kernel_start reads: the boot window the UEFI stub allocated
/// (EfiLoaderData, 4 KiB aligned) and its size; both 0 when the allocation failed.
module BootInfo =
    let WindowBase = 0x90
    let WindowBytes = 0x98

/// How rt_kernel_start divides the boot window.
type KernelWindow = {
    /// The kernel stack: the last StackBytes of the window.
    StackBytes: int64
    CleanerCap: int64
    RootCount: int64
}

module KernelWindow =
    let standard = { StackBytes = 0x10_0000L; CleanerCap = 256L; RootCount = 64L }

    /// Bytes of the cleaner table, fired list and root table.
    let tableBytes (w: KernelWindow) = w.CleanerCap * 24L + w.RootCount * 8L

    /// The smallest window rt_kernel_start accepts: header page, tables, stack, 64 KiB of heap.
    let minimumBytes (w: KernelWindow) = 4096L + tableBytes w + w.StackBytes + 0x1_0000L

/// The line rt_kernel_start writes to COM1 before halting when the boot window is missing.
let NoWindowMessage = "rbt: no boot heap window (boot info +0x90/+0x98), halting\r\n"

/// rt_kernel_start (arg 0 = boot information, arg 1 = the image entry `<main>`): interrupts off,
/// direction flag clear; the boot window [bootInfo+0x90, + [bootInfo+0x98]) laid out exactly as
/// rt_heap_window_init does: header page and tables zeroed, the heap literals (`literals`,
/// `[literalsSize]` bytes) copied to heap offset PermanentAreaOffset, the two semispaces after them,
/// the last StackBytes the kernel stack. Context and host block filled (BootInfo too), RSP := the
/// window end, FP = 0, then `<main>(context)`. Never returns: if `<main>` does, the CPU halts. A
/// missing or too small window: a line on COM1, then halt. Self-contained (no runtime builtin).
let kernelStart (window: KernelWindow) (literals: Target) (literalsSize: Target) : S =
    let arch = Js.Asm.Target.current
    if arch <> Js.Asm.Target.X64 && arch <> Js.Asm.Target.Arm64 && arch <> Js.Asm.Target.Ppc64BE && arch <> Js.Asm.Target.Ppc32BE then
        failwithf "rt_kernel_start: unsupported target %A" arch
    let isPpc = arch = Js.Asm.Target.Ppc64BE || arch = Js.Asm.Target.Ppc32BE
    let ctxSize = int64 Js.IR.RuntimeContextLayout.ContextSize
    let tablesBytes = KernelWindow.tableBytes window
    let halt = "rt_kernel_start_halt"
    let noWindow = "rt_kernel_start_no_window"
    let go = "rt_kernel_start_go"
    let imm r (v: int64) = Instr(Masm.movImm W64 r v)
    let ctxStore field (r: Reg) = Instr(Mc.st64 Reg.R13 field r)
    let ctxStoreImm field (v: int64) = seqList [ imm Reg.R0 v; ctxStore field Reg.R0 ]
    let layoutCore =
      seqList [
        // R14 := heap base, R13 := context, R12 := start of the tables (temporarily).
        Instr(Masm.lea heapBase (Mem.at Reg.R8 4096))
        Instr(Masm.lea Reg.R13 (Mem.at Reg.R8 (int (4096L - ctxSize))))
        Instr(Mc.mov Reg.R12 Reg.R8)
        Instr(Mc.add Reg.R12 Reg.R9)
        imm Reg.R0 (window.StackBytes + tablesBytes)
        Instr(Mc.sub Reg.R12 Reg.R0)
        Instr(Mc.andImm Reg.R12 ~~~7)
        // Zero the header page and the null word, then the tables.
        Instr(Mc.mov Reg.R7 Reg.R8)
        imm Reg.R0 0L
        imm Reg.R1 (4096L + PermanentAreaOffset)
        Instr(Masm.fillBytes Reg.R7 Reg.R0 Reg.R1)
        Instr(Mc.mov Reg.R7 Reg.R12)
        imm Reg.R1 tablesBytes
        Instr(Masm.fillBytes Reg.R7 Reg.R0 Reg.R1)
        // The permanent area: the image's heap literals.
        loadAddress Reg.R6 literals
        loadAddress Reg.R1 literalsSize
        Instr(Mc.ld64 Reg.R1 Reg.R1 0)
        Instr(Mc.mov Reg.R10 Reg.R1)
        Instr(Masm.lea Reg.R7 (Mem.at heapBase (int PermanentAreaOffset)))
        Instr(Masm.copyBytes Reg.R7 Reg.R6 Reg.R1)
        // R10 := end of the permanent area (8-aligned) = semispace A; R11 := semispace size.
        Instr(Mc.addImm Reg.R10 (int PermanentAreaOffset + 7))
        Instr(Mc.andImm Reg.R10 ~~~7)
        Instr(Mc.add Reg.R10 heapBase)
        Instr(Mc.mov Reg.R11 Reg.R12)
        Instr(Mc.sub Reg.R11 Reg.R10)
        Instr(Mc.shrImm Reg.R11 1)
        Instr(Mc.andImm Reg.R11 ~~~7)
        // The context.
        ctxStore Context.AllocPtr Reg.R10
        ctxStore Context.YoungFromBase Reg.R10
        ctxStore Context.YoungSize Reg.R11
        Instr(Mc.mov Reg.R2 Reg.R10)
        Instr(Mc.add Reg.R2 Reg.R11)
        ctxStore Context.AllocEnd Reg.R2
        ctxStore Context.YoungToBase Reg.R2
        Instr(Mc.add Reg.R2 Reg.R11)
        Instr(Mc.sub Reg.R2 heapBase)
        ctxStore Context.YoungLimit Reg.R2
        ctxStore Context.HeapBase heapBase
        // The host block.
        ctxStoreImm NativeHost.Magic NativeHost.MagicValue
        ctxStore NativeHost.CleanerBase Reg.R12
        ctxStoreImm NativeHost.CleanerCap window.CleanerCap
        Instr(Masm.lea Reg.R0 (Mem.at Reg.R12 (int (window.CleanerCap * 16L))))
        ctxStore NativeHost.FiredBase Reg.R0
        Instr(Masm.lea Reg.R0 (Mem.at Reg.R12 (int (window.CleanerCap * 24L))))
        ctxStore NativeHost.RootBase Reg.R0
        ctxStoreImm NativeHost.RootCount window.RootCount
        Instr(Masm.lea Reg.R0 (Mem.at heapBase (int PermanentAreaOffset)))
        ctxStore NativeHost.PermStart Reg.R0
        ctxStore NativeHost.PermEnd Reg.R10
        ctxStore NativeHost.BootInfo Reg.R3
        // Enter the heap; R0 := window end (top of kernel stack).
        Instr(Mc.mov allocPtr Reg.R10)
        Instr(Mc.mov Reg.R0 Reg.R8)
        Instr(Mc.add Reg.R0 Reg.R9) ]
    if arch = Js.Asm.Target.Arm64 then
        let saved = Abi.calleeSaved () |> List.filter (fun r -> r <> Reg.FP)
        let label name = "rt_kernel_start_" + name
        let bad = label "bad_window"
        let out = label "out"
        LabelBlock [
            (label "main", seqList [
                Instr(Masm.enterFrame ())
                Instr(Mc.push saved)
                Instr(Mc.mov Reg.R3 (Abi.arg 0))
                Instr(Mc.mov Reg.R15 (Abi.arg 1))
                Br(CZero Reg.R3, bad, label "window") ])
            (label "window", seqList [
                Instr(Mc.ld64 Reg.R8 Reg.R3 BootInfo.WindowBase)
                Instr(Mc.ld64 Reg.R9 Reg.R3 BootInfo.WindowBytes)
                Instr(Mc.andImm Reg.R9 ~~~15)
                Br(CZero Reg.R8, bad, label "alignment") ])
            (label "alignment", seqList [
                Instr(Mc.mov Reg.R0 Reg.R8)
                Instr(Mc.andImm Reg.R0 15)
                Br(CNotZero Reg.R0, bad, label "minimum") ])
            (label "minimum", seqList [
                imm Reg.R0 (KernelWindow.minimumBytes window)
                Br(CBelow(Reg.R9, Reg.R0), bad, label "maximum") ])
            (label "maximum", seqList [
                imm Reg.R0 0x1_0000_0000L
                Br(CBelow(Reg.R0, Reg.R9), bad, label "wrap") ])
            (label "wrap", seqList [
                Instr(Mc.mov Reg.R0 Reg.R8)
                Instr(Mc.add Reg.R0 Reg.R9)
                Br(CBelow(Reg.R0, Reg.R8), bad, label "literals") ])
            (label "literals", seqList [
                loadAddress Reg.R1 literalsSize
                Instr(Mc.ld64 Reg.R1 Reg.R1 0)
                Instr(Mc.mov Reg.R0 Reg.R9)
                imm Reg.R2 (KernelWindow.minimumBytes window)
                Instr(Mc.sub Reg.R0 Reg.R2)
                Br(CBelow(Reg.R0, Reg.R1), bad, label "go") ])
            (label "go", seqList [
                layoutCore
                Instr(Mc.mov Reg.R1 Reg.SP)
                Instr(Mc.subImm Reg.R0 16)
                Instr(Mc.mov Reg.SP Reg.R0)
                Instr(Mc.st64 Reg.SP 0 Reg.R1)
                Instr(Mc.zero Reg.FP)
                Instr(Mc.mov (Abi.arg 0) Reg.R13)
                Instr(Masm.callReg Reg.R15)
                Instr(Mc.ld64 Reg.R0 Reg.SP 0)
                Instr(Mc.mov Reg.SP Reg.R0)
                Goto out ])
            (bad, seqList [ imm (Abi.ret ()) -1L; Goto out ])
            (out, seqList [
                Instr(Mc.pop saved)
                Instr(Mc.mov Reg.FP Reg.SP)
                Instr(Masm.leaveFrame ())
                Ret ]) ]
    else
        // mov dx, 0x3F8 ; then per byte: mov al, b ; out dx, al
        let com1Line (text: string) =
            Instr(Array.append [| 0x66uy; 0xBAuy; 0xF8uy; 0x03uy |]
                    (text |> Seq.collect (fun c -> [ 0xB0uy; byte c; 0xEEuy ]) |> Array.ofSeq))
        let entryPrologue =
            if isPpc then
                // Open Firmware / G5 / G4 bare-metal entry: serialize instruction & memory pipeline
                Instr(PpcAsm.toBytesArray [| PpcAsm.sync (); PpcAsm.isync () |])
            else
                Instr [| 0xFAuy; 0xFCuy |]                              // cli; cld
        let body =
          seqList [
            entryPrologue
            Instr(Mc.mov Reg.R3 (Abi.arg 0))
            Instr(Mc.mov Reg.R15 (Abi.arg 1))
            // R8 := window base, R9 := window size (16-byte multiple); too small -> no window.
            Instr(Mc.ld64 Reg.R8 Reg.R3 BootInfo.WindowBase)
            Instr(Mc.ld64 Reg.R9 Reg.R3 BootInfo.WindowBytes)
            Instr(Mc.andImm Reg.R9 ~~~15)
            imm Reg.R0 (KernelWindow.minimumBytes window)
            Br(CLess(Reg.R9, Reg.R0), noWindow, go) ]
        let layout =
          seqList [
            layoutCore
            Instr(Mc.mov Reg.SP Reg.R0)
            Instr(Mc.zero Reg.FP)
            Instr(Mc.mov (Abi.arg 0) Reg.R13)
            Instr(Masm.callReg Reg.R15)
            Goto halt ]
        let noWindowBody =
            if isPpc then seqList [ Instr(Masm.trap 0x52); Goto halt ]
            else seqList [ com1Line NoWindowMessage; Goto halt ]
        let haltBody =
            if isPpc then seqList [ Instr(Masm.trap 0x53); Goto halt ]
            else seqList [ Instr [| 0xFAuy; 0xF4uy |]; Goto halt ]
        LabelBlock [
            ("rt_kernel_start_main", body)
            (go, layout)
            (noWindow, noWindowBody)
            (halt, haltBody) ]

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
      "rt_oom", oomStub ()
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

/// The stubs as a relocatable module exporting each stub under its name. Each stub is assembled
/// independently so its blocks stay inside its symbol.
let compileAot (stubs: (string * S) list) : AotObject.AotModule =
    let text = ResizeArray<byte>()
    let symbols = ResizeArray<AotObject.SymbolDef>()
    let relocations = ResizeArray<AotObject.SymbolReloc>()
    for name, body in stubs do
        let code, externals, relocs, _, _ =
            emitWithRelocations (Js.Asm.Backend.current ()) (lowerToCfg name Map.empty body)
        if not (List.isEmpty externals) then
            failwith "native-host stubs: absolute addresses in an AOT build"
        let start = text.Count
        text.AddRange code
        symbols.Add({ Name = name; Section = ".text"; Offset = start; Size = code.Length; IsExported = true; IsNoAllocSysV = false; IsNoAllocSysVHelper = false; Align = 0 } : AotObject.SymbolDef)
        for r in relocs do
            let site : Site = { Kind = r.Site.Kind; Pos = r.Site.Pos + start }
            relocations.Add({ Offset = r.Offset + start; Site = site; Kind = r.Kind; Symbol = r.Symbol; Addend = r.Addend } : AotObject.SymbolReloc)
    { Arch = Js.Asm.Target.current
      Text = text.ToArray()
      Rodata = [||]
      Data = [||]
      Symbols = symbols.ToArray()
      Relocations = relocations.ToArray()
      DataRelocations = [||]
      GcTable = [||]
      IsPurePic = false
      PicRoOffset = 0
      PicGotOffset = 0
      GotEntries = [||] }

/// The native-host runtime stubs as one relocatable AOT module (for osimg link).
let runtimeModule (window: KernelWindow) (collector: string option) : AotObject.AotModule =
    compileAot (aotStubs window collector)
