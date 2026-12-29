/// A library owns one native heap until the loader unmaps its demand-zero storage.
/// Export wrappers save the foreign registers and arguments before calling these
/// helpers. Both calls take an aligned stack, preserve only RBP/RSP and need no
/// shadow space. No loader hooks, OS allocation calls or kernel entry stubs.
module Js.Native.SharedRuntime

open Js.IR.JitConvention
open Js.Runtime.NativeHostLayout
module Stubs = Js.NativeHostBackend.Stubs

/// AOT throws with an empty handler chain and native-host OOM both fail fast
/// (UD2 on x64). Neither may unwind through a foreign caller.
let stubs () : Js.Asm.AotObject.AotModule list =
    [ Stubs.compileAot
        [ "rt_gc", Stubs.gcGlue (Stubs.Symbol "rt_gc_collect")
          "rt_oom", Stubs.oomStub ] ]

/// heapBytes is the size of *each* semispace. The initializer reserves a header
/// page before the heap and puts its cleaner and strong root tables at the end.
let emit (windows: bool) (heapBytes: int) (literalBytes: int) : string =
    if heapBytes <= 0 then invalidArg "heapBytes" "Expected a positive semispace size"
    let tables = Stubs.KernelWindow.standard
    let total =
        NativeHeapWindow.totalBytes 4096L (int64 literalBytes) (int64 heapBytes)
        + Stubs.KernelWindow.tableBytes tables
    if total > int64 System.Int32.MaxValue then
        invalidArg "heapBytes" "Shared library heap window exceeds the x64 small code model"
    let threadSelf = if windows then "%gs:0x30" else "%fs:0"
    // <main> is generated with the compiler's Abi.arg 0 (like gcGlue),
    // independent of the library's target format and each foreign export ABI.
    let contextArg =
        match Js.Asm.Abi.arg 0 with
        | Js.Asm.Machine.Reg.R7 -> "%rdi"
        | Js.Asm.Machine.Reg.R1 -> "%rcx"
        | _ -> failwith "Shared library entry requires an x64 backend"
    let mainStack = 8 + Js.Asm.Abi.shadowSpace ()
    let alloc = Context.disp Context.AllocPtr
    let entry = Context.disp Context.EntryRBP
    let literals = SharedObject.symbol AotFrontDoor.HeapLiteralsSymbol
    let init = SharedObject.symbol "rt_heap_window_init"
    let main = SharedObject.symbol AotFrontDoor.EntrySymbol
    // The TCB/TEB self pointer identifies the owner so a recursive callback
    // cannot spin waiting for itself. x86 locked compare-exchange acquires;
    // the aligned plain store in leave releases all preceding heap writes.
    // Under this lock a zero allocation pointer means first entry. <main>
    // syncs the new frontier to the context and restores its incoming R12.
    $$"""
.bss
.p2align 3
.Lrbt_owner:
    .zero 8
.p2align 12
.Lrbt_window:
    .zero {{total}}
.text
.p2align 4
__rbt_enter:
    movq {{threadSelf}}, %rdx
.Lrbt_acquire:
    xorl %eax, %eax
    lock cmpxchgq %rdx, .Lrbt_owner(%rip)
    je .Lrbt_owned
    cmpq %rdx, %rax
    je .Lrbt_recursive
.Lrbt_busy:
    pause
    cmpq $0, .Lrbt_owner(%rip)
    jne .Lrbt_busy
    jmp .Lrbt_acquire
.Lrbt_recursive:
    ud2
.Lrbt_owned:
    leaq .Lrbt_window+4096(%rip), %r14
    movq {{alloc}}(%r14), %r12
    testq %r12, %r12
    jne .Lrbt_attached
    subq $56, %rsp
    leaq -4096(%r14), %rax
    movq %rax, (%rsp)
    movq ${{total}}, 8(%rsp)
    leaq {{literals}}(%rip), %rax
    movq %rax, 16(%rsp)
    movq ${{literalBytes}}, 24(%rsp)
    movq ${{tables.CleanerCap}}, 32(%rsp)
    movq ${{tables.RootCount}}, 40(%rsp)
    call {{init}}
    addq $56, %rsp
    movq %rax, {{contextArg}}
    subq ${{mainStack}}, %rsp
    call {{main}}
    addq ${{mainStack}}, %rsp
    movq {{alloc}}(%r14), %r12
.Lrbt_attached:
    movq %rbp, {{entry}}(%r14)
    ret

.p2align 4
__rbt_leave:
    movq %r12, {{alloc}}(%r14)
    movq $0, {{entry}}(%r14)
    movq $0, .Lrbt_owner(%rip)
    ret
"""
