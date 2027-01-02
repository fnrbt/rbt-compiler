/// A library owns one native heap until the loader unmaps its demand-zero storage.
/// Export wrappers allocate a 16-byte-aligned stack anchor and pass its address in R14
/// to __rbt_enter; __rbt_leave unlinks it and releases the heap lock. Foreign calls and
/// rbt_heap_leave / rbt_heap_reenter bracket blocking sections with __rbt_suspend /
/// __rbt_resume so other threads may run and collect safely while an entry is parked.
module Js.Native.SharedRuntime

open Js.IR.JitConvention
open Js.Runtime.NativeHostLayout
module Stubs = Js.NativeHostBackend.Stubs

/// Bytes of the 16-aligned stack anchor of each heap export. The wrapper passes its
/// address in R14 to __rbt_enter and keeps it in place until __rbt_leave returns.
let anchorBytes = 112

/// Anchor words. The first seven are an exact-root bitmap frame (kind -1, see
/// LowCodeGen) whose only slot is the anchor's own exception word.
module private Anchor =
    let next = 0
    let kind = 8
    let framePtr = 16
    let baseOffset = 24
    let slotCount = 32
    let wordCount = 40
    let bitmap = 48
    let exnValue = 56
    // Valid while the entry is suspended or shadowed by a re-entrant entry on the same thread.
    let rootHead = 64
    let handlers = 72
    let prevActive = 80
    let savedDepth = 88
    let wasReentrant = 96
    // Offset 104 is spare padding for 16-byte alignment.

/// AOT throws with an empty handler chain and native-host OOM both fail fast
/// (UD2 on x64). Neither may unwind through a foreign caller.
let stubs () : Js.Asm.AotObject.AotModule list =
    [ Stubs.compileAot
        [ "rt_gc", Stubs.gcGlue (Stubs.Symbol "rt_gc_collect")
          "rt_oom", Stubs.oomStub () ] ]

/// ARM64 (Windows ARM64 & Linux ARM64) shared-heap runtime.
/// Preserves x18 (Windows ARM64 TEB / Apple platform register) and all callee-saved registers
/// x19, x21, x23..x28, x29; updates x22 (R14 = heapBase) and x20 (R12 = allocPtr) as required.
let private emitArm64 (windows: bool) (heapBytes: int) (literalBytes: int) : string =
    if heapBytes <= 0 then invalidArg "heapBytes" "Expected a positive semispace size"
    let tables = Stubs.KernelWindow.standard
    let total =
        NativeHeapWindow.totalBytes 4096L (int64 literalBytes) (int64 heapBytes)
        + Stubs.KernelWindow.tableBytes tables
    if total > int64 System.Int32.MaxValue then
        invalidArg "heapBytes" "Shared library heap window exceeds 2 GiB"
    let ctxSize = Js.IR.RuntimeContextLayout.ContextSize
    let negOff (disp: int) =
        if disp >= 0 || -disp > 4095 then failwithf "SharedRuntime(Arm64): unexpected Context.disp %d" disp
        -disp
    let allocOff = negOff (Context.disp Context.AllocPtr)
    let entryOff = negOff (Context.disp Context.EntryRBP)
    let exnOff = negOff (Context.disp Context.ExceptionValue)
    let handlersOff = negOff (Context.disp Context.ExceptionHandlerChain)
    let rootsOff = negOff (Context.disp Context.GcRootSpillBase)
    let literals = SharedObject.symbol AotFrontDoor.HeapLiteralsSymbol
    let heapLeave = SharedObject.symbol "__rbt_heap_leave"
    let heapReenter = SharedObject.symbol "__rbt_heap_reenter"
    let init = SharedObject.symbol "rt_heap_window_init"
    let main = SharedObject.symbol AotFrontDoor.EntrySymbol
    // Thread identity:
    //   Windows ARM64: x18 IS the TEB pointer (aligned -> low bit 0).
    //   Linux ARM64:   tpidr_el0 (aligned -> low bit 0).
    //   Fallback when 0: unique OS TID tagged as (tid << 1) | 1.
    let loadTid =
        if windows then "mov x9, x18"
        else "mrs x9, tpidr_el0"
    let tidSlow =
        if windows then
            """    stp x29, x30, [sp, #-16]!
    mov x29, sp
    bl GetCurrentThreadId
    ldp x29, x30, [sp], #16
    mov w0, w0
    cbz x0, .Lrbt_tid_fail
    lsl x9, x0, #1
    orr x9, x9, #1
    b .Lrbt_acquire_with_tid
.Lrbt_tid_fail:
    brk #0x52"""
        else
            """    mov x8, #178
    svc #0
    cmp x0, #0
    b.le .Lrbt_tid_fail
    lsl x9, x0, #1
    orr x9, x9, #1
    b .Lrbt_acquire_with_tid
.Lrbt_tid_fail:
    brk #0x52"""
    let acquireSlow =
        if windows then
            """    mov w10, #64
    adrp x11, .Lrbt_lock_state
    add x11, x11, :lo12:.Lrbt_lock_state
.Lrbt_win_spin:
    yield
    ldar w12, [x11]
    cbnz w12, .Lrbt_win_spin_next
    ldaxr w12, [x11]
    cbnz w12, .Lrbt_win_spin_clrex
    mov w13, #1
    stlxr w14, w13, [x11]
    cbz w14, .Lrbt_acquired
    b .Lrbt_win_spin_next
.Lrbt_win_spin_clrex:
    clrex
.Lrbt_win_spin_next:
    subs w10, w10, #1
    b.ne .Lrbt_win_spin
    // Phase 2: OS yield (SwitchToThread, escalating to Sleep(1))
    stp x29, x30, [sp, #-32]!
    mov x29, sp
    str x9, [sp, #16]
    mov w10, #0
    str w10, [sp, #24]
.Lrbt_win_yield_loop:
    ldr w10, [sp, #24]
    cmp w10, #8
    b.hs .Lrbt_win_sleep
    bl SwitchToThread
    cbnz w0, .Lrbt_win_yield_done
.Lrbt_win_sleep:
    mov w0, #1
    bl Sleep
.Lrbt_win_yield_done:
    ldr w10, [sp, #24]
    add w10, w10, #1
    str w10, [sp, #24]
    adrp x11, .Lrbt_lock_state
    add x11, x11, :lo12:.Lrbt_lock_state
    ldaxr w12, [x11]
    cbnz w12, .Lrbt_win_yield_clrex
    mov w13, #1
    stlxr w14, w13, [x11]
    cbnz w14, .Lrbt_win_yield_loop
    ldr x9, [sp, #16]
    ldp x29, x30, [sp], #32
    b .Lrbt_acquired
.Lrbt_win_yield_clrex:
    clrex
    b .Lrbt_win_yield_loop"""
        else
            """    mov w10, #64
    adrp x11, .Lrbt_lock_state
    add x11, x11, :lo12:.Lrbt_lock_state
.Lrbt_spin:
    yield
    ldar w12, [x11]
    cbnz w12, .Lrbt_spin_next
    ldaxr w12, [x11]
    cbnz w12, .Lrbt_spin_clrex
    mov w13, #1
    stlxr w14, w13, [x11]
    cbz w14, .Lrbt_acquired
    b .Lrbt_spin_next
.Lrbt_spin_clrex:
    clrex
.Lrbt_spin_next:
    subs w10, w10, #1
    b.ne .Lrbt_spin
.Lrbt_futex_loop:
    adrp x11, .Lrbt_lock_state
    add x11, x11, :lo12:.Lrbt_lock_state
.Lrbt_xchg2:
    ldaxr w12, [x11]
    mov w13, #2
    stlxr w14, w13, [x11]
    cbnz w14, .Lrbt_xchg2
    cbz w12, .Lrbt_acquired
    // SYS_futex(98 on aarch64, &lock_state, FUTEX_WAIT_PRIVATE=128, 2, NULL)
    mov x0, x11
    mov w1, #128
    mov w2, #2
    mov x3, #0
    mov x8, #98
    svc #0
    b .Lrbt_futex_loop"""
    let releaseWake =
        if windows then
            "    ret"
        else
            """    cmp w12, #2
    b.eq .Lrbt_wake
    ret
.Lrbt_wake:
    mov x0, x11
    mov w1, #129
    mov w2, #1
    mov x8, #98
    svc #0
    ret"""
    $$"""
.bss
.p2align 6
.Lrbt_lock_state:
    .zero 4
.p2align 3
.Lrbt_lock_owner:
    .zero 8
.Lrbt_lock_depth:
    .zero 8
.Lrbt_init_state:
    .zero 4
.p2align 6
.Lrbt_active:
    .zero 8
.p2align 12
.Lrbt_window:
    .zero {{total}}
.text
// Acquire shared-heap lock (re-entrant per OS thread).
// Output: w0 = 0 on fresh acquire (depth = 1), 1 on re-entrant acquire (depth >= 2).
// Preserves x18..x29.
.p2align 4
.Lrbt_acquire:
    {{loadTid}}
    cbz x9, .Lrbt_tid_slow
.Lrbt_acquire_with_tid:
    adrp x10, .Lrbt_lock_owner
    add x10, x10, :lo12:.Lrbt_lock_owner
    ldr x11, [x10]
    cmp x11, x9
    b.eq .Lrbt_acquire_reentrant
    adrp x11, .Lrbt_lock_state
    add x11, x11, :lo12:.Lrbt_lock_state
    ldaxr w12, [x11]
    cbnz w12, .Lrbt_acquire_clrex
    mov w13, #1
    stlxr w14, w13, [x11]
    cbnz w14, .Lrbt_acquire_slow
.Lrbt_acquired:
    adrp x10, .Lrbt_lock_owner
    add x10, x10, :lo12:.Lrbt_lock_owner
    str x9, [x10]
    adrp x10, .Lrbt_lock_depth
    add x10, x10, :lo12:.Lrbt_lock_depth
    mov x11, #1
    str x11, [x10]
    mov w0, #0
    ret
.Lrbt_acquire_clrex:
    clrex
    b .Lrbt_acquire_slow
.Lrbt_acquire_reentrant:
    adrp x10, .Lrbt_lock_depth
    add x10, x10, :lo12:.Lrbt_lock_depth
    ldr x11, [x10]
    add x11, x11, #1
    str x11, [x10]
    mov w0, #1
    ret
.Lrbt_tid_slow:
{{tidSlow}}
.Lrbt_acquire_slow:
{{acquireSlow}}

// Release the shared-heap lock completely. Preserves x18..x29 and x9.
.p2align 4
.Lrbt_release_all:
    adrp x10, .Lrbt_lock_depth
    add x10, x10, :lo12:.Lrbt_lock_depth
    str xzr, [x10]
    adrp x10, .Lrbt_lock_owner
    add x10, x10, :lo12:.Lrbt_lock_owner
    str xzr, [x10]
    adrp x11, .Lrbt_lock_state
    add x11, x11, :lo12:.Lrbt_lock_state
.Lrbt_rel_xchg:
    ldaxr w12, [x11]
    stlxr w13, wzr, [x11]
    cbnz w13, .Lrbt_rel_xchg
{{releaseWake}}

// Enter a managed export. Input: x22 = address of entry's 16-aligned stack anchor.
// Output: x22 = heap base, x20 = allocation pointer. Preserves x18, x19, x21, x23..x29.
.p2align 4
__rbt_enter:
    stp x29, x30, [sp, #-32]!
    mov x29, sp
    str x22, [sp, #16]
    bl .Lrbt_acquire
    ldr x9, [sp, #16]
    mov w10, w0
    adrp x22, .Lrbt_window
    add x22, x22, :lo12:.Lrbt_window
    add x22, x22, #1, lsl #12
    adrp x11, .Lrbt_init_state
    add x11, x11, :lo12:.Lrbt_init_state
    ldar w12, [x11]
    cmp w12, #2
    b.eq .Lrbt_init_done
.Lrbt_init_cas:
    ldaxr w12, [x11]
    cbnz w12, .Lrbt_init_cas_fail
    mov w13, #1
    stlxr w14, w13, [x11]
    cbnz w14, .Lrbt_init_cas
    b .Lrbt_do_init
.Lrbt_init_cas_fail:
    clrex
    cmp w12, #2
    b.eq .Lrbt_init_done
    cbnz w10, .Lrbt_init_done
.Lrbt_init_wait:
    yield
    ldar w12, [x11]
    cmp w12, #2
    b.ne .Lrbt_init_wait
    b .Lrbt_init_done
.Lrbt_do_init:
    adrp x12, .Lrbt_active
    add x12, x12, :lo12:.Lrbt_active
    str x9, [x12]
    // Call rt_heap_window_init(windowBase, total, literals, literalBytes, cleanerCap, rootCount)
    sub sp, sp, #48
    sub x12, x22, #1, lsl #12
    str x12, [sp, #0]
    ldr x12, ={{total}}
    str x12, [sp, #8]
    adrp x12, {{literals}}
    add x12, x12, :lo12:{{literals}}
    str x12, [sp, #16]
    ldr x12, ={{literalBytes}}
    str x12, [sp, #24]
    ldr x12, ={{tables.CleanerCap}}
    str x12, [sp, #32]
    ldr x12, ={{tables.RootCount}}
    str x12, [sp, #40]
    bl {{init}}
    add sp, sp, #48
    // Link this entry's anchor before <main>.
    adrp x12, .Lrbt_active
    add x12, x12, :lo12:.Lrbt_active
    ldr x9, [x12]
    sub x11, x22, #{{rootsOff}}
    ldr x12, [x11]
    str x12, [x9, #{{Anchor.next}}]
    mov x12, #-1
    str x12, [x9, #{{Anchor.kind}}]
    str x9, [x9, #{{Anchor.framePtr}}]
    mov x12, #{{Anchor.exnValue}}
    str x12, [x9, #{{Anchor.baseOffset}}]
    mov x12, #1
    str x12, [x9, #{{Anchor.slotCount}}]
    str x12, [x9, #{{Anchor.wordCount}}]
    str x12, [x9, #{{Anchor.bitmap}}]
    str xzr, [x9, #{{Anchor.exnValue}}]
    str xzr, [x9, #{{Anchor.handlers}}]
    str xzr, [x9, #{{Anchor.prevActive}}]
    str xzr, [x9, #{{Anchor.wasReentrant}}]
    str x9, [x11]
    // Call <main>(contextPtr in x0).
    sub x0, x22, #{{ctxSize}}
    bl {{main}}
    sub x11, x22, #{{entryOff}}
    str xzr, [x11]
    adrp x11, .Lrbt_init_state
    add x11, x11, :lo12:.Lrbt_init_state
    mov w12, #2
    stlr w12, [x11]
    sub x11, x22, #{{allocOff}}
    ldr x20, [x11]
    ldp x29, x30, [sp], #32
    ret
.Lrbt_init_done:
    // x9 = anchor, x22 = heapBase, w10 = reentrant (0 or 1).
    sub x11, x22, #{{rootsOff}}
    ldr x12, [x11]
    str x12, [x9, #{{Anchor.next}}]
    mov x13, #-1
    str x13, [x9, #{{Anchor.kind}}]
    str x9, [x9, #{{Anchor.framePtr}}]
    mov x13, #{{Anchor.exnValue}}
    str x13, [x9, #{{Anchor.baseOffset}}]
    mov x13, #1
    str x13, [x9, #{{Anchor.slotCount}}]
    str x13, [x9, #{{Anchor.wordCount}}]
    str x13, [x9, #{{Anchor.bitmap}}]
    cbnz w10, .Lrbt_link_reentrant
    str xzr, [x9, #{{Anchor.exnValue}}]
    str xzr, [x9, #{{Anchor.handlers}}]
    str xzr, [x9, #{{Anchor.prevActive}}]
    str xzr, [x9, #{{Anchor.wasReentrant}}]
    b .Lrbt_link_finish
.Lrbt_link_reentrant:
    adrp x13, .Lrbt_active
    add x13, x13, :lo12:.Lrbt_active
    ldr x14, [x13]
    str x14, [x9, #{{Anchor.prevActive}}]
    cbz x14, .Lrbt_reent_no_prev
    str x12, [x14, #{{Anchor.rootHead}}]
.Lrbt_reent_no_prev:
    sub x13, x22, #{{exnOff}}
    ldr x14, [x13]
    str x14, [x9, #{{Anchor.exnValue}}]
    str xzr, [x13]
    sub x13, x22, #{{handlersOff}}
    ldr x14, [x13]
    str x14, [x9, #{{Anchor.handlers}}]
    str xzr, [x13]
    mov x14, #1
    str x14, [x9, #{{Anchor.wasReentrant}}]
.Lrbt_link_finish:
    adrp x13, .Lrbt_active
    add x13, x13, :lo12:.Lrbt_active
    str x9, [x13]
    str x9, [x11]
    sub x11, x22, #{{allocOff}}
    ldr x20, [x11]
    ldp x29, x30, [sp], #32
    ret

// End the entry. Does nothing if x22 is not the library's heap base.
.p2align 4
__rbt_leave:
    adrp x9, .Lrbt_window
    add x9, x9, :lo12:.Lrbt_window
    add x9, x9, #1, lsl #12
    cmp x9, x22
    b.ne .Lrbt_left
    adrp x10, .Lrbt_active
    add x10, x10, :lo12:.Lrbt_active
    ldr x9, [x10]
    ldr x11, [x9, #{{Anchor.next}}]
    sub x12, x22, #{{rootsOff}}
    str x11, [x12]
    sub x12, x22, #{{allocOff}}
    str x20, [x12]
    ldr x11, [x9, #{{Anchor.wasReentrant}}]
    cbnz x11, .Lrbt_leave_reentrant
    sub x12, x22, #{{exnOff}}
    str xzr, [x12]
    sub x12, x22, #{{handlersOff}}
    str xzr, [x12]
    str xzr, [x10]
    b .Lrbt_release_all
.Lrbt_leave_reentrant:
    ldr x11, [x9, #{{Anchor.exnValue}}]
    sub x12, x22, #{{exnOff}}
    str x11, [x12]
    str xzr, [x9, #{{Anchor.exnValue}}]
    ldr x11, [x9, #{{Anchor.handlers}}]
    sub x12, x22, #{{handlersOff}}
    str x11, [x12]
    ldr x9, [x9, #{{Anchor.prevActive}}]
    str x9, [x10]
    cbz x9, .Lrbt_leave_reent_done
    ldr x11, [x9, #{{Anchor.rootHead}}]
    sub x12, x22, #{{rootsOff}}
    ldr x13, [x12]
    cmp x13, x11
    b.eq .Lrbt_leave_reent_done
.Lrbt_leave_find:
    add x12, x13, #{{Anchor.next}}
    ldr x13, [x12]
    cmp x13, x11
    b.ne .Lrbt_leave_find
    ldr x13, [x9, #{{Anchor.next}}]
    str x13, [x12]
    sub x12, x22, #{{rootsOff}}
    ldr x13, [x12]
    str x13, [x9, #{{Anchor.next}}]
    str x11, [x12]
.Lrbt_leave_reent_done:
    adrp x10, .Lrbt_lock_depth
    add x10, x10, :lo12:.Lrbt_lock_depth
    ldr x11, [x10]
    sub x11, x11, #1
    str x11, [x10]
.Lrbt_left:
    ret

// Park the running entry and release the lock. Returns token in x0 (0 if not heap).
.p2align 4
__rbt_suspend:
    adrp x9, .Lrbt_window
    add x9, x9, :lo12:.Lrbt_window
    add x9, x9, #1, lsl #12
    cmp x9, x22
    b.ne .Lrbt_no_heap
    stp x29, x30, [sp, #-32]!
    mov x29, sp
    adrp x10, .Lrbt_active
    add x10, x10, :lo12:.Lrbt_active
    ldr x9, [x10]
    str x9, [sp, #16]
    sub x11, x22, #{{allocOff}}
    str x20, [x11]
    sub x11, x22, #{{exnOff}}
    ldr x12, [x11]
    str x12, [x9, #{{Anchor.exnValue}}]
    str xzr, [x11]
    sub x11, x22, #{{rootsOff}}
    ldr x12, [x11]
    str x12, [x9, #{{Anchor.rootHead}}]
    sub x11, x22, #{{handlersOff}}
    ldr x12, [x11]
    str x12, [x9, #{{Anchor.handlers}}]
    str xzr, [x11]
    adrp x11, .Lrbt_lock_depth
    add x11, x11, :lo12:.Lrbt_lock_depth
    ldr x12, [x11]
    str x12, [x9, #{{Anchor.savedDepth}}]
    str xzr, [x10]
    bl .Lrbt_release_all
    ldr x0, [sp, #16]
    ldp x29, x30, [sp], #32
    ret
.Lrbt_no_heap:
    mov x0, #0
    ret

// Retake the lock after foreign call or blocking wait. Input: x0 = token (0 = no-op).
.p2align 4
__rbt_resume:
    cbz x0, .Lrbt_resumed
    stp x29, x30, [sp, #-32]!
    mov x29, sp
    str x0, [sp, #16]
    bl .Lrbt_acquire
    ldr x9, [sp, #16]
    ldr x10, [x9, #{{Anchor.savedDepth}}]
    adrp x11, .Lrbt_lock_depth
    add x11, x11, :lo12:.Lrbt_lock_depth
    str x10, [x11]
    ldr x11, [x9, #{{Anchor.rootHead}}]
    sub x12, x22, #{{rootsOff}}
    ldr x13, [x12]
    cmp x13, x11
    b.eq .Lrbt_at_head
.Lrbt_find:
    add x12, x13, #{{Anchor.next}}
    ldr x13, [x12]
    cmp x13, x11
    b.ne .Lrbt_find
    ldr x13, [x9, #{{Anchor.next}}]
    str x13, [x12]
    sub x12, x22, #{{rootsOff}}
    ldr x13, [x12]
    str x13, [x9, #{{Anchor.next}}]
    str x11, [x12]
.Lrbt_at_head:
    ldr x10, [x9, #{{Anchor.exnValue}}]
    sub x11, x22, #{{exnOff}}
    str x10, [x11]
    str xzr, [x9, #{{Anchor.exnValue}}]
    ldr x10, [x9, #{{Anchor.handlers}}]
    sub x11, x22, #{{handlersOff}}
    str x10, [x11]
    adrp x11, .Lrbt_active
    add x11, x11, :lo12:.Lrbt_active
    str x9, [x11]
    sub x11, x22, #{{allocOff}}
    ldr x20, [x11]
    ldp x29, x30, [sp], #32
.Lrbt_resumed:
    ret

// Release the shared-heap gate while blocking (intrinsic rbt_heap_leave).
// Returns opaque token in x0 (Abi.ret ()).
.p2align 4
{{heapLeave}}:
    stp x29, x30, [sp, #-16]!
    mov x29, sp
    bl __rbt_suspend
    cbz x0, .Lrbt_heap_left
    mov x22, x0
    mov x20, #0
.Lrbt_heap_left:
    ldp x29, x30, [sp], #16
    ret

// Re-acquire the shared-heap gate after blocking (intrinsic rbt_heap_reenter).
// Input: x8 (inlineResult) = token from __rbt_heap_leave (0 = no-op).
.p2align 4
{{heapReenter}}:
    cbz x8, .Lrbt_heap_reentered
    adrp x22, .Lrbt_window
    add x22, x22, :lo12:.Lrbt_window
    add x22, x22, #1, lsl #12
    mov x0, x8
    b __rbt_resume
.Lrbt_heap_reentered:
    ret
"""

/// heapBytes is the size of *each* semispace. The initializer reserves a header
/// page before the heap and puts its cleaner and strong root tables at the end.
let private emitX64 (windows: bool) (heapBytes: int) (literalBytes: int) : string =
    if heapBytes <= 0 then invalidArg "heapBytes" "Expected a positive semispace size"
    let tables = Stubs.KernelWindow.standard
    let total =
        NativeHeapWindow.totalBytes 4096L (int64 literalBytes) (int64 heapBytes)
        + Stubs.KernelWindow.tableBytes tables
    if total > int64 System.Int32.MaxValue then
        invalidArg "heapBytes" "Shared library heap window exceeds the x64 small code model"
    // <main> is generated with the compiler's Abi.arg 0 (like gcGlue),
    // independent of the library's target format and each foreign export ABI.
    let contextArg =
        match Js.Asm.Abi.arg 0 with
        | Js.Asm.Machine.Reg.R7 -> "%rdi"
        | Js.Asm.Machine.Reg.R1 -> "%rcx"
        | _ -> failwith "Shared library entry requires an x64 backend"
    let mainStack = 8 + Js.Asm.Abi.shadowSpace ()
    let context = -Js.IR.RuntimeContextLayout.ContextSize
    let alloc = Context.disp Context.AllocPtr
    let entry = Context.disp Context.EntryRBP
    let exn = Context.disp Context.ExceptionValue
    let handlers = Context.disp Context.ExceptionHandlerChain
    let roots = Context.disp Context.GcRootSpillBase
    let literals = SharedObject.symbol AotFrontDoor.HeapLiteralsSymbol
    // Compiled code reaches these through CallExternalSym, hence the generated labels.
    let heapLeave = SharedObject.symbol "__rbt_heap_leave"
    let heapReenter = SharedObject.symbol "__rbt_heap_reenter"
    let init = SharedObject.symbol "rt_heap_window_init"
    let main = SharedObject.symbol AotFrontDoor.EntrySymbol
    // Thread identity: fast, zero-syscall TLS self-pointer.
    //   ELF (glibc, musl, RBT-OS rbt_pal_tls_t): %fs:0
    //   Win64 PE (Windows, Wine, ReactOS, RBT-OS NT): %gs:0x30 (TEB.NtTib.Self)
    // Slow path when TLS self-pointer is 0: NEVER map to a shared constant like 1!
    // Instead resolve a unique OS thread ID (SYS_gettid on Linux, GetCurrentThreadId on Win64)
    // and tag as (tid << 1) | 1 so it is strictly non-zero, unique per thread, and can never
    // collide with any aligned TLS/TEB pointer (low bit 0). Trap (ud2) if TID resolution fails.
    let loadTid =
        if windows then "movq %gs:0x30, %r8"
        else "movq %fs:0, %r8"
    let tidSlow =
        if windows then
            """    # TEB self-pointer (%gs:0x30) is 0: resolve unique OS TID via GetCurrentThreadId().
    # RSP is 8 mod 16 at .Lrbt_acquire entry; subq $40 gives 16-byte alignment + 32B Win64 shadow space.
    subq $40, %rsp
    callq GetCurrentThreadId
    addq $40, %rsp
    movl %eax, %eax
    testq %rax, %rax
    je .Lrbt_tid_fail
    leaq 1(%rax,%rax,1), %r8
    jmp .Lrbt_acquire_with_tid
.Lrbt_tid_fail:
    ud2"""
        else
            """    # TLS self-pointer (%fs:0) is 0: resolve unique OS TID via SYS_gettid (186).
    # Tag as (tid << 1) | 1 so it is strictly non-zero, unique per thread,
    # and can NEVER collide with any aligned %fs:0 pointer (low bit 0).
    movl $186, %eax
    syscall
    testq %rax, %rax
    jle .Lrbt_tid_fail
    leaq 1(%rax,%rax,1), %r8
    jmp .Lrbt_acquire_with_tid
.Lrbt_tid_fail:
    ud2"""
    let acquireSlow =
        if windows then
            """    # Phase 1: short adaptive spin to avoid OS calls for brief critical sections.
    movl $64, %ecx
.Lrbt_win_spin:
    pause
    movl .Lrbt_lock_state(%rip), %eax
    testl %eax, %eax
    jne .Lrbt_win_spin_next
    movl $1, %edx
    lock cmpxchgl %edx, .Lrbt_lock_state(%rip)
    je .Lrbt_acquired
.Lrbt_win_spin_next:
    decl %ecx
    jne .Lrbt_win_spin
    # Phase 2: OS scheduler yield (SwitchToThread, escalating to Sleep(1) under sustained
    # contention or priority inversion so lower-priority lock holders always make progress).
    # Preserves R8 (myTid) and R9 (yield count) with 16-byte stack alignment + 32B Win64 shadow space.
    xorl %r9d, %r9d
.Lrbt_win_yield_loop:
    pushq %r8
    pushq %r9
    subq $40, %rsp
    cmpl $8, %r9d
    jae .Lrbt_win_sleep
    callq SwitchToThread
    testl %eax, %eax
    jne .Lrbt_win_yield_done
.Lrbt_win_sleep:
    movl $1, %ecx
    callq Sleep
.Lrbt_win_yield_done:
    addq $40, %rsp
    popq %r9
    popq %r8
    incl %r9d
    xorl %eax, %eax
    movl $1, %edx
    lock cmpxchgl %edx, .Lrbt_lock_state(%rip)
    je .Lrbt_acquired
    jmp .Lrbt_win_yield_loop"""
        else
            """    # Phase 1: short adaptive spin to avoid syscalls for brief critical sections.
    movl $64, %ecx
.Lrbt_spin:
    pause
    movl .Lrbt_lock_state(%rip), %eax
    testl %eax, %eax
    jne .Lrbt_spin_next
    movl $1, %edx
    lock cmpxchgl %edx, .Lrbt_lock_state(%rip)
    je .Lrbt_acquired
.Lrbt_spin_next:
    decl %ecx
    jne .Lrbt_spin
    # Phase 2: Drepper 3-state futex mutex (state = 2 signals waiting threads).
.Lrbt_futex_loop:
    movl $2, %eax
    xchgl %eax, .Lrbt_lock_state(%rip)
    testl %eax, %eax
    je .Lrbt_acquired
    # SYS_futex(202, &lock_state, FUTEX_WAIT_PRIVATE=128, 2, NULL). Preserves R8 (myTid).
    movl $202, %eax
    leaq .Lrbt_lock_state(%rip), %rdi
    movl $128, %esi
    movl $2, %edx
    xorl %r10d, %r10d
    syscall
    cmpq $-38, %rax
    jne .Lrbt_futex_loop
    # Non-Linux fallback (-ENOSYS): bounded pause backoff.
    movl $16, %ecx
.Lrbt_enosys_pause:
    pause
    decl %ecx
    jne .Lrbt_enosys_pause
    jmp .Lrbt_futex_loop"""
    let releaseWake =
        if windows then
            "    ret"
        else
            """    cmpl $2, %eax
    je .Lrbt_wake
    ret
.Lrbt_wake:
    # SYS_futex(202, &lock_state, FUTEX_WAKE_PRIVATE=129, 1). Preserves R8.
    movl $202, %eax
    leaq .Lrbt_lock_state(%rip), %rdi
    movl $129, %esi
    movl $1, %edx
    syscall
    ret"""
    // LOCK. A re-entrant SMP mutex serialises managed code across OS threads:
    //   .Lrbt_lock_state: 0 = unlocked, 1 = locked (no waiters), 2 = locked (waiters).
    //   .Lrbt_lock_owner: current owner's TLS self-pointer (or tagged OS TID; 0 when unlocked).
    //   .Lrbt_lock_depth: re-entrancy depth on the owner thread (0 when unlocked).
    // Fast path: 1 TLS load + owner check + 1 lock cmpxchgl (0 -> 1), zero syscalls.
    // Re-entrant entry on the same thread bumps depth without blocking and saves the
    // outer entry's active anchor, rootHead, exception value (kept rooted by the inner
    // anchor's bitmap frame), and handler chain.
    //
    // FIRST ACTIVATION (atomic initOnce). .Lrbt_init_state transitions 0 (uninit) ->
    // 1 (initializing) -> 2 (ready) via lock cmpxchgl while holding the heap lock,
    // guaranteeing rt_heap_window_init and <main> run exactly once even under an
    // 8-thread cold-start barrier race.
    //
    // ROOTS. The context has one chain of root frames for all threads. An entry's
    // segment is contiguous: its newest frame first, its anchor last. Frames pushed
    // inside an entry sit above its anchor; the running entry's segment is always at
    // the head, because compiled code pushes and pops there. Suspended segments stay
    // linked, so a collection by another thread updates their slots, and resume (or
    // re-entrant leave when inner suspended) splices its segment back to the head.
    $$"""
.bss
.p2align 6
.Lrbt_lock_state:
    .zero 4
.p2align 3
.Lrbt_lock_owner:
    .zero 8
.Lrbt_lock_depth:
    .zero 8
.Lrbt_init_state:
    .zero 4
.p2align 6
.Lrbt_active:
    .zero 8
.p2align 12
.Lrbt_window:
    .zero {{total}}
.text
# Acquire the shared-heap lock (re-entrant per OS thread).
# Output: EAX = 0 on fresh acquire (depth = 1), 1 on re-entrant acquire (depth >= 2).
# Clobbers: RAX, RCX, RDX, RSI, RDI, R8, R9, R10, R11. Preserves RBX, RBP, R12-R15.
.p2align 4
.Lrbt_acquire:
    {{loadTid}}
    testq %r8, %r8
    je .Lrbt_tid_slow
.Lrbt_acquire_with_tid:
    cmpq %r8, .Lrbt_lock_owner(%rip)
    je .Lrbt_acquire_reentrant
    xorl %eax, %eax
    movl $1, %edx
    lock cmpxchgl %edx, .Lrbt_lock_state(%rip)
    jne .Lrbt_acquire_slow
.Lrbt_acquired:
    movq %r8, .Lrbt_lock_owner(%rip)
    movq $1, .Lrbt_lock_depth(%rip)
    xorl %eax, %eax
    ret
.Lrbt_acquire_reentrant:
    incq .Lrbt_lock_depth(%rip)
    movl $1, %eax
    ret
.Lrbt_tid_slow:
{{tidSlow}}
.Lrbt_acquire_slow:
{{acquireSlow}}

# Completely release the shared-heap lock and wake a sleeping waiter if contended.
# Clobbers: RAX, RCX, RDX, RSI, RDI, R10, R11. Preserves RBX, RBP, R8, R9, R12-R15.
.p2align 4
.Lrbt_release_all:
    movq $0, .Lrbt_lock_depth(%rip)
    movq $0, .Lrbt_lock_owner(%rip)
    xorl %eax, %eax
    xchgl %eax, .Lrbt_lock_state(%rip)
{{releaseWake}}

# Enter a managed export. Input: R14 = address of the entry's 16-aligned stack anchor.
# Output: R14 = heap base, R12 = allocation pointer. Preserves RBX, RBP, R13, R15.
.p2align 4
__rbt_enter:
    pushq %r14
    callq .Lrbt_acquire
    popq %r8
    leaq .Lrbt_window+4096(%rip), %r14
    movl %eax, %r9d
    # Atomic initOnce: 0 = uninit, 1 = initializing, 2 = ready.
    cmpl $2, .Lrbt_init_state(%rip)
    je .Lrbt_init_done
    xorl %eax, %eax
    movl $1, %ecx
    lock cmpxchgl %ecx, .Lrbt_init_state(%rip)
    je .Lrbt_do_init
    cmpl $2, %eax
    je .Lrbt_init_done
    # State is 1: if this same thread re-entered during <main>, the window is already laid out.
    testl %r9d, %r9d
    jne .Lrbt_init_done
.Lrbt_init_wait:
    pause
    cmpl $2, .Lrbt_init_state(%rip)
    jne .Lrbt_init_wait
    jmp .Lrbt_init_done
.Lrbt_do_init:
    movq %r8, .Lrbt_active(%rip)
    # RSP is 8 below a 16-byte boundary here, so 56 bytes align it.
    subq $56, %rsp
    leaq -4096(%r14), %rax
    movq %rax, (%rsp)
    movq ${{total}}, 8(%rsp)
    leaq {{literals}}(%rip), %rax
    movq %rax, 16(%rsp)
    movq ${{literalBytes}}, 24(%rsp)
    movq ${{tables.CleanerCap}}, 32(%rsp)
    movq ${{tables.RootCount}}, 40(%rsp)
    callq {{init}}
    addq $56, %rsp
    # Link this entry's anchor before <main>, which may allocate and collect.
    movq .Lrbt_active(%rip), %r8
    movq {{roots}}(%r14), %rcx
    movq %rcx, {{Anchor.next}}(%r8)
    movq $-1, {{Anchor.kind}}(%r8)
    movq %r8, {{Anchor.framePtr}}(%r8)
    movq ${{Anchor.exnValue}}, {{Anchor.baseOffset}}(%r8)
    movq $1, {{Anchor.slotCount}}(%r8)
    movq $1, {{Anchor.wordCount}}(%r8)
    movq $1, {{Anchor.bitmap}}(%r8)
    movq $0, {{Anchor.exnValue}}(%r8)
    movq $0, {{Anchor.handlers}}(%r8)
    movq $0, {{Anchor.prevActive}}(%r8)
    movq $0, {{Anchor.wasReentrant}}(%r8)
    movq %r8, {{roots}}(%r14)
    # <main> loads R12 from the context, syncs it back and restores its caller's R12
    # and R14. Clear EntryRBP so no pointer to a dead frame remains.
    leaq {{context}}(%r14), {{contextArg}}
    subq ${{mainStack}}, %rsp
    callq {{main}}
    addq ${{mainStack}}, %rsp
    movq $0, {{entry}}(%r14)
    movl $2, %eax
    xchgl %eax, .Lrbt_init_state(%rip)
    movq {{alloc}}(%r14), %r12
    ret
.Lrbt_init_done:
    # R8 = anchor, R14 = heapBase, R9 = reentrant (0 or 1).
    movq {{roots}}(%r14), %rcx
    movq %rcx, {{Anchor.next}}(%r8)
    movq $-1, {{Anchor.kind}}(%r8)
    movq %r8, {{Anchor.framePtr}}(%r8)
    movq ${{Anchor.exnValue}}, {{Anchor.baseOffset}}(%r8)
    movq $1, {{Anchor.slotCount}}(%r8)
    movq $1, {{Anchor.wordCount}}(%r8)
    movq $1, {{Anchor.bitmap}}(%r8)
    testl %r9d, %r9d
    jne .Lrbt_link_reentrant
    movq $0, {{Anchor.exnValue}}(%r8)
    movq $0, {{Anchor.handlers}}(%r8)
    movq $0, {{Anchor.prevActive}}(%r8)
    movq $0, {{Anchor.wasReentrant}}(%r8)
    jmp .Lrbt_link_finish
.Lrbt_link_reentrant:
    # Save outer entry's active anchor, rootHead, exception (kept rooted by this anchor's
    # bitmap frame) and handler chain; inner entry runs with clean exception state.
    movq .Lrbt_active(%rip), %rax
    movq %rax, {{Anchor.prevActive}}(%r8)
    testq %rax, %rax
    je .Lrbt_reent_no_prev
    movq %rcx, {{Anchor.rootHead}}(%rax)
.Lrbt_reent_no_prev:
    movq {{exn}}(%r14), %rcx
    movq %rcx, {{Anchor.exnValue}}(%r8)
    movq {{handlers}}(%r14), %rcx
    movq %rcx, {{Anchor.handlers}}(%r8)
    movq $1, {{Anchor.wasReentrant}}(%r8)
    movq $0, {{exn}}(%r14)
    movq $0, {{handlers}}(%r14)
.Lrbt_link_finish:
    movq %r8, .Lrbt_active(%rip)
    movq %r8, {{roots}}(%r14)
    movq {{alloc}}(%r14), %r12
    ret

# End the entry. Does nothing if R14 is not the library's heap base.
.p2align 4
__rbt_leave:
    leaq .Lrbt_window+4096(%rip), %rax
    cmpq %rax, %r14
    jne .Lrbt_left
    movq .Lrbt_active(%rip), %rax
    movq {{Anchor.next}}(%rax), %rcx
    movq %rcx, {{roots}}(%r14)
    movq %r12, {{alloc}}(%r14)
    cmpq $0, {{Anchor.wasReentrant}}(%rax)
    jne .Lrbt_leave_reentrant
    movq $0, {{exn}}(%r14)
    movq $0, {{handlers}}(%r14)
    movq $0, .Lrbt_active(%rip)
    jmp .Lrbt_release_all
.Lrbt_leave_reentrant:
    movq {{Anchor.exnValue}}(%rax), %rcx
    movq %rcx, {{exn}}(%r14)
    movq $0, {{Anchor.exnValue}}(%rax)
    movq {{Anchor.handlers}}(%rax), %rcx
    movq %rcx, {{handlers}}(%r14)
    movq {{Anchor.prevActive}}(%rax), %rax
    movq %rax, .Lrbt_active(%rip)
    testq %rax, %rax
    je .Lrbt_leave_reent_done
    movq {{Anchor.rootHead}}(%rax), %rdx
    leaq {{roots}}(%r14), %rsi
    movq (%rsi), %rcx
    cmpq %rdx, %rcx
    je .Lrbt_leave_reent_done
.Lrbt_leave_find:
    leaq {{Anchor.next}}(%rcx), %rsi
    movq (%rsi), %rcx
    cmpq %rdx, %rcx
    jne .Lrbt_leave_find
    movq {{Anchor.next}}(%rax), %rcx
    movq %rcx, (%rsi)
    movq {{roots}}(%r14), %rcx
    movq %rcx, {{Anchor.next}}(%rax)
    movq %rdx, {{roots}}(%r14)
.Lrbt_leave_reent_done:
    decq .Lrbt_lock_depth(%rip)
.Lrbt_left:
    ret

# Before a foreign call or blocking wait: park the running entry and release the lock.
# Returns the token for __rbt_resume in RAX, or 0 when R14 is not the library's heap.
.p2align 4
__rbt_suspend:
    leaq .Lrbt_window+4096(%rip), %rax
    cmpq %rax, %r14
    jne .Lrbt_no_heap
    movq .Lrbt_active(%rip), %r8
    movq %r12, {{alloc}}(%r14)
    # The anchor is a root frame, so the parked exception value stays a root.
    movq {{exn}}(%r14), %rcx
    movq %rcx, {{Anchor.exnValue}}(%r8)
    movq {{roots}}(%r14), %rcx
    movq %rcx, {{Anchor.rootHead}}(%r8)
    movq {{handlers}}(%r14), %rcx
    movq %rcx, {{Anchor.handlers}}(%r8)
    movq .Lrbt_lock_depth(%rip), %rcx
    movq %rcx, {{Anchor.savedDepth}}(%r8)
    # A callback starts without handlers: its uncaught throw traps instead of
    # unwinding through the foreign frames to one of ours.
    movq $0, {{exn}}(%r14)
    movq $0, {{handlers}}(%r14)
    movq $0, .Lrbt_active(%rip)
    callq .Lrbt_release_all
    movq %r8, %rax
    ret
.Lrbt_no_heap:
    xorl %eax, %eax
    ret

# After a foreign call or blocking wait: RAX = the token. Retakes the lock, restores
# the entry and loads R12 from the context; with token 0 it changes nothing.
.p2align 4
__rbt_resume:
    testq %rax, %rax
    je .Lrbt_resumed
    pushq %rax
    callq .Lrbt_acquire
    popq %rax
    movq {{Anchor.savedDepth}}(%rax), %rcx
    movq %rcx, .Lrbt_lock_depth(%rip)
    # RSI = the link that points at this segment's newest frame: the head itself,
    # or the next word of a frame of another segment parked above it.
    movq {{Anchor.rootHead}}(%rax), %rdx
    leaq {{roots}}(%r14), %rsi
    movq (%rsi), %rcx
    cmpq %rdx, %rcx
    je .Lrbt_at_head
.Lrbt_find:
    leaq {{Anchor.next}}(%rcx), %rsi
    movq (%rsi), %rcx
    cmpq %rdx, %rcx
    jne .Lrbt_find
    # Cut [newest frame .. anchor] out and put it above the previous head.
    movq {{Anchor.next}}(%rax), %rcx
    movq %rcx, (%rsi)
    movq {{roots}}(%r14), %rcx
    movq %rcx, {{Anchor.next}}(%rax)
    movq %rdx, {{roots}}(%r14)
.Lrbt_at_head:
    # A collection may have moved the exception object and updated its word.
    movq {{Anchor.exnValue}}(%rax), %rcx
    movq %rcx, {{exn}}(%r14)
    movq $0, {{Anchor.exnValue}}(%rax)
    movq {{Anchor.handlers}}(%rax), %rcx
    movq %rcx, {{handlers}}(%r14)
    movq %rax, .Lrbt_active(%rip)
    movq {{alloc}}(%r14), %r12
.Lrbt_resumed:
    ret

# Release the shared-heap gate while blocking (intrinsic rbt_heap_leave).
# Returns opaque token in RAX (0 if heap was not active) and switches R14 to the
# entry's private anchor so no shared-heap reads happen while left.
.p2align 4
{{heapLeave}}:
    callq __rbt_suspend
    testq %rax, %rax
    je .Lrbt_heap_left
    movq %rax, %r14
    xorl %r12d, %r12d
.Lrbt_heap_left:
    ret

# Re-acquire the shared-heap gate after blocking (intrinsic rbt_heap_reenter).
# Input: RAX = token from __rbt_heap_leave (0 = no-op).
.p2align 4
{{heapReenter}}:
    testq %rax, %rax
    je .Lrbt_heap_reentered
    movq %rax, %rcx
    leaq .Lrbt_window+4096(%rip), %rax
    movq %rax, %r14
    movq %rcx, %rax
    jmp __rbt_resume
.Lrbt_heap_reentered:
    ret
"""

let emitForArch (arch: Js.Asm.Target.Arch) (windows: bool) (heapBytes: int) (literalBytes: int) : string =
    match arch with
    | Js.Asm.Target.Arm64 -> emitArm64 windows heapBytes literalBytes
    | Js.Asm.Target.X64 -> emitX64 windows heapBytes literalBytes
    | other -> failwithf "SharedRuntime: unsupported target architecture %A" other

let emit (windows: bool) (heapBytes: int) (literalBytes: int) : string =
    emitForArch Js.Asm.Target.X64 windows heapBytes literalBytes
