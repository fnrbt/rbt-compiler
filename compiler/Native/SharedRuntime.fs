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
