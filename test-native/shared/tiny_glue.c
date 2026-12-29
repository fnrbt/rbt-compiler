// Linked into tiny.dll: the C functions that Tiny.fs calls through win64: intrinsics.
#include "tiny.h"

i64 tiny_weigh(i64 x, i64 y); // public export of Tiny.fs

// The mix functions return a + 2b + 4c + 8d + 16e ..., or -1 if the caller
// misaligned the stack. They overwrite everything Win64 lets a callee
// overwrite: the 32-byte home area and all volatile registers.
#define BEGIN \
    "movq %rsp, %r10\n andl $15, %r10d\n cmpl $8, %r10d\n jne 1f\n" \
    "leaq (%rcx,%rdx,2), %rax\n leaq (%rax,%r8,4), %rax\n leaq (%rax,%r9,8), %rax\n"
#define STACK_ARG(offset, weight) \
    "imulq $" #weight ", " #offset "(%rsp), %r10\n addq %r10, %rax\n"
#define END \
    "movq $-1, %rcx\n" \
    "movq %rcx, 8(%rsp)\n movq %rcx, 16(%rsp)\n movq %rcx, 24(%rsp)\n movq %rcx, 32(%rsp)\n" \
    "movq %rcx, %rdx\n movq %rcx, %r8\n movq %rcx, %r9\n movq %rcx, %r10\n movq %rcx, %r11\n" \
    "pcmpeqd %xmm0, %xmm0\n pcmpeqd %xmm1, %xmm1\n pcmpeqd %xmm2, %xmm2\n" \
    "pcmpeqd %xmm3, %xmm3\n pcmpeqd %xmm4, %xmm4\n pcmpeqd %xmm5, %xmm5\n" \
    "retq\n" \
    "1: movq $-1, %rax\n retq\n"

__attribute__((naked)) i64 glue_mix5(i64 a, i64 b, i64 c, i64 d, i64 e) {
    __asm__(BEGIN STACK_ARG(40, 16) END);
}

__attribute__((naked)) i64 glue_mix8(i64 a, i64 b, i64 c, i64 d, i64 e, i64 f, i64 g, i64 h) {
    __asm__(BEGIN STACK_ARG(40, 16) STACK_ARG(48, 32) STACK_ARG(56, 64) STACK_ARG(64, 128) END);
}

i64 glue_via_export(i64 a, i64 b, i64 c, i64 d, i64 e, i64 f) {
    return tiny_weigh(a, b) + 2 * tiny_weigh(c, d) + 3 * tiny_weigh(e, f);
}

// The additions keep these from being tail calls.
i64 glue_reenter(Tiny *self, i64 depth, i64 x, i64 a, i64 b, i64 c) {
    return self->vtbl->nest(self, depth, x, a, b, c) + 1000;
}

i64 glue_call_hook(hook_fn hook, void *arg) {
    return hook(arg) + 1;
}
