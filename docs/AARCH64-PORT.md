# AArch64 port: design contract

Status: in progress on branch `multiplatform-aarch64`. Targets: x64 (Linux, the
reference platform) and AArch64 (macOS on Apple silicon first; Linux arm64 should
follow from the same code). Test machine: `ssh mac` (Apple M1, macOS 27, 8 cores, 16 GB).

## Strategy: x64 semantics, per-target encoding

The emitters (LowCodeGen, FSharpCodeGen, js/Compile, BaselineV4, wasm Baseline*)
are written against x64: `Reg.RAX`, two-address ALU ops, flags, `push`/`call`,
frames with the return address at `[rbp+8]`. Rewriting ~30k lines of emitters
against a new abstract ISA is not tractable in one step, so:

* Every encoder function in `Js.Asm` (`Encoding.X64.*`, `X64Codec.*`,
  `CodeBuffer` members, `IBackend`) **keeps the x64 meaning of its name** and
  chooses the encoding from `Target.current`. On AArch64 it emits the AArch64
  sequence with the same architectural effect (registers, memory, and the
  modelled flags below).
* Emitters stay x64-shaped. Their porting work is: remove raw x64 bytes, remove
  hard-coded instruction sizes/offsets, route native crossings through
  `NativeAbi`, and route patching through `CodePatch`.
* `Target.current` defaults to the process architecture; `RBT_TARGET_ARCH=arm64`
  (or `Target.withTarget`) switches encoding for cross-target encoder tests.
  Code that runs must match the process.

This is a deliberate first step: correct and complete before fast. Native
AArch64 lowering (three-address ops, no flag emulation) can replace the hot
paths later, behind the same `Target` switch.

## Files

| File | Role |
|---|---|
| `compiler/Asm/Target.fs` | `Target.current`, `isArm64()`, `withTarget`, OS flags |
| `compiler/Asm/Arm64Asm.fs` | raw A64 encoders on ints (verified against clang: `tools/arm64/arm64-encoding-vectors.fsx`), register map, `Cond.ofX64`, PC-relative patching |
| `compiler/Asm/CodePatch.fs` | target-neutral patching: `patchRel32`, `readRel32`, `patchImm64`, `readImm64`, `movImm64Size` |
| `compiler/Asm/NativeAbi.fs` | `jitCallable` (JIT → native) and `nativeCallable` (native → JIT) |
| `tools/arm64/mac-run.sh` | sync + build + run on the Mac |

## Register map (fixed; `Arm64Asm.Regs.ofX64`)

| x64 | A64 | | x64 | A64 |
|---|---|---|---|---|
| RAX | x8 | | R8 | x4 |
| RCX | x3 | | R9 | x5 |
| RDX | x2 | | R10 | x9 |
| RBX | x19 | | R11 | x10 |
| RSP | **x28** (emulated SP, "SSP") | | R12 | x20 |
| RBP | x29 (FP) | | R13 | x21 |
| RSI | x1 | | R14 | x22 |
| RDI | x0 | | R15 | x23 |

* Caller-saved x64 regs → AAPCS64 caller-saved; callee-saved → callee-saved. A
  native call therefore clobbers/preserves the same logical set on both targets.
* SysV arg regs RDI,RSI,RDX,RCX,R8,R9 → x0..x5 (the AAPCS64 arg regs, in order).
* XMMn → Vn (n < 16). Only XMM0/XMM1 are used today.
* **Reserved for encoder sequences, never mapped:** x16 (IP0), x17 (IP1),
  x15, x14; v16, v17. Emitters never name them; an encoder may clobber them.
* x18 is the platform register (macOS): never touched. x24–x27, x11–x13 unused
  (free for future native allocation). x30 = LR, clobbered by native calls.

## Stack: x28 is the x64 stack pointer

The real `sp` must stay 16-byte aligned whenever it is used as a base, and
signal handlers / the kernel push frames below `sp`. JIT code needs an 8-byte
granular `push`/`pop` and a return address on the stack. So:

* x64 `RSP` maps to **x28** ("shadow SP"). All x64 stack operations act on x28.
* **Invariant:** `sp <= x28` and `sp` is 16-aligned at every instruction boundary.
  Every encoder that *decreases or arbitrarily writes* RSP ends with
  `and sp, x28, #~15` (`Arm64Asm.andImm true 31 28 0xFFFFFFFFFFFFFFF0UL`).
  Increases (pop, `add rsp, n`) need no fixup (a lower `sp` is always safe).
* `push r` = `str r, [x28, #-8]!` + sp fixup. `pop r` = `ldr r, [x28], #8`.
* `call` (rel32, reg, or `[mem]`) is emulated so the callee sees x64 layout
  (`[rsp]` = return address = address right after the call sequence):
  ```
  adr  x16, after          ; after = end of this sequence
  str  x16, [x28, #-8]!
  and  sp, x28, #~15
  b    target | br xN      ; last 4 bytes = rel32 site for direct calls
  after:
  ```
* `ret` = `ldr x16, [x28], #8` ; `br x16`. `ret imm16` also adds imm16 to x28.
* `leave` = `mov x28, x29 (+ sp fixup)` ; `ldr x29, [x28], #8`.
* Frame layout (`JitConvention.Frame`) is therefore unchanged: `[rbp+8]` =
  return address, `[rbp+16..]` = caller-pushed slots.

## Flags model

AArch64 NZCV stand in for x64 flags: **ZF↔Z, SF↔N, OF↔V, CF↔NOT C**, which is
exactly right after `cmp`/`sub` (x64 CF is a borrow, A64 C is NOT borrow). The
x64 condition nibble (low 4 bits of Jcc/SETcc/CMOVcc) is the portable
condition; `Arm64Asm.Cond.ofX64` maps it (B→LO, AE→HS, BE→LS, A→HI, O→VS,
P→VS, NP→VC, …).

Encoders model flags as follows (anything not listed: flags **undefined** after it):

| x64 op | A64 | flags valid for |
|---|---|---|
| `cmp`, `sub` (reg/imm, 32/64) | `subs` | all conditions |
| `add` | `adds` | Z,S,O (signed conds, `jo`). **NOT** carry (B/AE/BE/A are inverted vs x64) |
| `neg` | `negs` | Z,S,O |
| `test`, `and` | `ands`/`tst` | Z,S (C=V=0 as on x64, but then x64 CF=0 maps to C=1: **B/BE/A/AE invalid**) |
| `or`, `xor` | `orr`/`eor` + `tst d,d` | Z,S only |
| `imul` (forms that existing code follows with `jo`) | `smull`/`smulh` + compare + `ccmp` to set V | O only |
| `inc`/`dec` | `adds`/`subs #1` | Z,S,O (x64 leaves CF untouched: don't rely on CF) |
| `ucomisd`/`comisd` | `fcmp a,b` ; `fccmp a,b,#0b0101,vc` | after the fix-up, unordered = Z=1,C=0,V=1, i.e. x64 ZF=PF=CF=1: **every x64 float-compare condition (A, AE, B, BE, E, NE, P, NP) maps unchanged** |
| `bt` | `tst` of the bit, then flags arranged so B/AE (CF) work | CF only |

Emitter rules that follow: never consume B/AE/BE/A after `add`/`test`/logical
ops; never consume P/NP except after a float compare; don't keep flags live
across an instruction not in the table (e.g. shifts, `lea`, `mov`).

## Branches and patch sites

* Short (x64 rel8) branches → single `b`/`b.cond` (±1 MiB / ±128 MiB; plenty).
* Near (rel32) `jmp` → `b` (±128 MiB). Near `jcc` → `b.!cc +8 ; b target`
  (8 bytes, ±128 MiB) — so long conditional branches never run out of range.
* **rel32 site:** the position of the *last 4 bytes* of a long branch/call/jump
  sequence; `rel = target - (site + 4)` on both targets (on A64 the last word
  is the `b`/`bl` whose offset is relative to itself, and `CodePatch` converts).
  So x64-era code that computes `site = position - 4` and `rel = target - (site+4)`
  keeps working; **the write must go through `CodePatch.patchRel32`** (or
  `CodeBuffer.PatchRel32`), never `PatchInt32`/`BinaryPrimitives`.
* Absolute 64-bit immediates (`movImm64`, `MovImm64`, `EmitMovAddrSlot`) are
  always the fixed 16-byte `movz/movk×3` on A64 so they stay patchable:
  `CodePatch.patchImm64 code instrStart value` (`instrStart` = start of the
  instruction, not of the immediate field).
* Never hard-code instruction lengths (`appendSizedBytes 2 (...)`, `pos + 2`,
  `JmpRel32Size = 5`). Take `.Length` of the encoded bytes, or the `IBackend`
  sizes.
* All A64 code positions are multiples of 4. Padding is `nop` words; any data
  embedded in code must keep 4-byte (8 for 64-bit data loaded with `ldr`) alignment.
* Runtime patching of live code (`JitCompiler.TryPatchExecAddress`, IC patching)
  must (a) build the new bytes with `CodePatch`/encoders, (b) write whole
  aligned 4-byte words, (c) flush the I-cache for the exec range.

## Native boundary (`NativeAbi`)

JIT code calls everything with the emulated x64 `call`. That is the C ABI on x64
but not on AArch64, so **every crossing goes through an adapter**:

* `NativeAbi.jitCallable target` — wrap a native/.NET-unmanaged function address
  (libm, `Marshal.GetFunctionPointerForDelegate`, `NativeLibrary.GetExport`, …)
  before JIT code calls it, directly, through an import slot, or through a table.
  A64 thunk: `blr` the target with x0..x5 already in place (SysV stack args 7, 8
  → x6, x7), then `mov x8, x0` (RAX), `mov x2, x1` (RDX), emulated `ret`.
* `NativeAbi.nativeCallable entry` — wrap a JIT entry before native/.NET code
  calls it (`Marshal.GetDelegateForFunctionPointer`, `createDelegate`,
  `JitCompiler.Compile*`, callbacks handed to native code). A64 adapter: save
  x19–x29, x30, d8–d15 on `sp`; `x28 := sp`; emulated `call entry`; then
  `mov x0, x8` / `mov x1, x2`; restore; `ret`.
* x64: both are the identity, so x64 output is byte-for-byte unchanged.
* Values that are snapshotted (import slots, baked addresses) must stay
  resolvable on reload: the thunk address is process-local unless thunks live
  in a fixed-address region (runtime owner decides; snapshots may be disabled
  on arm64 at first, but must not regress on x64).

## Semantics the A64 encoders must reproduce exactly

* `cvttsd2si` (32 and 64): x64 "integer indefinite" (`0x80000000` /
  `0x8000000000000000`) on NaN and out of range; A64 `fcvtzs` saturates and maps
  NaN to 0, so encoders add the fix-up.
* `minsd`/`maxsd`: return the *second* operand when either is NaN or both are
  zero (use `fcmp` + `fcsel` with MI / GT, not `fmin`/`fmax`).
* `idiv`/`div` (`cqo; idiv r`, RDX:RAX): `sdiv` + `msub`. A64 never traps:
  divide-by-zero gives 0 and `MIN/-1` gives MIN. Emitters that relied on a
  SIGFPE must check explicitly.
* Partial-register writes (`setcc`, 8/16-bit `mov`): x64 keeps the upper bits;
  emulate with `bfi` where the upper bits are observable.
* `shl/shr/sar r, cl` → `lslv/lsrv/asrv` with RCX (x3); masking matches.
* Memory ordering: x64 is TSO, A64 is weak. `lock`-prefixed ops/`xchg` → LSE
  `*al` forms (`casal`, `ldaddal`, `swpal`); `mfence` → `dmb ish`. Atomic loads
  / stores that were plain `mov` on x64 (wasm atomics, cross-thread flags that
  publish data) must use `ldar`/`stlr` on A64 (via dedicated encoders).
* `rdtsc` → `mrs cntvct_el0`; `pause` → `yield`; `int3` → `brk #0`;
  `ud2` → `udf`.

## OS layer (macOS)

* Executable memory: `MAP_JIT` + `pthread_jit_write_protect_np` (per-thread
  W^X toggle) or a dual mapping; after writing code, `sys_icache_invalidate`
  (Linux arm64: `dc cvau`/`ic ivau` sequence).
* Fixed addresses used by the JIT (0x4600_0000_0000 code, 0x5000_0000_0000
  heap, 0x5300_0000_0000 tables) are within the macOS arm64 user VA; verify.
* Stack bounds: `pthread_get_stackaddr_np`/`pthread_get_stacksize_np`, not
  `pthread_getattr_np`.
* `memfd_create` does not exist; `shm_open` names must be short (≤ 31 chars) and
  unlinked after mapping.

## Building and testing

* Linux (x64 reference): every change must keep the x64 suite green, and x64
  machine code byte-identical (the encoders' x64 branches are untouched).
  Build into your own artifacts dir so parallel builds don't collide:
  `dotnet build test-cps/Test.fsproj -c Release --artifacts-path <dir>`.
* Mac (arm64): `tools/arm64/mac-run.sh <slot> [cmd]` syncs to
  `mac:~/rbt-port/<slot>`, builds under a Mac-wide lock, runs `cmd` (default:
  the test-cps suite).
* Encoder unit tests: `test-cps/Arm64EncodingTests.fs` (vectors cross-checked with
  clang on the Mac).

## Known hazards / audit checklist for emitter owners

1. Raw x64 byte literals (`[| 0x48uy; ... |]`, `buf.Emit([| 0xE9uy ... |])`,
   `EmitByte 0x..`) → named encoders (add to your section of `X64Codec.fs`).
2. Hard-coded sizes / intra-instruction offsets → `.Length`, `CodePatch`.
3. Code scanning / decoding of emitted x64 bytes → record positions at emit time.
4. Native call targets → `NativeAbi.jitCallable`; JIT entries called from .NET →
   `NativeAbi.nativeCallable`.
5. Flag consumers outside the table above (CF after add/test, PF after integer ops).
6. Reliance on `idiv` traps, on `cvttsd2si` indefinite, on TSO.
7. Stack alignment logic for native calls (x64 aligns RSP to 16 before calling
   C): harmless on A64 (the thunk runs on the real, already aligned `sp`), keep it.
