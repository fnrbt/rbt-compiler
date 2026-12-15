# Backends: the target-neutral machine layer

Status: being introduced on branch `multiplatform-aarch64`. Targets: x64
(Linux; the reference) and AArch64 (macOS on Apple silicon first, Linux arm64
from the same code). AArch64 test box: `ssh mac` (M1, 16 GB).

## Why

Before this change the compiler had one backend and no backend boundary: every
code generator (LowCodeGen, FSharpCodeGen, js/Compile, BaselineV4, the wasm
baseline) wrote x64 directly — physical registers chosen for x64 instruction
constraints (RAX/RDX for idiv, CL for shifts), flags carried between
instructions, `push`/`call` frame tricks, raw opcode bytes, and branch
displacements computed by hand from x64 instruction lengths. This layer is the
boundary: emitters describe *what* to compute in a neutral model; one backend
per target decides *how*.

## Layers

```
emitters (LowCodeGen, FSharpCodeGen, js/Compile, BaselineV4, wasm/Baseline*)
   │  Machine types, Masm.* ops, Asm (labels), Abi roles, StructuredAsm (S trees)
   ▼
IMasm  (compiler/Asm/BackendInterface.fs) ── X64Masm   (own private x64 encoder)
                                          └─ Arm64Masm (on Arm64Asm.fs)
```

| File | Owns |
|---|---|
| `Machine.fs` | abstract `Reg` (R0..R15, SP, FP), `FReg`, `Width`, `Prec`, `Mem`, `Operand`, op enums, `Cmp`/`FCmp`, `TruncMode` |
| `Abi.fs` | per-target register file (abstract→physical), native call convention roles, stack granule |
| `BackendInterface.fs` | `Cond` (fused conditions), `Site`/`SiteKind`, `IMasm`; `IBackend` (thin handle: `Backend.current ()`) |
| `Masm.fs` | `Masm.current ()`, lowercase op shorthands, `Asm` label-based emitter, `ExternalSite` |
| `X64Masm.fs`, `Arm64Masm.fs` | the two backends |
| `Encoding.fs` | `CodeBuffer` (plain byte buffer); last `rex`/`modrm` helpers go with Jit's legacy AddrPatch writer |
| `Arm64Asm.fs` | raw A64 encoder library (clang-verified) — **backend-private** |

**Rule: emitters never use x64 encoder helpers or
`Js.Asm.Arm64Asm`, never write byte literals, never compute a displacement or
an instruction length.** When migration is complete those modules become
`internal` to the backends.

## Registers

`Machine.Reg` is an abstract file: `R0 R1 R2 R3 SP FP R6 … R15`. Abstract
registers have **no roles**. Each target maps them 1:1 to physical registers
(`Abi.physical`); x64 is the identity, AArch64 maps
R0→x8 R1→x3 R2→x2 R3→x19 SP→sp FP→x29 R6→x1 R7→x0 R8→x4 R9→x5 R10→x9 R11→x10
R12→x20 R13→x21 R14→x22 R15→x23, preserving caller-/callee-saved status.
Backend scratch (never abstract): AArch64 x16, x17, x14, x15, v16, v17; x64
has none (it saves/restores around a sequence when it needs a temporary).

Roles come from code, not register names:
* **Native ABI roles** (`Abi`): `Abi.arg i` (i < 6), `Abi.ret ()`, `Abi.ret2 ()`,
  `Abi.farg i`, `Abi.fret ()`, `Abi.calleeSaved ()`, `Abi.callerSaved ()`.
  **On AArch64 `Abi.ret () = Abi.arg 0`** (both x0): code must not assume they
  differ (e.g. "load the result into the return register, then read arg 0").
* **JIT-internal roles** (allocation pointer, heap base, context, …) are
  defined once in `compiler/CodeGen/JitConvention.fs` as abstract registers and
  are the same on every target.

The x64 names `RAX…RDI` still exist as **temporary aliases** (same numbers) so
unmigrated files compile. A migrated file uses no alias; an alias use is a
role to be named (`Abi.ret ()`, `JitConvention.allocPtr`, …) or an arbitrary
temporary (rename to `R0…`). Aliases are deleted when the last file migrates.

## Operations (`IMasm`, `Masm.*`)

See the member docs in `BackendInterface.fs`; the contract in brief:
* Three-address integer ops (`alu op w dst a b`) with any aliasing; any 64-bit
  immediate; W32 results zero-extended. Shifts/rotates count modulo width.
* `divRem`: division by zero and MIN/−1 are undefined — **emitters check
  first** (x64 traps, AArch64 doesn't). Language semantics (JS: Infinity/NaN,
  Wasm: trap) live in the emitter's explicit checks.
* Float: `fBin` with `FMin`/`FMax` = IEEE/JS/Wasm (NaN-propagating, −0 < +0).
  `floatToInt` takes a `TruncMode`: `Saturate` or `MinOnInvalid` (the x64
  "integer indefinite" behaviour, exposed as an explicit choice).
* Atomics are sequentially consistent (x64 `lock`/`xchg`/`mfence`; A64 LSE
  `*al`, `ldar`/`stlr`, `dmb ish`). Plain loads/stores have **no** ordering
  guarantees beyond the target's (A64 is weakly ordered): cross-thread
  publication must use `atomicStore`/`atomicLoad` or `fence`.
* **Conditions are fused** (`Cond`): `CCmp`, `CTest`, `CFloat`, `CAddOverflows`
  (performs the add), …; consumed by `Branch`, `SetCond`, `Select`,
  StructuredAsm `Br`. No flags are visible or survive between operations.
  `CFlagsBelowEqual` is legacy x64-only and must disappear (wasm).

## Stack and frames

* SP moves only in multiples of `Abi.current().StackGranule` (8 on x64, **16 on
  AArch64**, where SP-relative access faults on a misaligned SP). There is no
  single 8-byte push.
* `Masm.push regs` / `pop regs`: batched; regs.[k] at [SP + 8(n−1−k)] (the same
  layout as n x64 pushes), `Abi.pushSize n` bytes (padding above). Code that
  pushes one word at a time and computes offsets from the count must batch,
  or reserve frame slots (`adjustSp` + `store [SP+off]`) and address them.
* Frames: `enterFrame` / `leaveFrame`. After `enterFrame`, on every target:
  `[FP] = caller FP`, `[FP+8] = return address`, `[FP+16+8i]` = caller's i-th
  pushed slot. JIT frame layout (`JitConvention.Frame`) is built on this.
  Return address is in the link register on AArch64 until `enterFrame` saves
  it: a function that calls anything must `enterFrame` first; frameless leaves
  must not call and must `ret` with SP unchanged.
* Never read/write the return address except as `[FP+8]` inside a frame.
* SP as an operand is legal only in: `mov W64` to/from SP, `Mem.Base = SP`,
  `alu Add|Sub W64 SP SP b` (b immediate or register; the caller keeps the
  result granule-aligned — round dynamic sizes up first), `adjustSp`,
  `alignSp` (round SP down to `StackAlign`: x64 `and rsp,-16`, no-op on
  AArch64; for stubs entered at unknown alignment, after saving SP).
* JIT call layout (both targets): the caller pushes `this`/argc/args with one
  `Masm.push` (or `adjustSp` + stores at `[SP+8k]` for dynamic counts; slot k
  = k-th word from SP, padding above the last), calls, then releases
  `Abi.pushSize n` / the rounded byte count. The callee reads slot k at
  `[FP+16+8k]` after `enterFrame`.

## Calls and the native boundary

* JIT↔JIT: `callReg`, `Asm.Call(label)`, `Asm.CallAbs addr` / StructuredAsm
  `CallAddr`. Caller-pushed arguments + JIT registers per JitConvention.
* JIT→native (libm, .NET `GetFunctionPointerForDelegate`, exports): an ordinary
  call with args in `Abi.arg i`, result in `Abi.ret ()`, SP aligned
  (`Abi.callAlignPad depth` on x64; always aligned on AArch64). No thunks.
* native→JIT (`GetDelegateForFunctionPointer` on JIT entries): entry stubs are
  ordinary native functions: `enterFrame`, push the `Abi.calleeSaved ()` they
  clobber, …, restore, `leaveFrame`, `ret`.
* **No raw syscalls in JIT code** (they are OS- and arch-specific): call a
  libc function (clock_gettime, madvise, futex wrappers …) through the native
  boundary instead.

## Branches, labels, patching

* Use `Asm` (imperative) or StructuredAsm (S trees) labels. `Branch`, `Jump`,
  `CallRel`, `LeaRel`, `CallAbs`, `JumpAbs`, `MovImm64Fixed` return
  `byte[] * Site`; only the backend interprets a `Site`
  (`IMasm.PatchSite code codeOffset site siteAddr targetAddr`).
* Out-of-buffer targets: `Asm.ExternalSites` / StructuredAsm address patches
  (`ExternalSite = { Site; Target }`), applied by `JitCompiler` when code is
  written; snapshot relocation uses the same records. Never rediscover sites
  by scanning code bytes.
* Reach: `ShortReach` (x64 ±127 B, A64 ±1 MiB), `LongReach` (x64 ±2 GiB, A64
  ±128 MiB), `LeaReach` (A64 `adr`: ±1 MiB); exact test: `SiteReaches`.
* **Code size is unbounded on every target.** JitCompiler grows the code heap by
  segments (each at most `LongReach` in size). An out-of-buffer site that does not reach its
  target is redirected through a **veneer**: an `IMasm.JumpAbs` stub that
  JitCompiler allocates in the site's own segment (deduplicated per target)
  and patches the site to. Live patching uses the same path. So:
  - out-of-buffer targets may be used only by `LongBranch` sites (Jump,
    CallRel, long Branch) or `Imm64` sites (MovImm64Fixed, CallAbs, JumpAbs);
    `ShortBranch` and `AddressOf` (A64 `b.cond`/`adr`, ±1 MiB) are for
    in-buffer labels only;
  - veneers clobber backend scratch only (A64 x16/x17, as AAPCS64 allows;
    x64 `jmp [rip+0]; dq` clobbers nothing).
* Live-code patching (ICs, lazy stubs, tier-up): build the replacement with
  Masm/`PatchSite`, write through `JitCompiler`'s patch API (aligned words +
  I-cache flush on A64). `IMasm.InstrAlign` = 4 on A64: every code start,
  padding and embedded datum keeps that alignment.
* `CodePatch.fs`, `X64Codec.fs`, `BinaryWriter.fs` and `Encoding.X64` are
  deleted; `StructuredAsm.emitWithAddrPatches`/`AddrPatch` and
  `JitCompiler.WriteCode(Slice)WithPatches` remain only until their last
  callers move to `emitWithSites`/`WriteCodeWithSites`.

## Cleanups this boundary requires (part of every migration)

Collected from the wave-1 inventories; each owner removes these in their area:
1. **Hand-rolled assemblers**: LowCodeGen `RawCodeBuilder` (raw Jcc opcodes,
   rel8/rel32 fixups), Compile.fs GC-routine mini-assembler (~7688–7826),
   wasm `BaselineCore` local encoders, any `emitJccRel32`-style helper →
   `Asm` / StructuredAsm.
2. **Manual displacement math**: ~105 `PatchInt32` sites + ~25 backward
   `target - (Position + 5|6)` in Compile.fs, BaselineV4 patch sites,
   `checkedCodeSize cursor 1 // After 7x opcode` in StructuredAsm, `jleRel32 3`
   skips in LowCodeGen, hard-coded short-jump loops → labels.
3. **Code scanning**: `hashWithMaskedNativeAddresses` (movabs pattern scan),
   wasm import-slot recognition by byte comparison → recorded sites.
4. **Duplicated encoders**: `Encoding.X64` vs `X64Codec` duplicates,
   `CodeBuffer` x64 convenience members (`MovImm64`, `JeRel32`, …), the
   `IBackend` Jcc/Jmp size API → one backend-private encoder set; CodeBuffer
   becomes a plain byte buffer.
5. **Duplicated heap idioms** in emitters (forwarding-header following ~15×,
   tag tests, smi encode/decode, heap-base address formation in
   FSharpCodeGen; similar in LowCodeGen/Compile.fs) → shared helpers in
   `compiler/CodeGen/HeapCodegen.fs` built on Masm (one definition of each
   layout fact; see HEAP-LAYOUTS.md).
6. **Implicit x64 semantics relied on**: `cvttsd2si` sentinel (→ explicit
   `MinOnInvalid`), `minsd/maxsd` operand rules, `idiv` traps, flags kept
   across instructions (wasm `CFlagsBelowEqual`, `FloatCmp` seta/setb with a
   movzx between), TSO.
7. **OS specifics in generated code**: raw Linux syscalls (Compile.fs ~7632–
   7863, wasm futex syscall 202), Linux clock ids/madvise flags → libc calls
   with per-OS constants in managed code.
8. **Temporary hooks** from wave 1 (`TEMP(jscompile port)` hash hook in
   Compile.fs) → keep only as a permanent, documented code-hash facility or
   delete.
9. Single-target leftovers: `X64Backend()` constructed at call sites
   (→ `Backend.current ()`), `[code-hash]` non-determinism (mask addresses so
   hashes are stable without `setarch -R`).

## Testing

* **x64 (Linux) regression**, every change: test-cps suite (exit 0, 240 PASS);
  js built-in suite (`js` exe; baseline 1027/1088 — see
  /tmp/claude-1000/s/509073761266/scratchpad/jscompile for the command and
  baseline); wasm suites (`--test` 80/0, `--tier-test` 13/0,
  `--admission-test` 25/0, `--threads-test` 4/0; script:
  /tmp/claude-1000/s/509073761266/scratchpad/wasm/runall.sh). x64 machine code
  may change (it is no longer frozen) but must not get worse without reason.
* **Masm semantic tests** (`test-cps/MasmTests.fs`): one table of small Masm
  programs with expected results, executed on the host target — on Linux
  that tests X64Masm, on the Mac Arm64Masm. Every IMasm member has cases
  (edge values: NaN, ±0, ±inf, MIN, −1, shift counts ≥ width, aliasing).
* **AArch64**: `tools/arm64/mac-run.sh <slot> [cmd]` (sync, build under a
  Mac-wide lock, run). Encodings: `tools/arm64/arm64-encoding-vectors.fsx` +
  clang on the Mac.
