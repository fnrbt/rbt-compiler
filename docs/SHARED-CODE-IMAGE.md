# The shared code image

Every VM document worker (app/src/EngineDocumentWorker.fs, started by EngineProcessSupervisor.fs) loads a snapshot:
the JS runtime (`js-runtime-blv4.snap`) or the engine (`js-runtime-blv4.fsharp+javascript.snap`, built with
`-p:EngineSnapshot=true`). Until snapshot version 13 each process read the snapshot's code into private memory,
patched it, and copied it into a fresh writable JIT region: N workers held N copies. From version 14 the snapshot is our
own simple shared library: its code is mapped straight from the file, read-only, at the address it was compiled at, and
the kernel shares the pages between every process that maps the same file. One library per snapshot; it is not split.

## Inventory: every way code bytes were written after load (version 13)

Counted with `JS_SNAPSHOT_RELOC_DEBUG=1` on master 4cff1f89 plus the inventory commit (3bbfa26c; the writer classifies
every `movabs r64, imm64` and `mov rax, [moffs64]` immediate of the captured code by what it points at in the writing
process, using /proc/self/maps) and `JS_CODE_PATCH_TRACE=1` (every write into emitted code). An opcode-byte scan:
an immediate that happens to contain the pattern counts too, so the counts are upper bounds.

Per snapshot, as written (version 13; "runtime" is `js-runtime-blv4.snap`, 7.6 MB of code; "engine" is
`js-runtime-blv4.fsharp+javascript.snap`, 62.5 MB of code):

| What | How it was handled at load | runtime | engine |
|---|---|---:|---:|
| `movabs` of a JIT code address (a relocation) | `patchJitRelocationsInSegments` | 142 | 168 |
| of which: patched managed-stub entry points (`movabs rax, new; jmp rax`, written over the old stub at registration) | relocated | 141 | 167 |
| libm export address (`movabs rax, libm; call rax`, LowCodeGen float intrinsics) | byte-scan patch (`patchExternalCallTargetsInSegments`) | 63 | 145 |
| fn_apply bad-trace callback (a managed delegate) | byte-scan patch | 2 | 2 |
| other managed delegate entry points (`/memfd:doublemapper`: callback stubs, the lazy-compile trampolines) | not patched: the stubs were emitted again at registration and the old entry points patched to jump to them | 309 | 336 |
| a malloc address (`__compiledCount`'s counter) | not handled: stale in every other process | 1 | 1 |
| addresses from `StableAlloc.alloc` (call-order dependent) | not handled: right only while module initialization order is the same | 3390 | 30898 |
| fixed data (heap, StableAlloc fixed cells, FuncTable, exec-interval table, DOM rings, shape table) | none needed | 5 894 | 15 379 |
| rel32 operands patched to targets outside JIT code | - | 0 | 0 |

Writes into code after load, one `--browse https://lobste.rs` on the runtime snapshot: 65 byte-scan patches, 142
relocations, and 392 `TryPatchExecAddress` writes of 12 bytes (managed callback stubs re-registered: each patched old
entry point jumps to a freshly emitted stub). After the change: 0, 0 and 0 (the runtime snapshot keeps one relocation
entry, the gc trampoline's `movabs`, for the fallback only).

After the change (same counters on the runtime snapshot, branch `shared-code-image`): 1 JIT relocation, 0 libm / delegate / malloc
immediates, 0 `StableAlloc.alloc` addresses; 192 import slots in the runtime snapshot (233 `mov rax, [moffs64]` loads:
the libm exports, the fn_apply callback, the lazy-compile callbacks and 169 managed callbacks), and the writer's check
"process-local targets embedded in code: 0". The engine snapshot passes the same check (the writer fails otherwise).

Not code patches, and not affected: the exec-interval table (data, 0x530000000000), the FuncTable (data; the snapshot
relocates its entries, which hold code addresses, through the same segment-relative coordinates as the builtin registry,
the thunk table and the six compile-time addresses), inline caches (data, in the heap / stable cells; no inline cache
patches code), perf maps (files). `WriteCodeWithPatches` (rel32 / LEA rewriting) patches only the block it has just
written, which is private code. The lazy-stub retargeting of the HL tier (`patchLazyStubTarget`) patches stubs it has
emitted for page code, which is private code too; if it ever targeted the shared image it would fail loudly (below).

Absolute data addresses in code, all fixed: the heap (0x500000000000, its control words), the StableAlloc cells and
blocks (0x5001..., perf slots, regex traces, shape fan-out, DOM rings, GC pause records), the FuncTable (0x520000000000)
and its metadata (0x528000000000), the exec-interval table (0x530000000000 / 0x530000100000) and now the import table
(0x530000400000). Two were not fixed:

* `StableAlloc.alloc` (5 LowCodeGen diagnostic buffers and the FuncTable activation counter, 3390 immediates in the
  runtime snapshot) handed out addresses in call order, that is in module initialization order, which a loading process
  need not share with the process that compiled the snapshot. They are fixed cells now (`StableAlloc.*Address`), and
  `alloc` is unused.
* The counter of `__compiledCount` (`lazy_compiled_count`, part of the runtime snapshot) was `Marshal.AllocHGlobal(8)`:
  a malloc-arena address of the compiling process, stale in every other one. It is a fixed cell now.

A third is fixed but was not checked: the engine snapshot embeds the shape table's base (0x540000000000) twelve
times, in `Browser_Paint_paintBoxWithContext` (array-push and compact-get paths), although the runtime reads the base
from the context (a tab with its own shape table, `Compile.setShapeTable`, would not be seen by that code). Not
investigated further; the table's fixed mapping now fails loudly too.

The fixed-address allocators failed silently: `StableAlloc.allocFixed` and the StableAlloc region fell back to
`AllocHGlobal`, the FuncTable and the shape table to kernel-chosen addresses and the heap to `AllocHGlobal`, after which snapshot code would
read and write the fixed address anyway. Each now ends the process with `FATAL: ... cannot be mapped at its fixed
address`. (Other systems than Linux keep `AllocHGlobal` in `allocFixed`: there is no fixed placement there, and no shared
image either.)

## Design

1. **Image and private code.** A loaded JIT (`Js.Asm.Jit.JitCompiler`) has read-only `SharedImages` (everything in the
   snapshot) and writable `Segments` (dual-mapped memfd regions) for code emitted after load: page scripts, callback stubs
   that differ from the snapshot's, lazy stubs. `CodeRanges` lists both; a snapshot of a loaded JIT captures both.
   `TryPatchExecAddress` refuses a patch that lands in the image (`[jit] REFUSED: ...`).
2. **Fixed load address.** A fresh JIT puts its first segment at `PreferredCodeBase` (0x560000000000) when it is free,
   and each further segment right after the previous one (rel32 calls between segments stay in range). The snapshot
   records each segment's address; the loader maps it there, so nothing is relocated. The private segment is placed
   right after the image (2 MiB aligned; then one region further, then below the image), so rel32 calls in both
   directions stay in range.
3. **Fallback.** When an address is taken, or with `JS_SHARED_CODE_IMAGE=0`, the loader copies the code into private
   segments at kernel-chosen addresses and applies the saved relocation table, as before, and says so:
   `[snapshot] WARNING: shared code image NOT used (segment 0's address 0x560000000000 is taken (mmap errno 17)):
   loading a private, relocated copy of ...; its code pages are not shared with other processes`.
   `JS_SHARED_CODE_IMAGE_OCCUPY=1` is the test hook: it maps a page at the first segment's address before loading. The
   jsruntime test `JIT snapshot reload relocates a private copy when its image address is taken` loads a snapshot of the
   running JIT in the same process, so its addresses are taken by construction.
4. **Import table.** Every process-local call target is called through an 8-byte slot of a data page at a fixed address
   (`Js.Asm.Memory.ImportSlots`, 0x530000400000, 8192 slots): `mov rax, [slot]` (REX.W A1 moffs64, 10 bytes, the size of
   the `movabs rax, imm64` it replaces) then `call rax`. The code holds the slot address only. The snapshot stores the
   key -> slot assignment; the loader restores it before anything is compiled (a slot this process already has must
   agree, or the load fails and the runtime is compiled) and fills the slots: libm exports by name
   (`LowCodeGen.tryResolveSnapshotExternalCallTarget`), the fn_apply bad-trace callback and the two lazy-compile
   callbacks (`Compile.tryResolveSnapshotExternalCallTarget`). A managed callback's slot (`managed:<builtin name>`) is
   filled when the loading process registers the callback; `registerManagedStubCode` then finds a stub with the same bytes
   at the registered address (the snapshot's, or one registered before) and keeps it instead of emitting a new stub and
   patching the old entry point. Only a stub whose bytes differ is emitted again, with the old entry patched when it is
   writable (refused, loudly, when it is in the image).
   Emitters changed: LowCodeGen's libm calls (unary and binary float intrinsics), the managed callback stubs of
   Compile.fs (`registerManagedCallbackBuiltin` and the five primitive Smi variants), the fn_apply bad-trace calls in
   `compileFnApply` and `compileJsFunctionCallMethodAdapter`, the HL lazy-compile trampoline and BaselineV4's lazy stubs.
   The byte-scan of version 13 (every byte offset compared with every external target) and its patching are gone; the
   writer now fails when any 8-byte value of the code equals the current target of an import slot
   (`Snapshot code embeds N process-local call target address(es)`).
5. **File layout (version 14).** After the header, the segment table (address, used length per segment), then each
   segment's code at a page-aligned file offset, padded to whole pages with int3. The loader maps each segment
   `PROT_READ|PROT_EXEC`, `MAP_PRIVATE|MAP_FIXED_NOREPLACE` from its offset: no copy, no write mapping (W^X), and the
   bytes are never written, so the pages stay the page cache's. Then the relocation table (fallback only), the import
   slots (key, slot), the compile-time addresses, the builtin registry and the runtime extension, as before. A snapshot
   is replaced by rename (Program.fs), never rewritten in place, so a mapped file never changes under a running process.
6. **This document.**

## Deviations from the plan

* **The fixed address is not chosen per snapshot at build time but is the same for every snapshot**: a fresh JIT asks
  for 0x560000000000, and the snapshot records the address it got. Every snapshot is built by a fresh JIT
  (`buildRuntimeSnapshotAtomically` sets `JS_SNAPSHOT_AUTO=0`), and a process loads one snapshot, so one address
  suffices; a snapshot whose builder found the address taken records another and is mapped there.
* **The import table holds more than the call targets of the plan.** Its slot assignment is per process (slots are
  allocated in emission order), so the snapshot records it and the loader re-creates it before anything is emitted.
  A process that already owns a slot with another index cannot load the snapshot (the load fails, the runtime is
  compiled, and `[snapshot] WARNING: no usable runtime snapshot` says so); it never happened in the gates.
* **Managed callback stubs are kept, not re-emitted.** The plan's "fill the slot at load" holds for libm and the three
  internal callbacks; a managed callback is only known when the loading process registers it, so its slot is filled
  then, and registration keeps the snapshot's stub when the bytes it would emit are the same (`registerManagedStubCode`).
  This also removes the 141 / 167 patch chains of version 13.
* **The relocation table stays**, for the fallback only.
* **The engine snapshot's 12 shape-table immediates** and the order-dependent `StableAlloc.alloc` addresses were found by
  the inventory and are outside the plan; the second is fixed, the first only documented.
* Hand-assembled call sites now load the slot with `mov rax, [moffs64]`; no LowIR node was added (the libm call is a raw
  instruction pair, as `CallAddr` was a raw `movabs`/`call`), so no compiler pass matches on anything new.

## Measurements

All on this machine (shared with other agents' jobs, one job of ours at a time through `tools/heavy.sh`), 2026-11-17.

### Sharing

`App --engine-worker-sharing-measure 1 2 4` starts N VM document workers on the engine snapshot (each opens and paints
a small document), then reads each worker's `/proc/<pid>/smaps`: the whole process, the executable mappings of the
snapshot file (the image) and the executable memfd JIT segments. "Before" is the same build with
`JS_SHARED_CODE_IMAGE=0`, whose loader handles the code as version 13 did (read it into managed arrays, relocate,
copy into memfd segments); master's binary has no such harness. kB, mean per worker, second of two runs each (the first agrees within 6 %):

| N | image | RSS | PSS | Private | image mapping: Size / Rss / Pss / Shared_Clean / Private | JIT memfd code: Rss / Pss |
|---:|---|---:|---:|---:|---|---|
| 1 | shared | 372 268 | 331 722 | 317 632 | 64 012 / 26 436 / 26 436 / 0 / 26 436 | 20 / 10 |
| 2 | shared | 352 354 | 291 622 | 265 066 | 64 012 / 26 436 / 13 218 / 26 436 / 0 | 20 / 10 |
| 4 | shared | 352 603 | 280 454 | 265 467 | 64 012 / 26 436 / 6 609 / 26 436 / 0 | 20 / 10 |
| 1 | private copy | 475 968 | 408 880 | 368 332 | - | 26 460 / 13 230 |
| 2 | private copy | 498 598 | 424 662 | 384 910 | - | 26 460 / 13 230 |
| 4 | private copy | 479 472 | 400 668 | 365 835 | - | 26 460 / 13 230 |

The image is one file-backed mapping of 62.5 MB, of which a worker touches 26.4 MB. With two workers or more its
`Shared_Clean` equals its `Rss` in every worker, `Private` is 0, and `Pss` is `Rss / N`; with one worker the same
pages count as private clean (nobody else maps them). Each worker's private memory falls by about 100 MB, four times
the code: the version-13 loader also read the whole code into managed arrays (the segment bytes, then a relocated
copy), which the .NET heap kept. (The JIT memfd PSS is half its RSS because the dual mapping maps the pages twice in
the same process.)

Fallback: with `JS_SHARED_CODE_IMAGE_OCCUPY=1` (the test hook) a worker has no image mapping and 26 460 kB of memfd
code, as with `JS_SHARED_CODE_IMAGE=0`, and logs the WARNING; it opens and paints the document.

### Startup

Worker start-to-ready (`Worker.StartAsync`: spawn, runtime initialization with the snapshot load, readiness message),
five bare workers per run, two runs, ms:

| | run 1 | run 2 | median of 10 |
|---|---|---|---:|
| shared image | 1638 1699 1677 1759 1881 | 1673 1668 1720 1706 1774 | 1702 |
| private copy (`JS_SHARED_CODE_IMAGE=0`) | 1977 1857 1920 1897 1757 | 1815 1855 1991 1853 1866 | 1861 |

`--engine-interactive-measure` (interleaved: master 4cff1f89, branch, branch with `JS_SHARED_CODE_IMAGE=0`; every run
PASS, every sample phase and checkpoint .NET = VM). Its "child startup-to-ready" is printed before the runtime is
initialized, so it does not see the snapshot load; the process total does, and it is within the run-to-run noise:

| run | master VM ready / total | branch VM ready / total | branch, private copy, VM ready / total |
|---|---|---|---|
| 1 | 64.2 / 6505 | 70.5 / 6161 | 69.6 / 6514 |
| 2 | 65.1 / 6966 | 62.2 / 7309 | 63.3 / 6282 |
| 3 | 63.2 / 6432 | 62.3 / 6531 | 63.2 / 6271 |

### Code hashes

The emitted code no longer contains process-local addresses, so its hash no longer changes from process to process:
the engine's 23 MB compile hashed 97C170F5DE31368E and CACDC6A351A5C0B2 in two master processes (libm and delegate
addresses), and 9E0BFBBEBF17DEE2 in both branch builds. It differs from master's at the changed call sites (libm, the
callback stubs, the fn_apply and lazy-compile calls) and at the immediates of the cells moved off `StableAlloc.alloc`.
`tools/output-hash.sh` was not run.

## Next steps

* Copy-on-write sharing of the heap image's permanent space (and of the runtime image in general): it is still copied
  into each process's heap.
* The relocation table is kept for the fallback only. A fixed-address-only format could drop it.
