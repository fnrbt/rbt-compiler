# Branch `fsc-os`: changes for review

This branch makes rbt-compiler usable as a native/AOT compiler for F#, as well as the browser's JIT engine. The
first user is the fsc hobby OS, which wants 32-bit heap offsets per process. Every change is meant to be general:
nothing here is OS-only, and the JS/wasm JIT path should behave the same.

One logical change per commit. Newest last.

## Where things are tested

- **Here (this branch's author):** only the JS-free parts, built against nuget.org with no `Rbt.Unicode.Core`
  anywhere in the restore graph. That covers `compiler/` (Asm, Compiler, Compiler.FSharp,
  Compiler.FSharpFrontend.Core) and `test-native` (the test-cps groups that need no `js/` project). Each commit
  lists what was run.
- **Elsewhere:** the JS/wasm side (`js/`, `wasm/`, the full `test-cps`, the browser) is built and tested by the
  user's other agent on another machine, against the real private `Rbt.Unicode.Core` package.
- Commit 1 (the front-end split) was also built once on the JS side here, against a local shim of
  `Rbt.Unicode.Core` (an empty UCD directory, never committed, since deleted). That was a compile check plus a
  test-cps run whose PASS lines matched master; UCD lookups cannot work against such a shim.

## 1. Split the JS-free typed F# front end into `Compiler.FSharpFrontend.Core`

**What.**
- New project `compiler/FSharpFrontend/Core/Compiler.FSharpFrontend.Core.fsproj` (package
  `Rbt.Compiler.FSharpFrontend.Core`). It compiles the existing sources **in place** (`..\TypedLower.fs` and the
  others): SharedObjectSchema, ProjectResolve, LayoutShapes, LayoutEmit, LayoutIntrinsics, SymbolKeys,
  TypedFrontend and TypedLower.
- It references only `Compiler.fsproj`, `Compiler.FSharp.fsproj`, FCS and FSharp.Core.
- `Compiler.FSharpFrontend.fsproj` keeps the same package id and now compiles only `SnapshotEntry.fs` (the JIT
  snapshot entry). It references Core plus `Js` / `Js.FSharpRuntime` as before.
- No file moved and no namespace or module changed, so a consumer of `Rbt.Compiler.FSharpFrontend` sees the same
  modules (they now come from two assemblies).

**Why.** Before this change, the front end's only uses of the JS projects outside SnapshotEntry were 12 reads of
`Js.Value.Tagged.jsNull` / `jsUndefined`. The compiler core already has the same constants: `Js.IR.Types.Tag.Null` /
`Tag.Undefined` (Types.fs, "Must match js/Value/Tagged.fs Tag module"). Those reads now use the core constants, with
the same values (0b010 / 0b011). The JsInterop intrinsics stay in TypedLower: they emit HighLang JS nodes and
QuoteLang context slots, which live in `Compiler.fsproj`, not in `js/`.

**Behaviour.** No change. The lowered constants are the same int64 values; nothing else moved.

**Checked.**
- Core builds with only nuget.org as a source (63 s, 414 MB peak). Its restore graph is FCS 43.12.204,
  FSharp.Core 10.1.403, Rbt.Compiler.Asm/Core/FSharp, plus framework packages: no Js and no Rbt.Unicode.
- The full solution builds with the shim (0 errors).
- `test-cps` passes with the shim: 291 PASS lines plus 371 arm64 encodings and "Generalization tests: ALL PASSED". That
  is the same set of PASS lines, line for line, as master built the same way.
- test-cps has no front-end test, and the repo has no `tools/output-hash.sh` (the audit doc names one). The
  front-end check is therefore the reasoning above (identical constants), not an output hash.

## 2. `test-native`: the JS-free test suite

**What.** New project `test-native/Test.Native.fsproj`. It links 10 existing test-cps groups (TestRegs,
StructuredAsm, CpsOptimize, LinearCpsOptimize, SsaDeadPhi, CfgAssembly, CpsEmit, ClosureConvertRawFloat, Masm,
Arm64Encoding, Generalization) from `../test-cps` without copying them. Its own `Program.fs` installs the F# pack
directly instead of through `Js.Runtime.FSharpRuntimeBuiltins.install`. It references only `Compiler` and
`Compiler.FSharp`; test-cps is unchanged and remains the full suite.

**Why.** It gives a suite that runs on a machine without the browser runtime or the private Unicode package.
Later native-path tests (front end to native code) go here.

**Checked.** `dotnet test-native/bin/Release/net10.0/Test.Native.dll`: "ALL 10 GROUPS PASSED", 122 PASS lines, 371
arm64 encodings, Generalization ALL PASSED. The same project run against master (e87c2aac) gives identical output.
No Js and no Rbt.Unicode in its restore graph.


## 3. Native function table and native-ABI runner (first part of the native front door)

**What.**
- New `compiler/Runtime/NativeFuncTable.fs` (`Js.Runtime.NativeFuncTable`) provides a fixed-capacity
  unmanaged table of code addresses for hosts without the JS runtime. `withLoweringHooks` installs it as
  LowerToLowIR's `funcTableBaseAddr` / `funcTableRegister` / `funcTablePatch` for one lowering and restores
  the previous hooks afterwards. `patchFromLabels` fills the slots that lowering reserved, once the code is
  placed.
- `SemispaceRuntime.compileAndRunNative` compiles with the direct native call ABI (`jsCallConvention =
  false`) and patches the table before it runs `<main>`. `compileAndRun` is unchanged: the JS convention
  with no table.
- test-native gains `FrontendNativeTests`: five small F# programs go through the typed front end, then
  HighLang, CPS, LowIR, and native code, all in-process and without the JS runtime. They cover direct and
  tail recursion, closures through the table, unions/records/lists, int32 wrap-around, a captured mutable
  int and a captured mutable int64.

**Why.** Lowered F# closure calls read `[funcTableBaseAddr + idx*8]`. Without the JS engine, which sets
those hooks in js/Compile, the base is 0 and every closure call faults. Front-end functions are
also emitted for the JS argument-area convention by default. Run natively, any program with a call
overflowed the stack or returned garbage. Neither change touches the JS path: the hooks keep their
defaults unless a host installs a table, and `compileAndRun` still passes `true`.

**Not yet.** The AOT module path (`compileProgramToAotModule`) still embeds `funcTableBaseAddr` as a
literal. A relocatable table symbol is a separate change. The `fsharp_*` runtime builtins (arrays,
strings, etc.) are still only in js/FSharpRuntime. A program that allocates an array fails to
compile with "Invalid primop: LowBuiltin fsharp_array_alloc_root" (planned change 5).

**Checked.** test-native: ALL 11 GROUPS PASSED (127 PASS lines; the 10 earlier groups are unchanged).
Restore graph is still free of Js and Rbt.Unicode.

## 4. Intrinsic stubs: `[<CompilerIntrinsic("name")>]` maps a call to a language-pack builtin

**What.**
- `TypedLower.tryIntrinsicBuiltin`: a function or member that carries an attribute whose simple compiled
  name is in `TypedLower.intrinsicAttributeNames` (default `CompilerIntrinsicAttribute`, any namespace)
  with one non-empty string constructor argument is an *intrinsic stub*.
- `lowerCall` turns a call of a stub into `HL.SemanticBuiltin(<domain>, name, args)`. The domain is the
  one the installed packs give the name (`BuiltinMetadata.semanticDomain`). A name no pack provides is a
  compile error naming the source position.
- The stub's F# signature is the contract. Arguments keep their own representation (no implicit widening;
  the source converts), unit arguments are dropped, a unit result is discarded, and the builtin's raw
  64-bit result is brought into the declared result type (`int` sign-extends the low 32 bits, `byte`
  masks, `uint32` zero-extends; other shapes are passed through as the pack's facts state them).
- The stub's body is never lowered, and it contributes no dependencies to the top-level graph.
- test-native gains `IntrinsicStubTests` with a three-builtin test pack: direct calls, a stub used through
  a lambda, result narrowing to int/byte/uint32, a unit-result effect, and a stub whose body has no
  lowering (it would fail if the body were compiled).

**Why.** fsc-style sources declare machine and runtime operations as attributed stubs (the fsc prelude
has about 140). This lets any pack (machine intrinsics, the OS runtime, crypto) provide them without the
front end knowing a single name.

**Behaviour.** No change for code without such an attribute. The JS/wasm path is unchanged (the check is
one attribute scan per call of a user function, and `Browser.*` sources carry no such attribute).

**Checked.** test-native: ALL 12 GROUPS PASSED (128 PASS lines: the 127 earlier ones unchanged, plus
`intrinsic stubs (main 10 = 92)`). Restore graph still free of Js and Rbt.Unicode.

## 5. Machine-intrinsics language pack (`compiler/Machine`, pack `machine-x64`)

**What.**
- New project `compiler/Machine/Compiler.Machine.fsproj` (package `Rbt.Compiler.Machine`, modules
  `Js.MachineBackend.Intrinsics` and `Js.MachineBackend.Pack`). It is in the solution, and test-native
  references it. Nothing in the generic backend, the F# pack or the JS engine references it.
- 62 inline builtins in the `MachineSemantics` domain. Arguments are raw and the result is a raw int
  (`ResultIsNonRoot`); none is CSE-able, removable, a safepoint, or allocating. The names and meanings
  are those of the fsc prelude, so fsc sources reach them through intrinsic stubs (change 4):
  - **portable** (target-neutral Masm, any target): `ptr_read8/16/32/64` (8/16/32 zero-extended),
    `ptr_write8/16/32/64`, `ptr_read32_off/idx`, `ptr_write32_off/idx`, `mem_copy_words` (8-byte words),
    `struct_at` (identity on the address);
  - **x86-64 only** (refused with an error on another target): `port_in/out8/16/32`; `cpu_hlt/ud2/sti/cli/
    pause/mfence/sfence/wbinvd/swapgs/clflush/clflushopt/rdtsc/read_rsp/read_cs/lidt/lgdt/ltr/xchg64/
    cmpxchg64/read_cr0/3/4/write_cr0/3/4/read_msr/write_msr/cpuid`; VMX `cpu_vmxon/vmptrld/vmclear/vmwrite/
    vmread/vmlaunch/vmresume/invept`; SVM `cpu_vmrun/vmrun_regs/vmload/vmsave/clgi/stgi`.
- Register contract (JitConvention's inline-builtin contract): arguments go into R0-R2 only. Anything
  else an instruction clobbers is saved around it: CPUID saves RBX, `copyBytes` saves RSI/RDI, and VMRUN
  saves every register except RAX, RCX, RDX and RSP, since the allocator may keep values in any of them.
- `cpu_cmpxchg64(addr, expected, desired)` is new; fsc has no such intrinsic yet.

**Deliberate differences from fsc** (bugs in fsc; fsc is not changed):
- `cpu_vmwrite(field, value)`: fsc loaded the operands the wrong way round. `0F 79 C1` is
  `VMWRITE rax(field), rcx(value)`, and fsc put the field in RCX. The pack implements the documented order.
  The OS hypervisor reaches VMX through its own stubs and does not use this intrinsic.
- VMX status (`vmxon/vmptrld/vmclear/vmwrite/invept`): fsc executed `xor rax,rax` before `sbb rax,rax`,
  which clears CF, so it always returned 0. The pack returns 1 on VMfail (`setbe`: CF = VMfailInvalid or
  ZF = VMfailValid) and 0 on success.
- `cpu_vmrun_regs` / `cpu_vmrun`: fsc loaded only guest RSI/RDI before VMRUN. The pack loads every guest
  GPR except RAX/RSP (those are in the VMCB) from the save area, so the save area round-trips. The store
  layout after #VMEXIT is unchanged.

**Tests (test-native `MachineIntrinsicsTests`).**
- An encoding check per builtin (62, all names covered). It compiles `main = name(literal args)` and looks
  for x86-64 byte sequences written out independently from the SDM/APM.
- A native run through intrinsic stubs against an unmanaged `NativeMemory` buffer, with 16 checks:
  - widths, truncation and zero-extension of ptr reads/writes; `int` and `uint32` views of `ptr_read32`;
  - `_off` / `_idx`;
  - `mem_copy_words`;
  - `xchg64` and `cmpxchg64` (success and failure);
  - `rdtsc` monotonic;
  - `cpuid(0)` ECX is a vendor tag;
  - user-mode CS RPL;
  - `read_rsp` alignment;
  - fences, `clflush`, `struct_at`.
- With the target switched to arm64, every x86-64-only builtin refuses and the 14 portable ones are listed.
- Privileged instructions (port I/O, CR/MSR, VMX/SVM, lgdt/lidt/ltr, hlt, cli/sti, swapgs, wbinvd) are
  checked by encoding only.

**Checked.** test-native: ALL 13 GROUPS PASSED (192 PASS lines; the 128 earlier ones unchanged). Restore
graph still free of Js and Rbt.Unicode.

## 6. Symbolic function-table base: `Intrinsic.SymbolAddress` and `LowerToLowIR.funcTableSymbol`

**What.**
- New intrinsic `SymbolAddress of string` (IR/Types.fs) gives the absolute address of a link-time
  symbol. In AOT compilation it becomes a fixed 64-bit immediate with an Abs64 relocation (the existing
  StructuredAsm `MovSymAddr`). In the JIT it is resolved by a host hook, `LowCodeGen.setJitSymbolResolver`.
  An unknown name fails with an error that names the symbol.
- `LowerToLowIR.funcTableSymbol: string option` (default None). When it is set, the three closure-call
  lowerings address the function table as `SymbolAddress sym + idx*8`, through the new helper
  `funcTableEntryAddr`, instead of the immediate `funcTableBaseAddr`.

**Why.** Relocatable (AOT/image) code cannot embed the table's address. The OS image links the table as
data symbol `__rbt_functable`. Agreed with W4/osimg: Data + DataRelocations, one Abs64 per slot.

**JS path.** Unchanged. funcTableSymbol stays None, so lowering emits exactly what it did before. The new
intrinsic only appears when a host sets the symbol.

**Checked.** test-native: ALL 13 GROUPS PASSED (195 PASS lines). The three new FrontendNativeTests cases
cover a closure program run in the JIT through a resolved symbol (122), its AOT module holding Abs64
relocations to `__rbt_functable`, and an unresolved symbol failing with the symbol's name.

## 7. Raw overlay records and bitfields (`[<RawOverlay>]`, `[<Bits N>]`)

**What.**
- New `compiler/FSharpFrontend/RawOverlay.fs` (in Core, after LayoutEmit). A record whose type carries an attribute
  named `RawOverlayAttribute` (any namespace; set `RawOverlay.overlayAttributeNames`) is a typed view of raw memory.
  Its value is a raw 64-bit address (shape `IntValue(W64, Unsigned)`, kind Int, never a GC root). It is never
  allocated: `{ ... }` of such a type is refused.
- The overlay comes from an address through the intrinsic `[<CompilerIntrinsic("struct_at")>] structAt<'T> (addr)`.
  TypedLower lowers that call to the address itself (widened to 64 bits), whether or not a language pack is installed.
  Generic wrappers (`let at<'T> a : 'T = structAt<'T> a`) work too.
- Field layout: declaration order, natural alignment. Width comes from the field type: byte/sbyte/bool 1,
  int16/uint16/char 2, int/uint32 4, int64/uint64/nativeint/unativeint/float 8. Any other field type is an error.
- `[<Bits N>]` (attribute named `BitsAttribute`, one int, 1..32) packs into 32-bit containers. Adjacent bitfields
  share one container. A bitfield that does not fit, or the first bitfield after a plain field, starts a new
  4-byte-aligned word, and a plain field after a bitfield starts after the open container. These are the same rules as fsc's
  `[<Struct>]` records.
- Field get is a raw `Load` of the field's width, extended as the field type says (sign for sbyte/int16/int,
  zero for byte/uint16/uint32; bool normalized to 0/1). A bitfield reads `(load32 >>> off) &&& mask`; a 32-bit
  signed bitfield is sign-extended. Field set is a raw `Store`. A bitfield set is a read-modify-write of the 32-bit container
  that keeps the other bits and masks the value.
- Dialect knob `RawOverlay.structRecordsAreOverlays` (default false): every `[<Struct>]` F# record is an overlay,
  as in fsc. With the knob off, an ordinary struct record keeps value semantics (tested).
- TypedLower changes are confined to planShape (one branch), the `Call` dispatch (one guarded case), lowerNewRecord,
  and lowerFieldGet/lowerFieldSet (one guarded case each). The constructor stub's body is never compiled (change 4).

**Why.** Device registers, hardware descriptors and shared-buffer messages are fixed layouts at fixed addresses.
Writing them as records with field syntax keeps freestanding code readable, and a raw load or store is all
they cost. The feature is general: nothing in it is OS-specific, and it is opt-in, so existing programs,
including the JS/browser path, do not change.

**Interaction with intrinsic stubs (change 4).** `struct_at` is recognised through `tryIntrinsicBuiltin`
(any name in `RawOverlay.constructorIntrinsics`) and handled before the generic stub path, so it needs no
language pack; a pack that also provides `struct_at` (identity) is never reached for it.

**Checked.** test-native: ALL 13 GROUPS PASSED (147 PASS lines; earlier groups unchanged). New group `RawOverlayTests`:
- 8 layout cases (offsets, padding, shared/overflowing containers, the fsc xHCI slot context);
- 11 native programs over `NativeMemory.AllocZeroed` memory, checked byte by byte from the host: fsc's
  test_struct and test_bitfield, sign/zero extension per type, RMW keeping neighbouring bits with too-wide values
  masked, overflow into the next word, 32-bit and uint32 bitfields, bool/float fields, overlays as function
  arguments and through a generic wrapper, an ordinary struct record unchanged, and the dialect knob.

## 8. AOT modules: a writable `.data` section and absolute data relocations

**What.**
- `AotModule` gains `Data: byte[]` (writable initialized data, `.data` symbols) and
  `DataRelocations: DataReloc[]`. A `DataReloc` = `{ Section (".rodata" | ".data"); Offset; Symbol; Addend }` is
  always an 8-byte absolute address (`address(Symbol) + Addend`) stored at `Offset` of that section.
  `Relocations` stays `.text`-only and unchanged.
- `emptyModule arch` builds a module with no contents.
- `linkStatic` lays out reachable `.data` symbols like `.rodata` ones, rebases their `DataRelocations`, and
  follows data relocations for reachability. A function table therefore keeps every function it names.
- Existing producers (`compileProgramToAotModule`, the tests) set `Data = [||]` and `DataRelocations = [||]`.

**Why.** A freestanding image (the fsc OS) needs module globals and the relocatable function table
`__rbt_functable` as writable data whose slots hold absolute code addresses. Those slots have no patch site
and no PC-relative kind, so they get their own relocation record instead of fake `Site` fields.

**Behaviour.** No change for the JIT/JS path: it never builds an `AotModule`. AOT output for programs with
no data is the same bytes.

**Checked.** test-native: ALL 11 GROUPS PASSED. New GeneralizationTests case (X64 and Arm64): a `.data`
table of two Abs64 slots keeps both target functions, drops an unreferenced data symbol, and rebases the
slots. Tested together with change 5 (one build); this commit alone differs only by that change.

## 9. AOT module file format `RBTAOTM1` (`writeModule` / `readModule`)

**What.** `AotObject.writeModule : AotModule -> byte[]` and `readModule : byte[] -> AotModule`: a versioned,
deterministic little-endian container for one module. It holds the arch, the `.text`/`.rodata`/`.data` bytes
(as a named section list; readers skip unknown names), symbols, `.text` relocations (offset, site kind and
position, kind, symbol, addend), data relocations, and the `RBTGCTB1` GC table. The byte layout is documented
above `writeModule` in AotObject.fs.

**Why.** A static linker or image writer for a freestanding target (the fsc OS's `tools/osimg`, which writes a
UEFI PE) should consume compiler output without loading the compiler, and `rbtc` should write a file. osimg
reads this format with its own small reader and checks it against this writer.

**Behaviour.** New functions only; nothing calls them on the JIT path.

**Checked.** test-native: ALL 11 GROUPS PASSED (131 PASS lines). New GeneralizationTests case (X64 and Arm64):
write -> read -> write is byte-identical and keeps sections, symbols, both relocation kinds and the GC table.

## 10. AOT front door (`compiler/Native`, `Rbt.Compiler.Native`) and the `rbtc` CLI

**What.**
- `Js.Native.AotFrontDoor` compiles typed F# sources to one relocatable `AotModule` without the JS runtime.
  - Installs the F# and machine-intrinsics packs.
  - Front end → HighLang → CPS → LowIR, with closure calls against the link-time table symbol
    `__rbt_functable` (`LowerToLowIR.funcTableSymbol`). Table indices are handed out by counting, not by
    a runtime table.
  - `compileProgramToAotModule` with `rt_gc` / `rt_oom` as the GC-trampoline and heap-exhausted symbols.
  - Appends the table to `.data`: slot i is a DataRelocation to the function lowering gave index i. Table
    functions are exported so dead-code removal keeps them.
  - The module exports the entry-convention wrapper `<main>`: module initialisers in file order, then the
    entry call.
  - `undefinedSymbols` lists what the linker or runtime must supply.
- `rbtc` (rbtc/Rbtc.fsproj): `rbtc -o OUT.rbo [--entry NAME] [--arg N]... [--sources-from LIST] FILE...`
  writes an RBTAOTM1 file and prints the undefined symbols.

**Why.** This is the producer side of the image pipeline (rbtc → .rbo → osimg). It is general: nothing in it
is OS-specific beyond the default runtime symbol names, which are options.

**Not yet.** String literals (a per-heap permanent area, `__rbt_heap_literals`) and front-end defines come
next. The runtime builtins (`fsharp_*`) and the crypto routines module will also be linked in by rbtc.

**Checked.** test-native: ALL 15 GROUPS PASSED (223 PASS lines). The new AotFrontDoorTests group checks that
`<main>` is exported, that the table has one relocation per slot to a defined function, that text references
the table, that only runtime symbols are undefined, and the RBTAOTM1 round trip. An rbtc smoke run on the
same closure program gives text 1191 B, data 24 B (3 slots) and 3 data relocations, with only `rt_gc` undefined.

## 11. Crypto language pack (`compiler/Crypto`, pack `crypto-x64`)

**What.**
- New project `compiler/Crypto/Compiler.Crypto.fsproj` (package `Rbt.Compiler.Crypto`). It is in the
  solution and test-native references it; nothing else does.
- The six source files `CryptoAsm/Hash/Aes/Chacha/Ec/Crypto.fs` are the fsc compiler's crypto generators
  (fsc 9657ad5), copied unchanged except for the namespace (`Fsc.Asm.*` becomes `Js.CryptoBackend.*`).
  They are a small x86-64 assembler plus SysV routines with no allocation, no callbacks and only
  rip-relative constant data, and they are constant time as reviewed in fsc:
  - SHA-1/2, HMAC, HKDF, PBKDF2, 802.11 PRF/KDF, random;
  - AES ECB/CBC/CTR/GCM/CCM/XTS/CMAC/key wrap, with AES-NI/PCLMUL and bitsliced software;
  - ChaCha20-Poly1305;
  - P-256, SAE (hunting-and-pecking and H2E), X25519, Ed25519.
- `CryptoPack.fs` makes every `crypto_*` routine and alias (52 names, the same set as the fsc prelude's crypto stubs) an inline builtin that performs the
  SysV call from JIT code:
  - it saves rsi/rdi/r8-r11 (the allocatable registers SysV lets a callee clobber);
  - it aligns rsp to 16 and stages all arguments through the stack, so no argument register is
    overwritten before it is read; arguments past the sixth stay on the stack;
  - the call target depends on the link mode:
    - `JitAbsolute`: the routine in a process-wide executable blob, linked on first use;
    - `AotSymbolic`: `CallExternalSym "<routine>"`. An image linker places the routines with
      `Pack.linkRoutines roots` (code plus name -> offset; callees included, 64-byte aligned) and
      resolves those relocations.
- x86-64 only. Using one on another target is an error.

**Tests (test-native `CryptoPackTests`).** Each case runs natively in two modes: the software paths
(feat 0) and the hardware paths (the feat mask `crypto_cpu_features` reports, 0x1f on the pool host). The
cases, with what each is checked against:
- SHA-1/256/384/512 one-shot, and SHA-256 streaming through the `crypto_hash_*` aliases: .NET SHA*;
- HMAC-SHA256: .NET HMACSHA256;
- HKDF extract/expand: .NET HKDF;
- AES-128/256 init, ECB, CBC and ECB decrypt: .NET Aes;
- AES-256-GCM encrypt/decrypt (11 arguments, 5 on the stack): .NET AesGcm;
- ChaCha20-Poly1305 (8 arguments): .NET ChaCha20Poly1305;
- X25519: RFC 7748 vector 1;
- Ed25519 public key: RFC 8032 test 1;
- P-256 base multiplication: .NET ECDsa;
- `ct_eq` on equal and unequal inputs, and `rand_fill` when RDRAND is present.

Also:
- The AOT path: a crypto call is a relocation against the routine symbol, and `linkRoutines` places it
  together with its callees.
- One case goes through intrinsic stubs and the F# front end: GCM with computed register arguments and
  stack arguments, in a loop over both feat modes.

Not ported: fsc's harness/cryptotest (Wycheproof, CAVP, BouncyCastle differential, timing). It tests the
routines' bytes, which are unchanged here.

**Checked.** test-native: ALL 14 GROUPS PASSED (226 PASS lines; the 192 earlier ones unchanged). Restore
graph still free of Js and Rbt.Unicode.

## 12. Conditional-compilation symbols for the typed front end (`TypedFrontend.defines`)

**What.** `TypedFrontend.defines : string list` (default empty). Each symbol becomes `--define:X` in the checked
project's options, so `#if X` blocks are taken. The symbols are part of the key of the checked-project cache
(`withCachedProjects`), so the same files checked under different symbols are not confused.

**Why.** A source set that two compilers build during a migration needs a few `#if` blocks (for example an address
type alias that is `int64` under one compiler and `int` under the other). This is general: any host can set
symbols, as `--define` does for fsc/dotnet.

**Behaviour.** No change when the list is empty, which is the default. The JS/browser path does not set it.

**Checked.** test-native: ALL 15 GROUPS PASSED. New group `FrontendLanguageTests`, two cases: an `#if` with its
symbol defined (the alias and the constant from the taken branch), and one with it undefined.


## 13. test-native: exceptions run natively (try/with, failwith, try/finally)

**What.** Three test-only cases in `FrontendLanguageTests`, run under `SemispaceRuntime.compileAndRunNative` with
no JS runtime: `failwith` caught by a catch-all `try/with`, a raise 1..50 frames deep that is caught and then the
loop continues, and `try/finally` whose finalizer runs on both the normal path and the raising path. All pass with
no compiler change: the throw/handler machinery (LowCodeGen's exception chain slot) works natively.

**Gap found (not fixed here).** A handler that matches by exception TYPE (`| Bad code ->`, `:? SomeException`)
tests the exception's type chain with the runtime builtin `fsharp_string_contains`. Only the JS runtime provides
that builtin, so natively such code fails to compile ("Invalid primop: LowBuiltin fsharp_string_contains"). It
belongs with the native `fsharp_*` runtime builtins. The fsc OS sources use no exceptions (os/files.txt: no
try/raise/failwith), so it does not block them.

**Checked.** test-native: ALL 15 GROUPS PASSED (219 PASS lines).


## 14. `rbtc --define SYM` / `AotFrontDoor.Options.Defines`

**What.** `AotFrontDoor.Options` gains `Defines: string list` (default `[]`). `lowerSources` passes it to the
front end (`TypedFrontend.defines`, change 12) for the duration of the check and restores the previous value afterwards.
`rbtc` takes `--define SYM` (or `-d SYM`), and the flag may be repeated.

**Why.** It lets AOT builds select `#if` branches (for example `rbtc --define ADDR64` for sources shared with another
compiler during a migration).

**Checked.** test-native: AotFrontDoorTests gains "Options.Defines selects the #if branch". The `#else` branch
of the case does not type-check, so the case passes only if the symbol reached the front end.
Changes 12-14 together, on top of 4bfe2cb3: test-native ALL 17 GROUPS PASSED (263 PASS lines), and the rbtc smoke build passes.

## 15. AOT symbol alignment: `SymbolDef.Align`, honoured by `linkStatic`, module file version 2

**What.**
- `AotObject.SymbolDef` gains `Align: int`, the required start alignment of the symbol's unit in its
  section (a power of two; 0 or 1 means no requirement). Every existing producer (LowCodeGen's
  `compileProgramToAotModule`, the AOT front door's function table, the tests) sets 0, so its output
  is unchanged.
- `linkStatic` pads, with nops for `.text` and zeros for `.rodata`/`.data`, so each unit starts at a
  multiple of its `Align` in the output section. Output symbols keep their `Align`.
- RBTAOTM1 version 2:
  - each symbol record carries `u32 alignment` after `u8 exported`;
  - a section's alignment field is at least the largest symbol alignment in it (16 / 8 / 8 as before
    otherwise);
  - `readModule` rejects version 1.

**Why.** Code produced outside the compiler can depend on alignment. The crypto routines (change 13)
hold their constants 16-byte aligned relative to the routine start for legacy SSE memory operands, and
`linkStatic` placed `.text` units at `InstrAlign` (1 on x64). An explicit per-unit field keeps the
requirement opt-in. A blanket rule (for example "keep offsets modulo 16") would change the layout for
every producer.

**Checked.** Covered by the crypto AOT case of change 13, which links after an odd-sized unit and checks
the result through the file format. test-native: ALL 16 GROUPS PASSED, and the existing RBTAOTM1
round-trip and linkStatic tests still pass.

## 16. Crypto routines as an AOT module: `Js.CryptoBackend.Pack.routinesModule`

**What.**
- `routinesModule (roots: string list) : AotModule` holds `roots` and every routine they reach, one
  `.text` unit per routine (its code followed by its rip-relative constants). Each unit has `Align = 64`
  (fsc's routine alignment). `crypto_*` names are exported; helpers are not.
- Calls and jumps between routines are `CallRel` relocations against the callee's name. They are not
  patched in advance, so `linkStatic` keeps exactly the helpers a root needs and patches them where it
  places them. The module has no GC table and no other relocations.
- A host (rbtc) takes the roots from a compiled module's undefined `crypto_*` symbols, writes this
  module as a second `.rbo`, and an image linker links it like any other module. Image linkers therefore
  never call into the crypto pack at link time.

**Checked.** The new test-native crypto AOT case does the following:
- compiles `crypto_aes_init` + `crypto_aes_gcm_encrypt` calls with `AotSymbolic`;
- builds `routinesModule` from the module's undefined crypto symbols;
- runs `linkStatic [odd-sized unit; program; routines]` and puts the result through
  `writeModule`/`readModule`;
- checks that no `crypto_*` relocation is left and every routine starts 64-byte aligned;
- runs the linked `crypto_aes_init`/`crypto_aes_gcm_encrypt` from executable memory on the software and
  hardware paths against .NET AesGcm.

test-native: ALL 16 GROUPS PASSED (257 PASS lines).

## 17. `rbtc` emits the crypto routines a program calls: `AotFrontDoor.cryptoRoutinesFor`

The AOT front door installs the crypto pack. `AotFrontDoor.cryptoRoutinesFor m` builds
`Js.CryptoBackend.Pack.routinesModule` from the module's undefined `crypto_*` symbols, or gives None
when there are none. `rbtc -o OUT.rbo` writes that module to `OUT.crypto.rbo`, and its "undefined:"
list leaves out the symbols the routines provide. An image linker links both modules.

Tests (AotFrontDoorTests): a program calling `crypto_ct_eq` gets a routines module, and
`linkStatic [program; routines]` leaves no `crypto_*` reference; a program without crypto calls gets
none.

test-native: ALL 17 GROUPS PASSED (265 PASS lines).

## 18. Heap literals in AOT modules: `__rbt_heap_literals`

`AotFrontDoor.lowerSources` pools the program's string literals (both lowering hooks,
`CpsEmit.allocPermanentString` and `LowerToLowIR.allocPermanentString`; restored afterwards). Each
distinct literal is encoded once by `AotFrontDoor.stringLiteralEncoder` (the F# runtime's heap string
encoder) and padded to 8 bytes. Its value is its heap offset: `Options.LiteralAreaOffset` (default 8)
plus its blob position. `compileLowered` appends the blob to `.rodata` as `__rbt_heap_literals`
(Align 8) and its size as int64 `__rbt_heap_literals_size`, always both. The runtime copies the blob to
`LiteralAreaOffset` in each heap before the program runs.

Before this, a native string literal compiled to the JS `Undefined` placeholder. Now, with no encoder,
a literal is a compile error; a float literal is always one (no permanent number area).
`lowerSources` returns a `Lowered` record (program, table, literals).

Tests (AotFrontDoorTests): a program with three distinct literals, one used twice, gives three encoded
8-aligned objects and a matching size symbol; a program without literals gives an empty blob with both
symbols; with no encoder, compiling a literal fails.

test-native: ALL 17 GROUPS PASSED (269 PASS lines).

## 19. `HeapExhausted`: call the heap-exhausted handler explicitly

**What.**
- New runtime primop `LowBuiltin "HeapExhausted" [reason; aux]` (LowCodeGen, inline): it calls the
  configured heap-exhausted handler (`setHeapExhaustedHandler` address, or `HeapExhaustedSymbol` in AOT)
  with `reason`/`aux` in the first two argument registers and, like the allocation paths' existing call,
  also pushed as two words. It does not return; a trap follows it, and with no handler configured it is
  only the trap.
- QuoteLang marker `heapExhausted reason aux` (raw-memory mode) compiles to it.
- BuiltinMetadata: runtime domain, non-root result. IrVerify: it does not allocate (allowed under
  `noAllocationPass`).

**Why.** Runtime builtins without the JS engine cannot throw the JS RangeError the JS runtime's
allocators throw for an impossible size (`js_throw_range_error` is a js/ builtin). They end through the
same handler as a full heap instead (#20).

**Behaviour.** No change for existing code: nothing emitted the primop before.

**Checked.** Built with #20 (whose heap and string builtins are its first users); test-native: ALL 18 GROUPS PASSED at #21.

## 20. JS-free runtime builtins (`NativeBuiltins`) and the F# array allocators

**What.**
- New `compiler/Runtime/NativeBuiltins.fs` (`Js.Runtime.NativeBuiltins`, in `Compiler.fsproj` after
  QuoteLang): the JS-free counterpart of js/Runtime/BuiltinRegistry's `define` / `defineBuiltins` /
  `compileAllPending`. A `Pack` is a named set of QuoteLang definitions (`define`, `defineNoGc`,
  `defineLowLevel`, `defineGroup`, `defineGroupNoGc`); `install` adds it to a process-wide list. All
  installed packs compile as one batch, so a definition calls any other (by its marker, or by name in a
  group). The batch is lowered with its own lowering tables (`isolatedProgramTables`), so lowering it
  between a program's lowering and its `NativeFuncTable.patchFromLabels` is safe.
  - `compileJit backend jit baseRegistry`: code into the JIT region, a registry of the entry points (with
    NoSafepoint for the NoGc ones) over `baseRegistry`.
  - `compileAot moduleName options` / `compileAotRoots roots ...`: a relocatable AOT module that exports
    each builtin under its own name (an alias of its batch label) and renames its `<main>` to
    `<main>$moduleName` (not exported). With roots, only those builtins and their callees.
    `isDefined name` tells which undefined symbols of a program module a runtime module resolves.
  - `heapPack`: `heap_slots_alloc` / `heap_bytes_alloc`, the bodies of the JS registry's, except that an
    impossible size calls the heap-exhausted handler (`InvalidBlockSizeReason` = 5, aux = count; #19)
    instead of the JS RangeError.
- New `compiler/FSharp/FSharpNativeRuntime.fs` (`Js.FSharpBackend.NativeRuntime`): `arrayPack` with
  `fsharp_array_alloc_root`, `fsharp_array_alloc_raw`, `fsharp_byte_array_alloc` (the js/FSharpRuntime
  bodies); `packs`; `register ()` installs them. Hosts call it next to `Backend.install Pack.pack`.
- `SemispaceRuntime.compileAndRunNativeWith ... runtimeBuiltins ...`: compiles runtime builtins into the
  program's JIT region under the same GC trampoline and heap-exhausted handler, before the program.
- LowCodeGen: a pack inline builtin whose emitter declines (no inline form) is, in AOT code, a call of the
  external symbol, as every other builtin already is (it failed with "Invalid primop ... fsharp_array_alloc_raw";
  RB6 found this blocks AOT of 63 of 68 os/*.fs).
- test-native: `FrontendNativeTests` runs through `compileAndRunNativeWith` and gains three array
  programs (int[] of a run-time length; P[], byte[], int64[]; arrays kept and dropped across collections
  in 1 MiB semispaces). New group `NativeBuiltinsTests`: the AOT runtime module's exports, and a
  front-end program compiled AOT whose undefined array builtins a rooted runtime module defines.

**Why.** Array allocation in natively compiled F# failed: the allocators lived only in js/FSharpRuntime.
RB3's native collector will be a pack built the same way.

**Behaviour.** The JS/wasm path is unchanged (the JS engine never installs a pack and never compiles in
AOT state). `compileAndRunNative` is unchanged.

**Checked.** test-native: ALL 18 GROUPS PASSED at this commit (268 PASS lines: the earlier ones plus the 3 array programs and 2 NativeBuiltinsTests checks). Restore graph unchanged (Compiler and Compiler.FSharp only).

## 21. Native strings: literal-object encoding, UTF-8 in/out, Contains/IndexOf

**What.**
- Strings keep rbt's one heap layout (HEAP-LAYOUTS #2: header `1 | length << 8`, UTF-16 code units at
  +4, 8-byte aligned); nothing in it needs the JS runtime. New `TypedPtr.StringObject` (`Tag`, `sizeOf`,
  `encode : string -> byte[]`): the object as bytes, with no reference or address inside, for W1's AOT
  literal area (a string reference to the object at heap offset X is the value X).
- `FSharpNativeRuntime.stringPack` (NoGc unless noted):
  - `fsharp_string_utf8_length str`, `fsharp_string_utf8_encode str dst cap` (whole code points that fit
    in `cap` bytes at raw address `dst`; returns the bytes written; a lone surrogate is U+FFFD; a null
    string is empty);
  - `fsharp_string_from_utf8 src len` (allocates; a checked `allocBytes`, never the unchecked
    allocation-pointer write that QuoteLang's `Str.create` uses for short strings, which relies on the JS
    runtime's nursery reserve; one U+FFFD per invalid, overlong, surrogate or truncated byte);
  - `fsharp_string_contains` / `fsharp_string_index_of`: the bodies of `method_str_includes` /
    `method_str_indexOf`, which the JS runtime aliases these names to. Natively compiled exception
    handlers that match by type call `fsharp_string_contains` (RB7).
  - Facts for the new names in `FSharpBuiltinFacts`; marker `fsharp_utf8_decode_at` ([<QuoteBuiltin>]).
- `NativeBuiltinsTests`: UTF-8 round trips (ASCII, 2/3/4-byte, empty, invalid bytes, encoded surrogate,
  truncated), the `cap` cut, 5,000 strings across collections, Contains/IndexOf (an exception chain,
  astral characters, an empty needle), the `StringObject.encode` bytes; the AOT module exports them.

**Why.** The OS hands text to devices and files as bytes (fsc's putS read fsc's UTF-8 layout). With these,
`[<CompilerIntrinsic("fsharp_string_utf8_encode")>]`-style stubs replace those readers, whatever the heap
layout. The literal encoding is what W1 needs to emit `__rbt_heap_literals`.

**Behaviour.** No change for JS/wasm: new names only, and `fsharp_string_contains`/`index_of` keep their
JS aliases there (a pack is never installed by the JS engine).

**Checked.** test-native: ALL 18 GROUPS PASSED (282 PASS lines; NativeBuiltinsTests has 17).

## 22. machine-x64: `cpu_read_flags`, `cpu_read_rbp`, `cpu_cpuid_regs`

These three intrinsics replace the OS's raw fake-closure stubs for RFLAGS, RBP and full CPUID
(os/proc.fs `cpuFlagsInit`/`cpuidQuery`, ap.fs `panicRbpStub`, ipc.fs gcShim +1056, gpu_intel.fs
CPUID stubs). Without them, each of those sites would need executable stub pages and `call_raw`.
- `cpu_read_flags ()`: `pushfq ; pop rax`.
- `cpu_read_rbp ()`: `mov rax, rbp`. This is the frame pointer of the calling compiled function, with
  `[rbp]` = the caller's RBP and `[rbp+8]` = the return address, so stack walks can start from it.
- `cpu_cpuid_regs (leaf, subleaf, dst)`: CPUID with EAX = leaf and ECX = subleaf. It stores EAX, EBX,
  ECX and EDX as dwords at dst+0/4/8/12 and returns EAX. RBX is preserved.

**Checked.**
- Byte-level encodings are in the test-native table.
- Run-time checks:
  - leaf 0's max leaf and vendor dwords ("Genu"/"Auth"; ECX matches `cpu_cpuid`);
  - RFLAGS has bit 1 and IF set in user mode;
  - the RBP value is 8-aligned, near RSP, and has a non-zero return address above it.

test-native: ALL 17 GROUPS PASSED (268 PASS lines).

## 23. `rbtc` emits the F# runtime builtins a program calls; heap literals use the heap string layout

The AOT front door registers the F# native runtime packs (`NativeRuntime.register`) and its literal
encoder defaults to `TypedPtr.StringObject.encode`. `AotFrontDoor.runtimeBuiltinsFor opts m` builds
`NativeBuiltins.compileAotRoots` from the module's undefined symbols that an installed pack defines
(None when there are none). `AotFrontDoor.aotOptions` is the shared AOT option set. `rbtc -o OUT.rbo`
writes it to `OUT.runtime.rbo` (next to `OUT.crypto.rbo`), and its "undefined:" list is what is left
after both companion modules, which should be only the `rt_*` runtime symbols.

Tests (AotFrontDoorTests): an array program gets a runtime module and links with only `rt_*`
undefined; a program without runtime calls gets none; the default encoder is StringObject.encode.

test-native: ALL 18 GROUPS PASSED (294 PASS lines).

## 24. Native host block and heap window layout (`Js.Runtime.NativeHostLayout`)

**What.** `compiler/Runtime/NativeHostLayout.fs` describes the memory of a native (non-JS) heap.
- **Host block**: 256 bytes directly below the RuntimeContext. Its fields are negative offsets from the context
  address, so `ctxRead64`/`ctxWrite64` reach them with no ContextSize change (the context tail is full):
  Magic -8 ("RBTNHB01"), GcActive -16, GcCount -24, LiveBytes -32, CleanerBase -40, CleanerCount -48,
  CleanerCap -56, FiredBase -64, FiredCount -72, RootBase -80, RootCount -88, PermStart -96, PermEnd -104,
  EmbedderBlock -112 (the embedder's own block, e.g. the OS's per-proc block), BootInfo -120, GcFree -128
  (collector scratch), OomReason -136, OomAux -144, CopyDst -152, CopyCap -160 (graph-copy scratch),
  EntryThrew -168 (rt_closure_entry ended in an uncaught exception).
- **Heap window**: `[host block | context (1568) | heap base: 8-byte null word | permanent area | semi A | semi B]`,
  contiguous, all refs below 4 GiB. The permanent area starts at `PermanentAreaOffset` = 8 (heap literals baked
  by the AOT image are relative to it; the collector never moves it). `NativeHeapWindow.layout` computes it.
- Cleaner entries are 16 bytes: (ref, cookie).

**Why.** Many small per-process heaps (the fsc OS model) need per-heap collector state, weak cleaner tables
and a strong root table that the runtime and the embedder both find from R14 alone.

**Risk.** None for JS/wasm: a new file that nothing in the JS path uses.

## 25. Native host pack (`compiler/NativeHost`, pack `native-host`) and its stubs

**What.** New project `Rbt.Compiler.NativeHost` (`Js.NativeHostBackend.Pack.pack`, installed with
`Backend.install` like the other packs). Builtins (all `[<CompilerIntrinsic>]`-reachable, x64 only):
- `ctx_self_addr`, `ctx_read64 off`, `ctx_write64 off v` (writing offset 0 also moves R12), `reload_alloc_ptr`,
  `gc_slot_bytes` (4), `obj_addr r` (absolute address of a reference).
- `call_raw0..call_raw3 code a b c`: call raw machine code at address `code` with the SysV ABI (RDI, RSI, RDX;
  result RAX). R12 is synced before and reloaded after; the callee must preserve the SysV callee-saved registers
  (it does) and not touch the heap. Replaces fsc's fake closures `[0][code]`.
- `call_closure0 c`, `call_closure1 c x`: call a real F# closure given its absolute address (Core lowering to a
  plain closure call).
- `process_switch save load ctx`: save RSP/RBP/RBX in `save` (24 bytes), load them from `load`, switch heap
  (R14 := ctx + 1568, R12 := [ctx]); a new process starts in `rt_proc_entry` (see below), `proc_entry_addr ()`.
- `root_set i v`, `root_get i`: the host's strong root table (traced by the collector).
- `cleaner_add obj cookie`: register a weak cleaner entry; 1 = added, 0 = table full.
- `closure_entry_addr ()`, `closure_thunk_write dst record`: the raw-callable door into a closure (below).

Stubs (`Js.NativeHostBackend.Stubs`, StructuredAsm, JIT via `compileJit` or AOT via `aotStubs`):
- `rt_proc_entry`: first code of a new process; calls the unit->unit closure in RBX; traps (0x50) if it returns.
- `rt_closure_entry`: **native entry contract** (raw code -> F# closure). SysV: RDI = entry record (outside any
  heap: +0 context address, +8 root-table index of the pinned closure), RSI/RDX = the closure's arguments
  (curried 2-argument closures get both), result in RAX. Saves the SysV callee-saved registers, sets R14/R12 from
  the record's context, sets Context.EntryRBP when it is 0, links a catch frame, calls the closure by the
  internal convention, writes R12 back, restores EntryRBP. An exception the closure does not catch ends at the
  entry: result 0, host EntryThrew = 1, the exception in Context.ExceptionValue. Rules for callers: CLD first;
  XMM registers are clobbered; a closure entered while compiled code of the SAME heap is live below (an
  interrupt, or raw code reached by call_raw from that heap) must not allocate (and an interrupt entry must not
  throw). `closure_thunk_write` writes a 22-byte x64 thunk (`mov rdi, record; mov rax, rt_closure_entry;
  jmp rax`), so one address is a raw entry for one closure.
- `rt_gc`: the GC trampoline glue (native args frame pointer, stack pointer) to a collector routine
  (`rt_gc_collect`, in the native runtime pack that follows this change). `rt_oom`: records reason/aux in the
  host block and traps (0x51). Names match the AOT front door's `GcTrampolineSymbol`/`HeapExhaustedSymbol`.
- `rt_kernel_start` (AOT only, self-contained asm): image entry for the UEFI stub (RDI = boot info, RSI =
  `<main>`). cli, cld; the boot window is `[bootInfo+0x90, + [bootInfo+0x98])` (EfiLoaderData the stub
  allocated); when it is missing or smaller than KernelWindow.minimumBytes, one line on COM1 and halt. Layout as
  `rt_heap_window_init`: header page and tables zeroed, `__rbt_heap_literals` (`[__rbt_heap_literals_size]`
  bytes) copied to heap offset 8 (= AotFrontDoor LiteralAreaOffset), semispaces after them, the last
  KernelWindow.StackBytes (1 MiB) the kernel stack; context and host block filled (BootInfo too); RSP := window
  end, FP = 0, `<main>(ctx)`; halts if it returns.
- `Stubs.runtimeModule window collector`: the stubs as one AotModule for osimg (`collector = None`: rt_gc
  traps, for images that never collect). Symbols carry no alignment requirement (they are packed back to back). References only `__rbt_functable`, `__rbt_heap_literals`,
  `__rbt_heap_literals_size` (and the collector symbol).

`Js.NativeHostBackend.NativeHeapHost`: an in-process host (`NativeHeap` windows in unmanaged memory, `run`
compiles a program and the stubs into one JIT and runs `<main>` on a chosen heap) used by the tests.

**Tests.** test-native group `NativeHostTests`: context builtins and `call_closure1`; `process_switch` coroutine
ping-pong between two stacks; `rt_closure_entry` reached through `call_raw3` with a 1-argument closure, a curried
2-argument closure, an uncaught throw (result 0, EntryThrew 1) and a call after it, plus `root_set` and
`cleaner_add`; `runtimeModule` exports and references. Run: `rbt_native.sh` (test-native ALL 18 GROUPS PASSED).

**Risk.** None for JS/wasm: a separate project; nothing in the shared code paths changed.

## 26. AOT front door installs the native-host pack; `rbtc --kernel` writes the kernel runtime stubs

`AotFrontDoor.installPacks` adds `Js.NativeHostBackend.Pack.pack`, so OS intrinsics such as obj_addr,
ctx_*, process_switch, call_closure*, call_raw* and root_* compile through rbtc.
`AotFrontDoor.kernelRuntime ()` is `Stubs.runtimeModule KernelWindow.standard None`.
`rbtc --kernel` writes it to `OUT.kernel.rbo`, so its rt_* symbols drop out of the "undefined:" list.

Test (AotFrontDoorTests): a program calling `ctx_self_addr` and allocating an array, linked with its
runtime builtins module and the kernel stubs (roots `<main>`, the function table, rt_kernel_start),
leaves nothing undefined.

test-native: ALL 19 GROUPS PASSED (299 PASS lines).

## 27. Intrinsic stub arguments are passed as the 64-bit value of their declared type

**What.** `lowerIntrinsicCall` (change 4) widens each argument with `coerceIntExpr W64`: a 32-bit `int` is
sign-extended, a `uint32` zero-extended (narrower integers are already canonical). Before this, arguments went
"in their own representation", and the register of a 32-bit int may hold anything above bit 31.

**Why.** It was a real bug. In `ptrRead32Off base o` with `o` computed by int arithmetic that wraps through
`Int32.MinValue` and cannot be folded, the offset register kept the carry. The address was then 4 GiB off, and the
OS prelude probe (change 28) segfaulted. Constant-folded ints hid it. Every machine-x64 and crypto-x64 builtin wants the
canonical value or only the low bits (RB2 checked): `_off`/`_idx` offsets, indexes and scales, VMCS field encodings,
the invept type, port numbers and crypto lengths. Behaviour changes only for int arguments of intrinsic stubs.

**Checked.** IntrinsicStubTests gains a case: a wrapped, non-folded `int` and its `uint32` passed to a raw
multiply-add builtin must arrive as -2147483640 and 2147483656.


## 28. test-native: the OS intrinsic prelude probe (`OsPreludeProbeTests`)

**What.** A test-only group. `test-native/OsPrelude.fs.txt` is a copy of the fsc tree's `os/rbt_prelude.fs`: the
123 CompilerIntrinsic stubs of fsc's prelude with the int32-port signatures (`int64` addresses and machine words,
`int` offsets, indexes, values, ports). It is copied so that test-native never reads the fsc tree. A probe program is
compiled with that file as the first source:
- **Run** natively against a host buffer (above 4 GiB when the host allocates there, as on x86-64 Linux), 16 checks:
  - `ptrRead64` and `ptrWrite64`;
  - `ptrWrite8` and `ptrWrite16` keep only their width, and `ptrRead8` and `ptrRead16` zero-extend;
  - `ptrRead32` returns the raw bits as an `int` (`-1`, `Int32.MinValue`), widened by `int64` and `uint32` as F# says;
  - the `_off`/`_idx` forms take negative `int` offsets and indexes, and `int` offsets computed with int arithmetic
    that wraps through `Int32.MinValue` and that the compiler cannot fold;
  - `memCopyWords` with an `int` count, `cpuXchg64`, `rdtsc`, pause, the fences and `clflush`;
  - CPUID leaf 0, `cpuReadCS` and `cpuReadRsp`;
  - a `[<RawOverlay>]` record through `structAt`, with plain fields and bitfields.
  The host also checks the bytes the program wrote.
- **AOT** (`AotFrontDoor.compile`): the same program also calls every privileged intrinsic: port I/O, the CRs,
  the MSRs, lidt/lgdt/ltr, hlt/cli/sti/wbinvd/swapgs/ud2, VMX, SVM and clflushopt. Those calls sit on a branch
  that never runs. The text must contain each of the 33 instruction encodings, and the only undefined symbols may
  be the runtime's (`rt_gc`, `rt_oom`).

**Why.** The machine pack's own tests (change 5) call the builtins with `int64` arguments. The OS calls them through
the prelude's signatures, with `int` values. This combination is what found the widening bug fixed in change 27.
The group also records the coverage behind it. Every machine builtin the OS prelude names is provided by machine-x64.
The others are the runtime's (`obj_addr`, `ctx_*`, `call_*`, `process_switch`: native-host pack) and
`crypto_*` (crypto-x64). This matches the front-end coverage run (W7).

**Checked.** Changes 27 and 28 on top of cf47ddd2: test-native ALL 20 GROUPS PASSED (301 PASS lines). The new group's two lines pass (16 run checks with the buffer above 4 GiB, 33 encodings), and so does IntrinsicStubTests with the widening case.


## 29. Typed front end: units of measure take the shape of their numeric type (branch fsc-os-w7)

**What.** `TypedLower.planShape` and `typeDefinitionName` map FSharp.Core's measure-annotated primitives
(`int64<'u>`, `int<'u>`, `float<'u>`, `float32<'u>`, `decimal<'u>`, the sized ints, `nativeint<'u>`) to the shape
of the primitive they annotate (`measureAnnotatedPrimitive`).

**Why.** FCS keeps `int64<kva>` as an entity of its own (`Microsoft.FSharp.Core.int64`1`), and `StripAbbreviations`
does not remove it. Every unit-annotated value got `UnknownValue`, so the first conversion failed:
`typed-lower: unsupported scalar conversion UnknownValue -> IntValue (W64, Signed)`. The OS's typed-address layer
(`os/addr.fs`: `KPtr = int64<kva>`, `BufH = int<bufh>`, ...) is built on units, so this blocked it. Found by the W7
coverage harness. Units are erased at run time, so the primitive's shape is the exact representation. JS behaviour:
unit-annotated values used to be `UnknownValue` there too, and now they get the primitive's shape (a fix, not a
regression).

**Checked.** test-native: FrontendLanguageTests gains "units of measure take the shape of their numeric type"
(`int64<kva>` arithmetic and conversions, a 64-bit value above 2^32, `int<bufh>`, `float<m>`). Without the change it
fails with the error above. With it: test-native ALL 17 GROUPS PASSED.

## 30. Native-host runtime: the Cheney collector with cleaners, heap windows, graph copy (`Js.NativeHostBackend.Runtime`)

**What.** `compiler/NativeHost/NativeHostRuntime.fs`, a `NativeBuiltins` pack (QuoteLang, all NoGc except
`gc_collect`):
- `rt_gc_collect fp sp`: the collector of the current heap (R14), behind the `rt_gc` stub. Cheney copy; roots are
  the context root words (ExceptionValue, EmbedderStateRoot, EmbedderModuleRoot), the linked root frames of
  compiled code (GcRootSpillBase: bitmap frames and argument-area frames) and the host's strong root table. Scan
  rules and object sizes are SemispaceRuntime's. Only references into the current from-space move, so the
  permanent literal area is never copied. Then the cleaner pass: a survivor's entry gets the new reference; a dead
  object's entry is dropped and its cookie appended to the fired list (no code runs in the GC; the embedder drains
  the list at safe points, e.g. the OS's bufDrainReleases). Writes GcCount, LiveBytes, the semispace swap, and
  AllocPtr last. To-space overflow records OomReason 0x101 / unknown heap tag 0x102 in the host block.
- `gc_collect ()`: collect now from compiled code (a safepoint call); returns the live bytes.
- `rt_heap_window_init start total permSrc permBytes cleanerCap rootCount`: lay out a heap window in caller-owned
  memory (start 4 KiB aligned): host block and context in the first page, permanent area copied to heap offset 8,
  tables at the end, two semispaces between; returns the context address. Same layout as rt_kernel_start.
- `rt_copy_graph ref dstCtx`: copy the graph reachable from `ref` (current heap) into the current semispace of the
  idle heap `dstCtx`; returns the reference in the destination heap (0 when it does not fit). The source is not
  modified; the destination's other semispace serves as the forwarding hash table. For spawning a proc: its
  closure is built in the parent's heap and copied into the child's.
- `Runtime.aotModule options`: the pack as its own AOT module ("native-host-runtime"), to link with
  `Stubs.runtimeModule window (Some "rt_gc_collect")`.

`NativeHeapHost.run heap table collect prog` now puts the runtime in the JIT when `collect` (rt_gc -> rt_gc_collect).

**Tests.** test-native `NativeHostTests`: gate S2 in-process. Two procs, each with its own heap (A by the host, B
laid out by `rt_heap_window_init` from F#), the worker closure copied from A into B with `rt_copy_graph`, 12 rounds of
`process_switch` ping-pong, each round allocating 2000-element lists in both heaps: 6 collections in A, 5 in B,
every result right, cleaners fire in both heaps (cookies of the right heap only), `gc_collect` at the end. Also the
runtime AOT module's exports. Run: `rbt_native.sh` (test-native ALL 19 GROUPS PASSED, 300 PASS lines).

**Risk.** None for JS/wasm: the native-host project only.

## 31. `rbtc --kernel` links the collector: kernel stubs call `rt_gc_collect`; one runtime module for program + stubs

`AotFrontDoor.installPacks` installs the native-host runtime pack (`Js.NativeHostBackend.Runtime.pack`)
with NativeBuiltins. `kernelRuntime ()` builds the stubs with the collector `rt_gc_collect`.
`runtimeBuiltinsForAll opts mods` roots one runtime module at the undefined symbols of all of `mods`
that an installed pack defines. For a kernel that is `[program; stubs]`, so the collector,
`gc_collect` and the F# runtime builtins come out together, with no duplicates. `rbtc --kernel` writes
OUT.kernel.rbo and OUT.runtime.rbo that way. rbtc's "undefined:" list is filtered against every module
it writes, including OUT.rbo itself.

test-native: ALL 20 GROUPS PASSED (304 PASS lines). The `rbtc --kernel` smoke leaves nothing
undefined (runtime module 6,963 bytes of text with the collector).

## 32. `NativeBuiltins.isDefined` computes the defined names once

**What.** `isDefined` caches the set of names the installed packs define, keyed by the installed pack names
(defining a pack compiles its quotations; rbtc calls `isDefined` for every relocation symbol).

**Behaviour.** Same answers; a new `install` invalidates the cache.

**Checked.** test-native: ALL 20 GROUPS PASSED with W3a-5/6 on fsc-os 51b01f63 (309 PASS lines).

## 33. Native `str_concat` / `str_eq`

**What.** `FSharpNativeRuntime.stringPack` defines the shared-ABI builtins the F# front end emits for string
`+` (`str_concat`, allocates with a checked `allocBytes`, operands opened after it) and `=` (`str_eq`,
NoGc, a JS bool 5/4). A null operand is the empty string, as in .NET. Natively, `invalidArg` and every
other message built with `+` failed with "Invalid primop: LowBuiltin str_concat".

**Behaviour.** JS/wasm unchanged (the JS runtime keeps its own definitions; packs are not installed there).

**Checked.** test-native: NativeBuiltinsTests `str_concat / str_eq` (astral characters, a null operand);
FrontendLanguageTests string case (W3a-6).

## 34. `SemispaceRuntime` literal area; type-matching exception handlers run natively

**What.**
- `SemispaceRuntime(semispaceBytes, ?poisonOldSpace, ?literals)`: an optional literal area copied to heap
  offset 8, before the semispaces (which start at the next 4 KiB boundary; the first allocation is the
  start of semispace 0). This is the layout of an AOT image's `__rbt_heap_literals` (values = 8 +
  position, `AotFrontDoor.LiteralPool(8L, StringObject.encode)`), which RB3's rt_kernel_start also uses.
  The collector moves only from-space objects, so literals stay put.
- `SemispaceRuntime.compileAndRunNativeWithLiterals ... literals ...`.
- test-native FrontendLanguageTests lowers with a literal pool and runs with the runtime builtins and the
  literal area. New cases (RB7's repros): an F# exception matched by type (`| Other _ -> | Bad code ->`),
  an inner handler that lets another exception type through to the outer one, a `:? ArgumentException`
  test on `invalidArg` vs `failwith`, and string literals with `+` and `=`.

**Behaviour.** No change without `literals` (the layout is the old one).

**Checked.** test-native: ALL 20 GROUPS PASSED on fsc-os 51b01f63 (309 PASS lines; FrontendLanguageTests 10 cases, 4 new).

## 35. Typed front end: `[<NoAlloc>]` marks (`TypedLower.noAllocFunctions` / `isNoAllocLabel`)

The front end now records which functions carry `[<NoAlloc>]`. The check itself is
`IrVerify.noAllocationPass` over LowIR, which the AOT front door wires in (RB3).
- The attribute is matched by simple name (`noAllocAttributeNames`, default `NoAllocAttribute`), from any
  namespace. The OS prelude declares its own.
- The record holds the HighLang name of each marked specialization, plus every function created while
  lowering it: local functions, lambdas and lowering helpers. A closure defined inside a NoAlloc
  function is therefore checked as part of it.
- `noAllocFunctions ()` returns that set for the last `buildEntryMain`. `isNoAllocLabel` matches LowIR labels,
  which may carry uniquification's `$<n>` suffix.

**Checked.** The new test-native NoAllocMarkTests case lowers a source with:
- a marked function using a local recursive helper, which is marked and clean under the pass;
- an unmarked allocating function, which is not marked;
- a marked function that calls the allocating one, which the pass blames.

test-native: ALL 21 GROUPS PASSED (307 PASS lines).

## 36. Typed front end: static scalar globals (`TypedLower.staticScalarGlobals`, `__rbt_statics`) (branch fsc-os-w7b)

Option, off by default (the JS/wasm path is unchanged); the AOT front door turns it on. Module-level
integer scalars - mutable ones, and immutable ones with a computed initialiser - no longer live in
one-field cells in the module record. They live in one static, non-moving data area, 8 bytes each,
at `__rbt_statics + 8*i`, read and written with W64 Load/Store at `Intrinsic.SymbolAddress` +
offset. The area belongs to no heap: every heap and CPU running the code sees the same words, and
no collector or graph copy (`rt_copy_graph`) touches it. A value with an integer-literal
initialiser starts with that value in the area; any other is written by its initialiser in file
order. Immutable literal constants stay inlined; floats and references keep module-record slots.

- `TypedLower.lastStaticsLayout ()` returns the layout (`Slots`: name, offset, initial value;
  `Size`; `Bytes`). `AotFrontDoor.Lowered.Statics` carries it; `compileLowered` appends it to
  `.data` as exported symbol `AotFrontDoor.StaticsSymbol` (8-aligned, at least 8 bytes).
- JIT: the host gives the area an address through `LowCodeGen.setJitSymbolResolver`.
- test-native `StaticScalarGlobalsTests`: option off; JIT with a host block (writes land in it);
  AOT symbol in `.data` with the literal initial values and relocations to it.

## 37. The AOT front door always defines `RBT`

`AotFrontDoor.CompilerDefine = "RBT"` is passed to the front end ahead of `Options.Defines`, so a source
can tell an rbt build from another compiler's with `#if RBT` (ADDR64 alone can't: fsc's --int32 sets it
too). Test (AotFrontDoorTests): a program whose `#else` branch does not type-check compiles without
any Defines.

test-native: ALL 22 GROUPS PASSED (318 PASS lines).

## 38. Spawn copy with a module slot set (RC.md 9.3): `rt_copy_graph root dstCtx moduleRec slotSet`

**What.** `rt_copy_graph` takes the module record (`moduleRec`, 0 = the current heap's ctx EmbedderModuleRoot)
and a slot set: 0 = every slot, else the address of `{ u64 wordCount; u64 bits[wordCount] }`, bit i = module
record field i is copied. The record is copied first and its unselected fields are zeroed before the scan, so
nothing reachable only through them reaches the child; the copy becomes the destination's EmbedderModuleRoot.
Values outside the current from-space (literal area, `__rbt_statics`, raw memory) are never copied, so module
scalars under StaticScalarGlobals stay shared. The front end (RB6) passes a heap-entry root's slot set through a
hidden argument (`heap_entry_slots f`). Host block: CopyModule -176, CopySlots -184 (copy scratch).
`NativeHeapHost.run` also compiles every installed NativeBuiltins pack (the F# runtime's allocators) after the
collector.

**Tests.** test-native `NativeHostTests`, S2 9.3 cases (a), (d), (f) in-process: a proc's closure in a per-proc
module global survives its collections and is called after them; the two procs' globals stay independent (A
reads its own closure every round while B reassigns its copy); a 4000-element module array outside the slot set
never reaches the child (the child heap holds 144 bytes after spawn). ALL 20 GROUPS PASSED.

## 39. native-host: `call_closure0/1` state their result kind (Int)

**What.** The closure calls `call_closure0/1` lower to now state their result as a raw Int, as the intrinsics are
declared (`int`/`int64`; unit results are ignored). With no stated kind LowerToLowIR rejected 20 of the 68 OS
files ("the result of a call of closure ... has no stated kind", ipc.fs gcPinCall0/1, gcRunAllCleaners, ...).
Test: a unit closure through `call_closure0` in the context case.

## 40. AOT front door checks `[<NoAlloc>]` (`AotFrontDoor.verifyNoAlloc`)

**What.** After lowering, when the program marks any function `[<NoAlloc>]` (TypedLower.isNoAllocLabel),
`IrVerify.noAllocationPass` runs over the LowIR program with `AotFrontDoor.builtinEffects ()`. A runtime builtin
(installed NativeBuiltins pack) has its definition's effect (`define` MaySafepoint, `defineNoGc` NoSafepoint). An
installed inline builtin otherwise: Allocates -> MaySafepoint, else NoSafepoint (code generation only calls out to
the runtime builtin of the same name, already covered). Indirect calls are not allowed. A violation fails the compile with each call chain. For the
kernel (PID 0 never allocates) and ISR / closure-entry code under the native entry contract.

**Known limits.** A builtin that is neither a runtime builtin nor an inline one counts as a violation (it could not
link anyway). HL optimisation can inline a small non-recursive marked function
into an unmarked caller, so the check never sees it as a root (RB2's note). Kernel entry points are reached
indirectly, so they stay roots.

**Tests.** test-native `NativeHostTests`: a recursive NoAlloc function using native-host builtins, and one reading a
list (inline head/tail), compile through the AOT front door; a NoAlloc function whose callee allocates a list fails, naming the chain. ALL 22 GROUPS PASSED.

## 41. Branch rebased onto master f4c09c08 (2026-12-16)

At the user's request, fsc-os was rebased onto master f4c09c08 ("Remove Rbt.* prefix sniffing in
ProjectResolve; require explicit package:<id> opt-in"). The stream merges were linearized: 43 commits,
same content. The heads before the rebase are kept as tags `pre-rebase-1216/<branch>`, along with the
fsc pins `pre-rebase-1216/pin-RC.6` (76478657) and `pin-RC.7` (51b01f63).

The rebase reordered the union-resolved lists (this file, test-native's Program.fs groups and its
fsproj), so they are restored here to their pre-rebase content. With this commit the tree equals the
pre-rebase head plus f4c09c08.

f4c09c08 does not affect this branch. The AOT front door and rbtc pass source files directly
(`TypedLower.setSourcePaths`) and declare no input projects, so `ProjectResolve` (prefix sniffing,
package harvest, `package:<id>`) is never consulted. No `package:<id>` opt-in is needed.

## 42. Typed front end: heap-entry roots, per-root slot sets, hidden slot-set arguments (branch fsc-os-w7b)

RC.md 9.3. Option `TypedLower.heapEntryCheck` ("off" by default; the AOT front door takes
`Options.HeapEntryCheck`, default "report" until the OS marks its roots, "error" from S2).
- A HEAP-ENTRY PARAMETER is a function-typed parameter carrying an attribute named in
  `heapEntryAttributeNames` (default `HeapEntryAttribute`, the OS's `RcAttrs`), or any
  function-typed parameter of a function in `heapEntryFunctions` (`Options.HeapEntryFunctions`).
  A function passing its own parameter on to one makes that parameter one too.
- Each call site passing anything else is a ROOT. Its reach is the module values the closure names,
  closed over the functions it calls and function-typed values. A reached module-level heap value
  that is mutable (`let mutable` non-scalar, an array, a record with a mutable field, a BCL
  collection) without `[<PerProc>]`/`[<Immutable>]` (settable name sets) is a violation; "error"
  fails the compile naming the binding and the root site.
- `TypedLower.lastHeapEntryRoots ()` / `AotFrontDoor.Lowered.Roots`: per root, the site, the
  module-record slots it reaches (static scalars excluded) and the violations. `compileLowered`
  emits each slot set in `.rodata` as `__rbt_slots$i`: `u64 wordCount; u64 bits[wordCount]`, bit j
  = module-record field j (the format RB3's `rt_copy_graph root dst moduleRec slotSet` reads).
- HIDDEN SLOT-SET ARGUMENTS: every heap-entry parameter adds a hidden trailing parameter; a root
  call passes `&__rbt_slots$i`, a pass-through forwards its own, and inside the API
  `[<CompilerIntrinsic("heap_entry_slots")>] f` reads it (0 when the analysis is off = copy all).
  A heap-entry function used as a first-class value is an error.
- test-native `HeapEntryRootsTests` (attributes declared in a module `RcAttrs`): root found through a
  pass-through, slot set = exactly the reached heap values, the .rodata bitmap, the relocation at the
  call, JIT `heap_entry_slots` returns the resolved address, error for an unmarked mutable array,
  `HeapEntryFunctions` by name.

## 43. native-host: closure thunks shift arguments (plain SysV callers)

`closure_thunk_write dst record` now writes a 28-byte thunk
(`mov rdx, rsi; mov rsi, rdi; mov rdi, record; mov rax, rt_closure_entry; jmp rax`;
`closureThunkSize` 22 -> 28). A raw caller (ISR stub, SYSCALL stub, `call_raw*`) passes
arg1 in RDI and arg2 in RSI like any SysV function. rt_closure_entry itself is unchanged
(RDI = record, args RSI/RDX). This is the OS layer's `fsharpEntry1/2` (os/stubs.fs).
Test: the rt_closure_entry case also runs a 1-arg and a 2-arg closure through thunks in
executable memory (`callRaw2 thunk a b`; 807 and 63).

## 45. QuoteLang strings fit below AllocEnd; native `Substring` / `String(char[])`

**What.**
- QuoteLang `Str.create` / `Str.sub` (Compile.fs `jsStringAllocExpr`) wrote a string of fewer than 16384
  code units at the allocation pointer, unchecked: the AllocPtr safepoint only guarantees the pointer is
  below AllocEnd, and the JS runtime's 64 KB nursery reserve (Context.nurseryReserveBytes) absorbed the
  rest. A runtime without that reserve (SemispaceRuntime, the OS heaps) had the string written past the
  end of its semispace, where the next collection's copies overwrote it. Now `allocAtPtrExpr`: the
  allocation pointer when `ptr + size <= AllocEnd` (a ctx load and a compare), else the checked
  AllocBytes. The same for `Str.literal`, the runtime string literals and `Num.create` (16 bytes); the
  8-byte one-unit strings need no check (both ends 8-aligned). `RuntimeContextLayout.AllocEnd = 8`.
- A pre-built RangeError thrower (`js_throw_invalid_string_length` etc., `TypedPtr.PrebuiltRangeError`)
  in code for a host that does not define it (JIT: not registered; AOT: not in ExternalBuiltinSymbols)
  calls the heap-exhausted handler with reason `UndefinedThrowerReason` = 6, aux = the error's index.
  BuiltinMetadata classifies the five throwers JavaScript-domain without the JS pack (the JS pack's facts
  still win where it is installed).
- `FSharpNativeRuntime.stringPack`: `fsharp_string_substring` (Str.sub; port of method_str_substring,
  which the JS host aliases) and `fsharp_string_from_char_array` (Str.create), both emitted by the
  F# front end.

**Behaviour.** JS/wasm: a short string or literal near AllocEnd now goes through AllocBytes (a collection)
one reserve earlier instead of being written into the reserve; the thrower calls are unchanged (registered
there). No JS build here (verified on the other machine).

**Checked.** test-native: ALL GROUPS PASSED (see the commit). New: NativeBuiltinsTests "substrings
filling 64 KiB semispaces to the edge" (3000 ~1.8 KB substrings, each checked against the source before
and after the next one is made, > 50 collections); FrontendLanguageTests "String(char[]) and Substring
across collections". Written to fail without the check (a string committed past AllocEnd is overwritten by the next collection's copies).

## 46. Raw overlays: `overlaySizeOf<'T> ()` (intrinsic `overlay_size_of`)

A stub `[<CompilerIntrinsic("overlay_size_of")>] let overlaySizeOf<'T> () : int` is lowered by the
front end itself (no language pack) to the integer constant `RawOverlay.sizeOf` of 'T: the end of
its last field or bitfield container (`layoutSize`, no tail padding). 'T is resolved under the
current specialization, so generic helpers (`overlayAt<'T> k i`, layer v1 mem.fs/hw.fs) get the size
of each instantiation. A type argument that is not a `[<RawOverlay>]` record is a compile error
naming the type. Names: `RawOverlay.sizeIntrinsics` (settable). test-native `RawOverlayTests`:
`{ A: int64; [<Bits 3>] B: int; C: byte }` = 13, `{ a: int; b: int64 }` = 16,
`{ [<Bits 3>] x; [<Bits 5>] y; z: byte }` = 5, the size through a generic function and an indexed
overlay built from it, and the non-overlay error.

## 47. AOT code calls closures without the JIT's exec-interval guard (branch fsc-os-w2s2)

`CallIndirect` (and the this-call form) guarded the target with a walk of the JIT's
executable-interval table, read through `movabs` of fixed process addresses
(`JitCompiler.ExecIntervalCountAddress`, 0x530000000000). AOT code (`CodegenThread.AotState`)
has no such table, so a booted image faulted at its first closure call (S2). Under AOT the
guard is now a direct jump to the call. test-native FrontendNativeTests: the AOT text of a
closure-calling program contains neither address.

## 48. Heap-entry roots: a root naming a local closure reaches its definition (branch fsc-os-w2s2)

`start worker` with `let worker () = ...` local to the caller found no reach: the root's
expression names only the local, and `referencedTops` sees module-level tops. The scan now
collects the caller body's local bindings (`let`, `let rec`) and follows every local the root
names, transitively, through its bound expression. Before, such a root got an empty slot set
(`rt_copy_graph` copied no module values) and escaped the mutable-global check. test-native
HeapEntryRootsTests: a local closure through a local `let rec` reaches exactly its
`[<PerProc>]` global; a local closure reaching a plain module array fails.

## 49. Raw overlays: unit-of-measure fields take their primitive's width (branch fsc-os-rb8b)

A `[<RawOverlay>]` field typed `int<sid>`, `int64<kva>`, `int16<m>` (FSharp.Core's measure-annotated
abbreviations, entities of their own such as `int`1`) failed with "an overlay field is an integer,
bool, char or float". `RawOverlay.fieldWidth` now maps them through `measureAnnotatedPrimitive`
(moved here from TypedLower, which calls it), so they lay out and read exactly like the primitive:
4/2/8 bytes, signed reads sign-extend. The OS overlays carry units (`int<regoff>`, `int<bytes>`).
test-native RawOverlayTests: `{ a: int<sid>; b: int16<sid>; c: int64<kva>; d: byte }` stores -7, -2
and a 64-bit value at 0/4/8, the byte at 16, reads them back signed, size 17.

## 50. rbtc --run: compile and run the entry natively in-process (branch fsc-os-rb8b)

`rbtc --run [--buffer BYTES] [--dump WORDS] [--entry NAME] [--arg N]... [--define SYM]... FILE...`
JIT-compiles the sources (same front end and defines as the AOT path, `AotFrontDoor.runNative`) and
runs the entry in the rbtc process, printing `result N`. `--buffer` passes the address of BYTES of
zeroed host memory as the first argument; `--dump` prints its first WORDS int64 words as `wI V`.
Plain scalar programs only (no F# runtime builtins, no kernel runtime; 1 MiB semispace). Purpose:
fsc-side claims that run ONE F# source under fsc and under rbt and compare (first user: the
overlay sign/width parity claim, fsc scripts/test_struct_sign_parity.sh). Checked: that claim's
source gives result 0 and the expected 30 words; test-native unchanged (ALL 23 GROUPS PASSED).

## 51. Self tail calls run in constant stack (branch fsc-os-w2t)

F# compiles a direct self tail call of a `let rec` to a loop, and OS code relies on it for deep
recursion. Native code made a real call per level (64 bytes or more): S2's proc B used 257 KB of
stack to build a 4000-element list. `LowIR.selfTailCallsToLoops`, run by both native codegen
entries (`compileProgramToBytes`, `compileProgramToCfg`) after semantic-builtin normalisation,
rewrites `Call(r, self, args, Return r)` (also through `LetAtom` aliases of `r`) into a jump: the
body moves into a join block whose parameters are fresh copies of the function's, the entry
jumps there with the parameters, and each self tail call jumps there with its arguments
(GotoArgs, lowered to parallel moves). Local `let rec` (lifted functions with an env parameter),
calls in if/elif/match branches and loops included. Left alone: functions with a `this`
parameter, and functions containing a catch frame (a call inside a try is not a tail call).
Non-tail self calls still recurse. test-native FrontendNativeTests: 1e6 levels (top-level, and
local capturing a value through if/elif) on a 16 MiB thread, a list build plus match-driven sum
with collections across the loop, and a non-tail recursion. Booted S2: proc B's stack use
went from 257 KB to 1.8 KB.

## 52. Typed front end: `[<NoAllocArg>]` parameters (branch fsc-os-w2n)

For a function-typed parameter whose argument runs where it must not allocate (an ISR handler,
a raw native entry; stubs.fsi). The attribute is matched by simple name
(`TypedLower.noAllocArgAttributeNames`, default `NoAllocArgAttribute`). A function that passes
its own parameter on to one makes that parameter one too. At every other call site the argument
must be a lambda (FCS eta-expands a function passed by name into one), and that lambda is
lowered as NoAlloc: its function and the functions created inside it join
`noAllocFunctions`, so the AOT front door's `[<NoAlloc>]` check covers it, callees included.
The other accepted argument is a `[<NoAlloc>]` function value. Anything else (a closure held in
a variable, a call result) fails the compile, naming the file, line, argument and callee.
test-native NoAllocMarkTests: a lambda passed directly and one passed through a pass-through
are both marked, and only the allocating one is flagged; a closure variable is a compile error.

## 53. native-host: rt_copy_graph adopts cleaner entries (spawn copy)

After a successful `rt_copy_graph root dstCtx moduleRec slotSet`, every cleaner entry of the
source heap whose object was copied gets an entry in the destination's cleaner table: the
copy's reference with the same cookie (up to the destination's capacity). The host then walks
the destination's fresh table and adopts the resources the cookies stand for (the OS: rt.fs
`cleanerKindWithAdopt`, e.g. a ref-counted buffer handle held by the parent and the child).
The lookup uses the copy's forwarding table (the destination's to-space); the source heap is
not modified. Test: S2 (twoHeapsCase) gives a list reached by the worker a cleaner in A; B's
table holds one entry with that cookie right after the copy, which stays live in B.

## 54. F# integer division throws as .NET does; an uncaught AOT throw traps (branch fsc-os-w2d)

Under the F# front end, `x / 0` and `x % 0` now throw System.DivideByZeroException (at every
width, signed and unsigned). `MIN / -1` and `MIN % -1` throw System.OverflowException at int32
and int64. Both are ArithmeticExceptions. Before, LowCodeGen.checkedDivRem gave 0 and MIN (with
MIN % -1 = 0). The tests are added in TypedLower (`intDivRemChecked`, reached through
`intBinaryForShape`), so this is a per-front-end choice. The machine IDiv/IRem keep the JS/wasm
semantics, and the JS front end is unchanged. A literal divisor other than 0 and -1 compiles
without the tests. The 8- and 16-bit types are computed at 32 bits, so `-128y / -1y` is -128y,
as in .NET.

AOT ThrowWithUnwind: the JIT's throw diagnostics (counters at the fixed process address
StableAlloc.ThrowWithUnwindCountAddress) are no longer emitted into AOT code, which had embedded
that address. An exception that finds no catch frame now traps
(`LowCodeGen.UncaughtExceptionTrap`, ud2 on x64), with the exception left in
Context.ExceptionValue. Before, the abort path returned through the current frame with a
made-up value. rt_closure_entry's catch frame still takes exceptions that reach it. For a
kernel, then, an uncaught `x / 0` is a #UD the OS reports, never a silent value.

Tests:
- FrontendLanguageTests: int32 and int64 / unsigned / sbyte cases check exception types
  (`:? DivideByZeroException`, `:? OverflowException`, `:? ArithmeticException`), and that
  ordinary quotients and remainders are unchanged.
- FrontendNativeTests: AOT text of `1000 / x` holds no throw-diagnostic address and does hold
  the trap.

## 55. `cpu_cmpxchg64` / `cpu_read_flags`: parity with fsc's KX (branch fsc-os-w2x)

fsc now has both intrinsics (K's KX, compiler/tests/test_cpu_atomics.fsx), with the same
int64 signatures rbt has had since #1/#22. They back the OS layer's `kCas64` and
`spinLockIrq` (RC.31):
- `cpu_cmpxchg64 (addr: int64) (expected: int64) (desired: int64) : int64` is
  `lock cmpxchg [addr], desired` with RAX = expected, and returns the old value.
- `cpu_read_flags () : int64` is `pushfq ; pop rax`.
No codegen change. The run-time checks now cover K's cases: CAS hit and miss (check 10), a
1000-step CAS increment loop with no misses and a final stale CAS that must fail (check 19),
and RFLAGS bit 1 and IF (check 17).

## 56. [<NoAlloc>] functions stay out of line; `str_char_unchecked` (branch fsc-os-w2y)

**[<NoAlloc>] bodies escaped the check by inlining.** HighLangOptimize inlined a small [<NoAlloc>]
function (`let bad (x: int) = keep <- [| x; 2 |]`) into its caller. Its label then no longer
existed, so IrVerify.noAllocationPass (which checks by label) never saw the body, and the
allocation sat in an unchecked caller (RB3's base.fs port). A larger or recursive function was
checked, which is why it looked like a [<NoAllocArg>]-only check.
`HighLangOptimize.keepOutOfLine` (default none) is a front end's set of functions not to inline.
The F# front end puts its [<NoAlloc>] functions there, so each body is checked as its own
function, with its callees.

**`str_char_unchecked`.**

`[<CompilerIntrinsic("str_char_unchecked")>] strCharUnchecked (s: string) (i: int) : int` returns
the UTF-16 code unit at `i` without the bounds check. `s.[i]` has an IndexOutOfRangeException path,
and the exception cell allocates, so a [<NoAlloc>] function such as the OS console's `putS`
cannot index a string even inside `while i < s.Length`. `i < s.Length` is the caller's duty;
out of range is undefined. The front end lowers it (TypedLower.lowerCall) to the same code-unit
read `s.[i]` uses, so every back end (native JIT, AOT, JS/wasm) has it with no pack builtin.
A checker rule that trusts an explicit `i < s.Length` guard was the alternative. It would need a
dominance and range analysis, so the explicit intrinsic was chosen.

Related, a consequence of #54: in [<NoAlloc>] code, `x / y` and `x % y` with a non-literal
divisor have a DivideByZeroException path and are flagged. Divide by literals there; a literal
other than 0 and -1 has no check.

test-native:
- NoAllocMarkTests: a bare [<NoAlloc>] function storing an array literal is flagged by itself,
  recursive or small and inlinable (`small`, called from main), not only through [<NoAllocArg>].
  `s.[i]` in a [<NoAlloc>] loop is flagged; `strCharUnchecked` in the same loop is clean.
- FrontendLanguageTests: the run-time code units of "Azé€".
