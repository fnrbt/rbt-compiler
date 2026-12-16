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

