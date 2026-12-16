# Branch `fsc-os`: changes for review

This branch makes rbt-compiler usable as a native/AOT compiler for F#, as well as the browser's JIT engine. The
first user is the fsc hobby OS, which wants 32-bit heap offsets per process. Every change is meant to be general:
nothing here is OS-only, and the JS/wasm JIT path should behave the same.

One logical change per commit. Newest last.

## Build note: Rbt.Unicode.Core

`js/Js.fsproj` needs the private package `Rbt.Unicode.Core` from the forge feed, and the machine this branch was
written on cannot reach that feed.
- The JS projects (`js/`, `test-cps`) were therefore built only against a **local shim** of the package: an
  empty UCD directory. The shim is not committed, and the branch still references the real package unchanged.
- With the shim, the JS side gets a **compile check only**. Any test that does Unicode (UCD) lookups is expected to
  fail. Please build and test the JS projects against the real package before merging.
- The native path does not need the package: from commit 1 on, `Compiler.FSharpFrontend.Core` has no `Js` and no
  `Rbt.Unicode` in its restore graph, and this is checked on every commit.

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
