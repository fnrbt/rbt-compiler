# FCS / JS separation: audit of the shared compiler

Audit of commit 991f3cd3 for roadmap step 3 of `docs/ARCHITECTURE-BOUNDARY.md`. It replaces the plan's grep counts. Every
count comes from `tools/lang-name-gate.py`, which tokenizes the source (comments and the `Js.*` namespace do not count,
hits are split by kind). `--lines <file>` shows each hit.

## Status

Done, each with identical compiled output unless its commit says why not: families 0-5 (branch `fcs-js-separation`),
6 and 7 (branch `fcs-js-sep-2`, merged), and 8 to 11 of the plan below (branch `fcs-js-sep-3`, 2026-11-04):

- **8**: the F# arithmetic (`FSharpOp` and its op types) and the F# string literal-test / case-conversion ops are
  SemanticBuiltins of the F# pack (`compiler/FSharp/FSharpOps.fs`, `FSharpStringOps.fs`). Their lowering to Core moved
  with them; HLToCore asks the packs for it (`LanguagePack.CoreLowering`, tried on every SemanticBuiltin).
- **9**: BuiltinMetadata's eight JS DUs are one table, builtin name -> `BuiltinRootArgs`.
- **10**: every F# entry of the generic builtin queries (domain, root masks, result kind, the two CSE sets, dummy
  result, direct-inline effect, integer range) is a `PackBuiltinFacts` of the F# pack (`FSharpBuiltinFacts.fs`, 149
  names; generated from the old tables and checked name by name against them). The F# tables only the pack reads are
  in `compiler/FSharp/FSharpBuiltinNames.fs`. Left: the array / byte-array read tables the LowIR CSE rules read
  (family 12) and the `fsharp_dom_*` shared-ABI names (family 13).
- **11**: `LetArgCount` / `LetArgsBase` / `ArgsAreaRoot`.

`tools/lang-name-gate.py` over compiler/IR and compiler/CodeGen: F# 803 -> 214, JS 1945 -> 1661 (from master 5ddf0b10).
Next: family 12. The counts in the sections below are those of the audit's commit.

### Plan for the rest (2026-11-03, branch `fcs-js-sep-2`)

Counted on master a1b6bb22 with `tools/lang-name-gate.py --lines` over `compiler/IR` and `compiler/CodeGen` (tokens
outside comments): 917 F# and 2,010 JS names. The table replaces the remaining rows of "Order of families" below; the
numbers are the tokens each family removes, and where they are.

| # | Family | Tokens | Where | Difficulty |
|---|---|---:|---|---|
| 6 | F# field ops (`FSharpFieldGet/Set`, the `FSharpPrivate*` / `FSharpCompact*` op cases) become `SemanticBuiltin`s of the F# pack | 170 | HighLang 63, BuiltinMetadata 85 (their builtin names), HLToCore 16, HLUniquify 6 | Low |
| 7 | The rest of family 5 at HighLang: `IfJsBool` / `IfJsTruthy` / `IfFSharpBool`, with the semantic validators' conditions | 74 | HighLang 45, HLToCore 20, HLUniquify 9 | Low; the validators name the conditions |
| 8 | `FSharpOp` and the F# string-literal nodes (`FSharpStringEqLit` ...) to the F# pack | 60 | HighLang 40, BuiltinMetadata 10 | Medium: front-end churn in TypedLower / LayoutEmit |
| 9 | BuiltinMetadata: the JS DUs (`JavaScriptStringMethod` ...) collapse to name sets | about 90 | BuiltinMetadata | Low |
| 10 | BuiltinMetadata: the F# tables to `PackBuiltinFacts`, one table per commit | about 440 | BuiltinMetadata (533 F# in all) | Medium: the CSE rules read some of them (family 12) |
| 11 | Argument area: `LetJsArgsBase` / `LetJsArgCount` / `JsArgsAreaRoot` get neutral names | 150 | LowIROptimize 74, LowCodeGen 58, LowIR 14 | Low |
| 12 | The F# CSE rules in `LowIROptimize.cseExpr` behind the pack's `CseRules` | 108 | LowIROptimize | Hard: they read the walk's state |
| 13 | BuiltinMetadata: the JS tables to the JS pack; the shared-ABI table split entry by entry | about 250 | BuiltinMetadata | Medium |
| 14 | Receiver call convention: the `JsCall` / `JsCallIndirect` chain renamed at every level | 378 | LowCodeGen 90, LowIROptimize 76, LowerToLowIR 44, CpsOptimize 42, ClosureConvert 22, CoreToCFG 18 ... | Medium; touches ClosureConvert |
| 15 | JS closure call: `EJsClosureCall` chain merged with the internal closure call where the convention allows | 94 | CpsOptimize 21, ClosureConvert 20, CoreToCFG 12 ... | Medium; touches ClosureConvert |
| 16 | JS property nodes (`JsPropGet/Set[Dyn]` at every level) and `ICGet` to prims with `LowerPrim` | 456 | CpsOptimize 128, ClosureConvert 52, CoreToCFG 46, LowerToLowIR 44, HLToCore 34 ... | Medium; touches ClosureConvert |
| 17 | `JsOp` / `LowJsOp` and `JsNewArray` to prims with pack emitters and slow paths | 381 | LowCodeGen 143, LowIROptimize 40, CpsOptimize 32, ClosureConvert 28 ... | Hard: GC-critical code moves; runs gc-stress-gate and gc-trap |
| 18 | `SemanticDomain`'s language cases to pack ids | 42 | HighLang 20, BuiltinMetadata 11 | Low, last |
| 19 | `TypedPtr.Offsets` in LowCodeGen | - | LowCodeGen | Medium: JS object layout |

Not counted as work: the 64 `JS_*` environment flags (names only).

Order and why:

- **6 to 13 first.** They stay above Core or inside the backend's own tables and passes, so none touches
  `compiler/IR/ClosureConvert.fs`, and they shrink what the later families have to edit there. They also shrink the
  BuiltinMetadata tables that families 14 to 17 would otherwise have to edit.
- **6, 7, 8 together** clear HighLang of language-named nodes; after them HLToCore and HLUniquify only lower and rename
  `SemanticBuiltin`s for these. 7 renames what the semantic validators check (`IfJsBool` is "a value already a JS boolean"), so
  the validators move to the pack descriptor in the same commit.
- **9 before 10 and 13**: the JS DUs are built only to be tested with `.IsSome`; collapsing them first makes the table moves
  mechanical.
- **11 before 14**: the argument area is a LowIR-only family and the receiver call uses it.
- **12 after 10**: the CSE rules read the F# tables; with the tables behind pack facts, the rules move with a narrow state
  interface (the substitution, the available-expression map, the fresh-vreg source).
- **14 to 17 touch ClosureConvert** (122 of its names, counted before linear closure conversion landed on master in
  831f1105). The file is this branch's to edit; each family makes its renames there itself.
- **17 last of the real moves**: the operator slow paths and inline-cache accessor calls carry the GC guarantees in CLAUDE.md.

Every commit: one family, or one table of a family; `tools/heavy.sh ... tools/output-hash.sh` identical against the commit
before (runtime, HL, FCS legs); `tools/lang-name-gate.py --update` to lower the baseline; the usual gates at the end of each
family.

## Result in brief

1. **The problem is smaller and in a different place than the plan's table says.** `CpsOptimize.fs` holds no JS knowledge.
   Of its 385 language tokens, 372 are union cases that its traversals list, 11 are environment flags and 2 are one function
   (`tryJsBoolLiteral`). No pass needs a hook. The JS nodes leave, and the arms leave with them.
2. **27% of the JS names belong to dead nodes.** Nothing constructs `JsArrayGet`, `JsArraySet` or `JsNewObject` at HighLang
   (only tests and rebuilding passes), and nothing constructs the four LowIR `*JsProp*` nodes at all. That is 826 of the 3,057
   JS tokens, deleted with no behaviour change. They are also latent bugs: LowCodeGen emits `0` for `LetJsPropGet` and
   `LetJsNewObject` and nothing for `JsPropSet`.
3. **The generic op form already exists.** `SemanticBuiltin(ref, args)` runs from HighLang to LowCodeGen, and the F# pack
   already plugs in through it. The work is to route ops into that form, not to add a new one.
4. **The hard parts are two.** They are F# rewrites embedded in the LowIR CSE walk (not `CpsOptimize`), and the JS operator
   slow paths in LowCodeGen, which are GC-safety code.

### Where the plan is wrong

Nothing here changes the plan's direction, so I did not stop anything. Three statements need correcting:

| Plan says | Audit finds |
|---|---|
| "`CpsOptimize.fs` has about 283 JS-related mentions ... JS knowledge moves into the JS pack" | There is none to move. The work is removing nodes from the CPS IR; `CpsOptimize` then shrinks by itself. |
| Risk: "an optimization in `CpsOptimize.fs` may depend on JS meaning" | No such pass exists there. The same risk is real one level down, in `LowIROptimize.cseExpr` (see below): those rules need a hook. |
| Packs describe "folding rules", read by the CPS optimizer | The CPS optimizer reads no descriptor today: it drops machine ops only and folds branches on literals only. Folding of pack ops happens in LowIR. Descriptors are read by Linearity, LowIROptimize and LowCodeGen. |

## Real counts

Language names per file at 991f3cd3. `node`: IR union cases. `ident`: helpers, types, fields. `builtin`: names in strings.
`env`: `JS_` flags.

| File | F# | JS | JS node | JS ident | JS builtin | JS env | Plan's grep (F# / JS) |
|---|---:|---:|---:|---:|---:|---:|---:|
| BuiltinMetadata | 554 | 251 | 0 | 141 | 110 | 0 | 616 / - |
| HighLang | 194 | 136 | 92 | 26 | 18 | 0 | 150 / - |
| LowIROptimize | 153 | 515 | 499 | 4 | 0 | 12 | 120 / - |
| LowCodeGen | 85 | 630 | 371 | 211 | 18 | 30 | 83 / - |
| HLToCore | 60 | 107 | 100 | 5 | 2 | 0 | 56 / - |
| LowerToLowIR | 26 | 193 | 152 | 34 | 4 | 3 | |
| CpsOptimize | 21 | 364 | 351 | 2 | 0 | 11 | - / 283 |
| ClosureConvert | 19 | 181 | 181 | 0 | 0 | 0 | |
| LowIR | 16 | 97 | 94 | 3 | 0 | 0 | |
| HLUniquify | 15 | 36 | 36 | 0 | 0 | 0 | |
| CoreToCFG | 12 | 151 | 139 | 0 | 12 | 0 | |
| Linearity | 9 | 98 | 90 | 1 | 7 | 0 | |
| CpsEmit | 7 | 86 | 83 | 0 | 3 | 0 | |
| SSA | 6 | 51 | 51 | 0 | 0 | 0 | |
| CpsConvert | 3 | 30 | 28 | 1 | 1 | 0 | |
| Core | 3 | 28 | 25 | 0 | 3 | 0 | |
| CoreUniquify | 3 | 36 | 36 | 0 | 0 | 0 | |
| Other (CfgIR, CFG, Types, SemanticDomains, StructLayout, Pipeline) | 13 | 67 | 40 | 16 | 5 | 6 | |
| **Total** | **1,199** | **3,057** | 2,368 | 444 | 183 | 62 | 1,090 / 441 |

77% of the JS names are IR union cases (`node`). Most F#-side names are builtin strings and helpers in BuiltinMetadata.

**JS names the count cannot see.** Runtime builtins whose names do not spell the language: `arr_*`, `str_*`, `method_arr_*`,
`load_global_this`, `obj_set_by_val`, `baseline_named_get`. These are language-specific but carry no `js` token. They sit in
BuiltinMetadata's tables and in LowCodeGen's `LowBuiltin` arms, and a gate on tokens will not catch them.

## Layer by layer

Verdicts: **F#**, **JS**, **Generic** (a shared concept with a language name), **Dead**.

### HighLang

| Item | Verdict | Note |
|---|---|---|
| `FSharpIntBinaryOp` ... `FSharpFloatPredicateOp`, `FSharpOp`, node `FSharpOp` | F# | `HLToCore.fsharpOpToCore` maps every case to machine `Op` or `Intrinsic`. They are arithmetic with a name; the semantics are generic but the node is the pack's. |
| `FSharpFieldGet/Set`, their op types and name tables | F# | HLToCore turns them straight into `ESemanticBuiltin`. They are already builtins with a detour. |
| `FSharpStringLiteralTestOp`, `FSharpStringCaseConversionOp`, `fsharpString*` helpers | F# | Name tables. Move to the pack. |
| `IfFSharpBool` | Generic | HLToCore lowers it exactly as `IfRawBool`. |
| `IfJsBool` | Generic | Branch on the tagged true/false. Tags are value representation, which the collector also knows. |
| `IfJsTruthy` | JS | HLToCore wraps the condition in `js_not(js_not(c))`, then branches on the tagged bool. |
| `FSharpCall` | Generic | The plain closure protocol: closure first, then positional arguments. |
| `JsCall` | Generic | The receiver and argument-count convention. |
| `JsOp`, `JsPropGet/Set(Dyn)`, `ICGet` | JS | Live only on the HL tier (conformance `SUSPEND_TIER=hl`). `ICGet` is produced by `HlIcSeed` alone. |
| `JsNewArray` | JS, partly Generic | Also produced by QuoteLang: an array literal of values. |
| `JsArrayGet/Set`, `JsNewObject` | **Dead** | No front-end constructs them. `HlIcSeed` and `HighLangOptimize` only rebuild them. |
| `WasmCall` | Generic | Named for a third front-end. Out of scope. |
| Semantic validators (`javaScriptSemanticValidationOptions` and so on) | Generic | The mechanism is generic; the option values belong to packs. |

### Core, CfgIR, CFG

Core adds nothing of its own: `EJsPrim`, `EJsProp*`, `EJsArray*`, `EJsNew*`, `EICGet`, `EJsCall`, `EJsClosureCall`,
`EFSharpClosureCall`, `TIfJsBool`, and the `S*` forms. All mirror HighLang, so each gets the verdict of its HighLang node.
`EInternalClosureCall` is already neutral.

### CPS: CpsConvert, SSA, CpsEmit, Linearity

Same mirror: `CpsLetJs*`, `CpsJs*`, `CpsAppJs*`, `CpsAppFSharpClosure`, `CpsIfJsBool`, `LLetJs*`, `LJs*`, `LFSharpClosureCall`,
`LIfJsBool`. The only language strings are fresh-name prefixes (`K_fsharp_clo`, `js_call`). `CpsPrim` already has the generic
arm, `CpsSemanticBuiltin`.

### CpsOptimize

The passes: admin-continuation removal, jump forwarding, single-use and small multi-use continuation inlining, continuation
parameter pruning, cleanup (let-copy propagation, dead pure primitive removal, constant branch folding), unused continuation
removal.

| What | Count | Verdict |
|---|---:|---|
| JS node tokens in traversal arms (`measure`, `substitute`, `rewrite`, `collect*`, `retarget`, `replaceCall`) | 351 | Traversal only. None branches on meaning: every arm walks its operands. |
| F# node tokens (`CpsAppFSharpClosure`) | 21 | Traversal only. |
| `JS_CPS_*` flags | 11 | Naming only. |
| `tryJsBoolLiteral` (2 tokens + 1 call) | 1 site | Generic: `Tag.True` / `Tag.False` belong to the shared value representation. |
| `purePrimitiveCanDrop` | 1 function | Machine ops only. JS and builtin prims are never dropped, so the JS ops are safe by omission. |

| Optimization | Needs from ops | Expressible by description? |
|---|---|---|
| Admin continuation removal | "binds one value" | Yes: structural. A `CpsLetPrim` arm already handles every prim. |
| Forwarding, inlining, pruning, unused removal | Nothing | Yes: no op knowledge. |
| Cleanup: dead primitive removal | Purity | Yes. Today machine only; the description may leave it so. |
| Cleanup: branch folding | Literal bool in a value representation | Yes: generic. |

**Depends on JS meaning, so must become a JS pack pass through a hook: none.** Moving JS structural nodes into `CpsLetPrim`
must keep each op un-droppable, which it does by default, so output cannot change from that alone. Adding purity to a JS op
later would be a deliberate optimization, not part of this separation.

### LowIR

| Item | Verdict | Note |
|---|---|---|
| `LetJsPropGet`, `LetJsPropGetDyn`, `JsPropSet`, `JsPropSetDyn` | **Dead** | `LowerToLowIR` turns the prop nodes into `baseline_named_get` / `obj_set_by_val` calls. Nothing constructs these four. 280 tokens. (`JsPropSet` is also a HighLang case; that one is live.) |
| `LetJsArrayGet`, `JsArraySet`, `LetJsNewObject` | **Dead** | Only constructed from the dead chain above. |
| `LetFSharpPackedAggregate` | Generic | A heap record with a root mask, per plan point 4. The mask is parsed out of the ctor name (`:gc=`). |
| `LetJsNewArray` | JS, partly Generic | Live. Inline allocation of an element array. |
| `LetICGet` | JS | Live on the HL tier. |
| `LowJsOp` | JS | Live on the HL tier. |
| `CaseJsBool` | Generic | Tagged bool branch. |
| `JsCall`, `JsCallIndirect` | Generic | Receiver and argument-count convention. |
| `LetJsArgCount`, `LetJsArgsBase` | Generic | The caller-pushed argument area. QuoteLang variadic runtime functions use them too. |
| `FunDef.ThisParam`, `EnvParam` | Generic | Already neutral. |

### LowIROptimize

The passes are generic; 499 of the 515 JS tokens are arms of them.

| Item | Tokens | Verdict |
|---|---:|---|
| Generic passes (CSE, ranges, label cleanup, label parameter specialization, compare branch exposure, direct call inlining) | - | Generic. They have no JS rule. |
| `tryJsBoolLiteral` | 1 site | Generic, as in CpsOptimize. |
| `canRemoveDeadFSharpAggregate`, `fsharpAggregateRootMask` | 2 functions | Generic: a record whose mask is 0 can be dropped. A description covers it. |
| Fresh aggregate forwarding: `cseExpr` lines 1173-1345, `tryFSharpByteArray*`, `hasFSharp*Semantics`, stats counters | about 110 | **F#, hook required.** These rules read CSE-walk state (alias map, range facts, fresh aggregate fields) and rewrite reads into literals, forwarded atoms or unchecked variants. A static description cannot state this. |

The F# stats fields (`FSharpAggregateFieldsForwarded` and the like) are printed by LowerToLowIR's trace line. They become one
pack-owned counter.

**This is where the plan's risk lands.** The hook must expose the walk state as a small interface: resolve atom, look up a
fresh record's fields, integer range of an atom, count a rewrite. `PackRules.ForwardPackedAggregateFields` is today's stopgap.

### LowerToLowIR

| Item | Verdict | Note |
|---|---|---|
| Traversal arms | Traversal | Most of the 152 node tokens. |
| Prop lowering to `baseline_named_get`, `obj_set_by_val`, by-value builtins, coercible wrapper | JS | Real JS lowering logic. Needs a lowering hook. |
| `LJsClosureCall` | JS | First argument goes in the `this` slot. |
| `LFSharpClosureCall` | Generic | **Identical to `LInternalClosureCall`, line by line.** |
| `js_arg_count`, `js_args_base` | Generic | Name-matched builtins. Should be the argument-area ops. |
| `fsharp_resize_array_new`, aggregate ctor recognition | F# | Lowering by name. Needs the hook. |
| `funcJsNames` | Generic | Function display names. |

### LowCodeGen

The largest real JS coupling, and the only place with GC-sensitive JS code.

| Item | Size | Verdict |
|---|---:|---|
| `LowJsOp` emitters: arithmetic fast paths and slow paths | lines 5410-5440, 6696-7730 (about 1,070) | **JS.** Hook needed. |
| JS operator frames: `enterJsOpSlowPath`, `jsOpToPrimitive`, `jsOpIfObject`, `callInJsOpFrame` | lines 2676-2900 (about 230) | **JS, GC-critical.** They implement the "operands in a counted root frame" rule in CLAUDE.md. The frame mechanism is generic; the conversions are JS. |
| IC read: `jitCompileICGet`, `icAccessorCall`, polymorphic stubs | Several hundred lines | **JS, GC-critical.** |
| Prelude-backed builtins: `js_string_length_value`, `js_string_char_code_at`, `load_global_this`, `load_array_prototype`, `load_string_prototype`, `arr_*`, `method_arr_push` | 12 arms | JS, by the existing `InlineBuiltin` hook. |
| `LetJsNewArray` emitter | 2 copies | JS, partly generic. |
| F# aggregate emitters | 2 copies (8376, 10537) | Generic: heap record allocation. Stays, renamed. |
| `BranchFSharpStringLitPredicate` | 2 sites | Generic: a string-vs-literal fused branch. Hook already drives it. |
| Traversals of dead nodes | Most of the 371 node tokens | Dead or Traversal. |
| Emission arms of dead nodes | - | **Latent bugs**: `LetJsPropGet` stores `0`, `JsPropSet` emits nothing, `LetJsNewObject` stores `0`. Unreachable today. |

There are two emission paths, `compile` (`compileProgramToBytes`: test-cps and the FCS harness) and `jitCompile`
(`compileProgramToBytesWithLabels`: the runtime). Every emitter exists twice. This doubles the arms of any node that stays,
and a change must be made in both. Out of scope for this step, but it raises the cost of everything left in LowCodeGen.

`LowCodeGen` also reads JS object layout from `Js.QuoteLang.TypedPtr.Offsets` (12 sites). QuoteLang's JS runtime is inside
`Compiler.fsproj`, compiled after LowCodeGen. It is not a pack by the gate's definition, but it is the same coupling.

### BuiltinMetadata

| Item | Size | Verdict |
|---|---:|---|
| `knownFSharpBuiltinNames` | 149 names | F#. To `PackBuiltinFacts`. The hook exists: `compiler/FSharp/FSharpBuiltinFacts.fs`. |
| `knownJavaScriptBuiltinNames` | 157 names | JS. |
| `knownSharedAbiBuiltinNames` | 211 names | Mostly JS by meaning (`arr_*`, `str_*`), plus DOM and shared runtime. Needs an entry-by-entry split. |
| `knownNonRootDomResultBuiltinNames` | 33 names | JS / DOM. |
| F# DUs (`FSharpArrayReadSemantics` ...), `try*` / `is*` / `fSharp*BuiltinName` tables | lines 18-138, 788-822, 1055-1265 | F#. Used by `FSharpLinearPasses`, `FSharpLowIRPasses`, the FCS harness, and the CSE rules above. |
| JS DUs (`JavaScriptStringMethod` ...), `tryJavaScript*` tables | lines 62-112, 824-1054 | **JS, mostly unused structure.** Each DU value is built, then only `.IsSome` is read by `semanticDomain`. These reduce to one name set. |
| `builtinRootArgMask`, `resultRootKind` | 55 + 72 names | Generic queries; the entries are packs'. |
| `semanticDomain`, CSE sets, `isSmiProducingBuiltinName`, `tryIntegerResultRange`, `hasOnlyDummyResult`, `isSimpleDirectInlineEffectBuiltinName`, `tryFreshAggregateProjectionShape` | - | Generic queries. These queries are the op description in practice. |

## Coupling or naming

| Class | JS tokens | Examples | Work |
|---|---:|---|---|
| Dead | 826 | `LetJsPropGet`, `JsNewObject` | Delete |
| Generic, language-named | about 800 | `CaseJsBool`, `JsCall`, `LetJsArgsBase`, closure calls | Rename or merge |
| Env flags | 62 | `JS_CPS_*` | None. Names only; exclude when judging the end state. |
| Real JS: ops to route through the generic form | about 700 | Prop nodes, `ICGet`, `JsOp`, `JsNewArray` | Hook and descriptor |
| Real JS: emitters and metadata | the rest | Slow paths, IC, tables | Move, carefully |

On the F# side: about 75 generic-named (`LetFSharpPackedAggregate`, closure call, `IfFSharpBool`) and about 1,120 real, of which
BuiltinMetadata holds 554 and the CSE rules about 110.

## The generic op form

Keep the existing form and extend it. `SemanticBuiltinRef` becomes:

```fsharp
/// compiler/IR/SemanticDomains.fs
type PrimImm =
    | ImmInt of int64
    | ImmName of string

type PrimOp =
    { Domain: SemanticDomain   // language cases of SemanticDomain become a pack id in the last step
      Name: string
      Imm: PrimImm list }      // static operands: a property name, an IC address, a width
```

The IR carriers already exist: `HL.SemanticBuiltin`, `C.ESemanticBuiltin`, `SSemanticBuiltin`, `CpsSemanticBuiltin`,
`LinearBuiltinName`, `LowSemanticBuiltin`. Reasons not to add a parallel `Prim` node:

- It keeps `CpsLetPrim` / `LetPrim`, whose every pass is already written, so a moved op costs no new arms.
- A record of strings and ints keeps structural equality, which `PrimitiveCseKey` needs, and `%A` printing.
- A write op binds an unused result. `LowerToLowIR` already does (`LetPrim(fresh ctx, ...)` for `obj_set_by_val`), so the
  vreg count is unchanged and output stays byte-identical.

## The pack interface

`Backend.LanguagePack` grows; each existing field stays.

```fsharp
type PrimDescription =
    { Domain: SemanticDomain
      RootArgs: int list                  // today's PackBuiltinFacts
      Result: BuiltinResultRootKind       // today's PackBuiltinFacts
      LinearCse: bool
      LowIrCse: bool
      SmiResult: bool
      DummyResult: bool
      DirectInlineEffect: bool
      IntegerRange: BuiltinIntegerResultRange option
      Projection: FreshAggregateProjectionShape option
      Record: HeapRecordShape option }    // this prim allocates a heap record
```

Added pack fields:

| Field | Consumer | For |
|---|---|---|
| `Prims: (string * PrimDescription) list`, `PrimPrefixes` | BuiltinMetadata | Replaces `BuiltinFacts`. |
| `HlLowering: HL.Expr -> HL.Expr option` | HLToCore | `FSharpOp`, field ops, `IfJsTruthy`. |
| `LowerPrim: LowerCtx -> ... -> bool` | LowerToLowIR | JS prop lowering, `LJsClosureCall`. |
| `CseRules: CseRule list` | LowIROptimize `cseExpr` | Replaces `PackRules`. |
| `InlineBuiltins` (exists) | LowCodeGen | JS emitters, as for F#. |
| `JsOpSlowPaths`-style emit hook | LowCodeGen | Phase 3. Shape decided when the fast paths move. |

**`install` takes a set of packs.** Today the JS engine installs nothing and the F# compiler installs one pack, and the JS
runtime is compiled under whichever is installed. The target needs both at once: JS always, F# added. The configuration's
name stays part of the snapshot key.

**The JS pack is an assembly**, `compiler/JavaScript/Compiler.JavaScript.fsproj`, mirroring `compiler/FSharp`, referenced by
`js/Js.fsproj`. It cannot live in `compiler/IR` or `compiler/CodeGen`, and QuoteLang's JS runtime stays where it is for now.

## Order of families, cheapest first

Tokens are JS / F# names removed from `compiler/IR` and `compiler/CodeGen`.

| # | Family | Tokens | Difficulty |
|---|---|---:|---|
| 0 | Mechanism: pack set, JS pack assembly (empty), byte-identity tool, gate | 0 | Low |
| 1 | Dead LowIR nodes: four `*JsProp*` | 280 | Trivial: no producer |
| 2 | Dead chain: `JsArrayGet/Set`, `JsNewObject` at every level | 546 | Low: also rebuilt in `HlIcSeed`, `HighLangOptimize`; tests use them as sample nodes |
| 3 | `LetFSharpPackedAggregate` to heap record | 75 + helpers | Low |
| 4 | Plain closure call: `FSharpCall` chain becomes neutral; merge with internal at CPS | about 110 | Low. Label names may affect order. |
| 5 | Bool branches: `CaseJsBool` chain renamed, `IfFSharpBool` merged | 237 | Low |
| 6 | F# field ops to `SemanticBuiltin` | about 60 | Low |
| 7 | BuiltinMetadata: JS DUs collapse to name sets | about 90 | Low |
| 8 | `FSharpOp` to the F# pack | about 130 | Medium: front-end churn |
| 9 | BuiltinMetadata: F# tables to pack facts | about 500 | Medium |
| 10 | Receiver call convention: `JsCall` chain renamed | 324 | Medium |
| 11 | Argument area: `LetJsArgCount/Base` renamed | 142 | Low |
| 12 | F# CSE rules behind `CseRules` | about 110 | Hard: state interface |
| 13 | BuiltinMetadata: JS tables to the JS pack | about 250 | Medium; the shared-ABI split is entry by entry |
| 14 | JS prop nodes and `ICGet` to prims with `LowerPrim` | about 400 | Medium |
| 15 | `LowJsOp`, `JsNewArray` to prims with emitters | about 300 | Hard: GC-critical code moves |
| 16 | `SemanticDomain` language cases to pack ids | - | Low, last |
| 17 | `TypedPtr.Offsets` in LowCodeGen | - | Medium: JS object layout |

Families 3-6 are the plan's "generic but language-named" and are the first real data-shape moves. Families 1-2 come first
because they are free and remove the arms the later commits would otherwise have to edit.

Each family is one commit, or a few, with byte-identical output, except where a commit says why not.

## Risks

- **Family 4**: merging nodes changes fresh-name prefixes. Labels are strings in sorted maps, so emission order could move.
  The byte-identity tool decides; if output moves, keep the fresh-name prefix.
- **Family 15**: the slow paths carry the GC guarantees in CLAUDE.md. This family runs `gc-stress-gate` and `gc-trap`, not only
  conformance.
- **Other branches**: gc-gaps-2 (Builtins.fs, BuiltinRegistry.fs, LowCodeGen) and fcs-text-speed (F# pack, TypedLower) overlap
  families 3, 8, 9 and 12. Keep commits small and rebase often.
- **A token gate misses `arr_*` and similar.** After family 13 the tables should show them under the JS pack; the gate
  cannot prove it.
