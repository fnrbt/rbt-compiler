# Unified suspension: one baseline-native mechanism for await / yield / yield*

Status: design, 2026-10-03. Owner decision: replace the await-OSR machinery
(slice + recompile through CPS + frame-origin classification) and the
shape-matched generator rewrite with ONE suspend/resume mechanism in the baseline
tier. Derived from a read-only study of the code; nothing here has been built yet.
Line numbers are `js/Compile/BaselineV4.fs` at commit dc7caec4 unless a file is named.
This supersedes `docs/OSR-CANONICAL-CONTRACT.md` once stage S5 lands.

## Why

- Await today: on emitting an await site, the installer slices the whole program's
  JsIR syntactically, recompiles the slice through the CPS pipeline, and has baseline
  build a closure by classifying each CPS capture as one of 21 `FrameSlotOrigin`
  kinds. ~6.5-7k live lines; none of its enumerations is provably complete; four of
  the seven July fixes were "one more shape" repairs.
- Generators today: only a flat list of `yield` statements and one exact try/catch
  shape compile (`JsIRToHL.fs` ~212-333). Anything else fails the whole script. Sent
  values are ignored.
- Also wrong today, and blocking: baseline `finally` only runs for a `return` that is
  a direct child of the `try` body (11237-11251) - nested `return`, `break`,
  `continue` and a throw inside `catch` skip it. `for...of` is eager (materialises an
  array via `forOfIter`, 11157-11193), so infinite generators hang and `break` never
  calls `return()`. No async generators or `for await` exist at any layer.

## Ground truth: the BaselineV4 frame

- Registers: R12 alloc pointer, R13 value-stack pointer, R14 context/heap base.
  Prologue `push rbp; mov rbp,rsp; push r12-r15; sub rsp,frameBytes` (10484-10493).
- Caller-pushed: `[rbp+16]` this, `[rbp+24]` argc, `[rbp+32]` callee closure,
  `[rbp+40+8i]` arg i. Fixed slots: `[rbp-40]` env, `[rbp-48]` value-stack base,
  `[rbp-56]`/`[rbp-64]` local-root table pointer and count.
- Locals/temps: 8-byte slots by name (`localDisp`); rooted slots recorded by
  `localRootDisp`, table patched at end of compile. Unrooted: `$b4$callerFt` and the
  for-in/of index/length temps (smis).
- Eval stack: starts at post-reserve RSP, grows upward; TOS/NOS may be cached in
  RAX/RDX. Words are RSP-neutral.
- Captured mutables are not boxes: each activation has one env object with a parent link.
- Handlers: a 64-byte record on the native stack below the value-stack base, linked
  through `ctx.ExceptionHandlerChain` (9910-9930). Depth tracked statically in
  `ActiveExceptionHandlers`; jumps pop to the target's depth.
- GC: a collecting call publishes the frame pointer and exclusive eval-stack end.
  Through `ctx.GcRootSpillBase` the collector updates each live eval slot, env and
  the table-listed local slots in place. All values are 32-bit.
- Code addresses: functions are addressed by FuncTable index; lazy bodies are stubs
  that compile on first call and patch the slot. A resume point can be a FuncTable
  index plus a per-function site index - no raw address on the heap.

## The mechanism

A suspendable function is any `FuncDef` with `Kind <> Ordinary`. It compiles to one
code blob with two FuncTable entries.

- Normal entry: existing prologue and parameter binding, then suspension site 0, then
  return `coro_start(act, kind)`. The body never runs in this frame.
- Resume entry: entered by an ordinary `fn_apply(act.resumeFn, act.thisVal, [act])`.
  Same prologue minus parameter binding / `this` substitution; bounds-checks
  `act.state` and jumps through a rip-relative table to the per-site resume stub.

Activation object (internal, never page-reachable, an ordinary traced heap object;
slot indices in one layout module shared by BaselineV4 and the runtime):

| Field | Meaning |
|---|---|
| `resumeFn` | function object over the resume FuncTable index |
| `thisVal` | `[rbp+16]` |
| `state` | `k >= 0` suspended at site k (0 = suspendedStart), `-1` executing, `-2` completed |
| `suspendKind` | Start, Yield, YieldDelegate, Await |
| `frame` | fresh array per suspend: `[evalCount, eval..., env, localRoot...]` |
| `resumeMode`, `resumeValue` | Next / Throw / Return and the payload |
| driver slots | promise, delegate iterator, async-generator queue |

Suspend at site k: flush the stack cache, pop the operand; call the generic
`coro_save_frame` builtin, which allocates a snapshot and then reads the collector's
updated slots (the save set IS the GC root set, so no per-site metadata); pop active
handlers; return the operand through the normal epilogue.

Resume stub k: reset R13; re-push one handler record per enclosing `try`, outermost
first; call `b4_restore_frame`; deliver - Next pushes `resumeValue`; Throw pushes it
and calls the throw word (so the re-pushed chain runs catch/finally); Return emits the
same return-completion code as `SReturn` at that position. Mid-expression operands
(`f(a, await b, c)`, `x + (yield y)`) are just eval slots, saved and restored verbatim.

Completion: `return v` just returns v. The resume entry sets `state = -1`; if it is
still `-1` when the protected call returns, the driver marks the activation completed.
The compiler emits no async- or generator-specific completion code.

Required baseline changes: completion-record `finally` (one emitted copy of each
finally body, `kind`/`value` temps, post-finally dispatch; the catch body protected by
a handler targeting the same finally); force `materializeRestParameter` in suspendable
functions; root the for-in/of index/length temps.

Invariants (assert them):
- I1: at every `STry` emit and statement boundary, R13 = `[rbp-48]`.
- I2: at suspend, `StackCacheDepth = 0` and RSP = base - 64 * `ActiveExceptionHandlers`.
- I3: in a suspendable function every `Locals` entry except `$b4$callerFt` is rooted.
- I4: resume entry sees `0 <= state < siteCount`, else trap.
- I5: after restore, `(R13 - base)/8 = frame[0]`, handler chain head lies in this frame.
- I6: `RestFrameReadNames` is empty for suspendable functions.
- I7: an activation is only ever entered by the runtime driver.

## Semantics on top (runtime only)

New `compiler/QuoteLang/CoroutineRuntime.fs`. Intrinsics are registered by address
and called via `getBuiltinAddr`, never through page-visible globals; add context slots
for %PromisePrototype% and %GeneratorPrototype%.

- `coro_resume(act, mode, value)`: TypeError if `state = -1`; writes mode/value;
  protected call of `resumeFn`; on exception marks completed and rethrows.
- Generators: `coro_start` creates the generator object and stores `act` in a hidden
  slot. `next(v)` / `return(v)` / `throw(e)` per spec state machine; the value sent to
  the first `next` is dropped.
- `yield*`: `coro_delegate_begin` (internal @@iterator lookup) and
  `coro_delegate_step` forwarding next/throw/return; the site suspends as
  YieldDelegate with raw delivery.
- Async functions: `coro_start` makes the promise from the internal prototype slot and
  calls `async_step`. `async_step` resumes; on exception rejects; if suspended with
  kind Await, subscribes `act` to PromiseResolve(operand) through the existing reaction
  path; if completed, resolves.
- Async generators: `FuncKind.AsyncGenerator`; spec request queue in the runtime.
- `for...of`: intrinsics `forof_open` / `forof_next` / `forof_close`; keep the indexed
  loop when `open` returns an array, otherwise iterate lazily with close on abrupt exit.
- `for await`: JsIR desugar over `forawait_open` plus `EAwait`.

## Stages (each leaves the tree green and is one commit)

| Stage | What | Proof |
|---|---|---|
| S0 | `--suspend-conformance-test` gate, ~120 cases, with expected-fail marking (an xfail that unexpectedly passes fails the gate); cases that would hang are skipped | gate runs; engine untouched |
| S1 | Completion-record `finally` in baseline | S0 finally cases flip; all other gates unchanged |
| S2 | Activation object + generators (`yield`, next/return/throw); route generator scripts to baseline; invariants I1-I6 | S0 generator cases, again under forced GC and stack check |
| S3 | `yield*` and lazy `for...of` | S0 delegation / for-of cases |
| S4 | Await on activations behind `JS_SUSPEND=activation|osr` (default osr); differential runs | activation passes everything osr passes |
| S5 | Flip default; delete slicer, installer, origin propagation, Linearity await-resume passes, old gates (~6-7k lines) | full `--test` at baseline; FCS sweep 0 WRONG |
| S6 | Async generators and `for await` | new S0 cases |
| S7 | Delete the dead yield (and, per Q1, await) vocabulary from the IRs | all gates |

S0 and S1 are independent. S6 may precede S5.

### S3 as built

- Intrinsics are GC-mode QuoteLang functions kept in runtime-context slots
  (`CoroutineLayout.ContextSlot`) and called by slot, like the S2 ones - not raw
  builtins reached with `getBuiltinAddr`: their locals have to be roots across `next()`.
- `yield*`: `delegateBegin(iterable)` makes a delegate record (a rooted frame temp);
  the site loops `delegateStep(record, activation)` -> status in the record: suspend
  with the inner result (kind `kindYieldDelegate`, which the driver passes through
  unwrapped and which resumes at the loop head without delivering), finish with the
  expression value, or return through the S1 completion machinery.
- `for...of`: `forofOpen` returns an array (indexed inline; tag, length and element are
  re-read every iteration and a forwarding header is followed) or an iterator record
  (an object, so the heap tag tells them apart). The loop is the protected region of an
  S1 completion scope whose finally body is `forofClose`; a throw completion closes
  under a handler of its own and discards what `return()` throws.
- Spread, array destructuring and `Array.from` use the same record functions through
  `spreadAppend` / `iterTake` / `arrayFrom`; the old builtins are trampolines.
- Kept from the eager helper, against the spec: `for (x of null/undefined)` iterates
  nothing, and an object with no @@iterator property is iterated as an array-like
  (host collections rely on it). Destructuring takes its elements up front
  (`iterTake(source, n)`) instead of interleaving `next()` with the bindings.
- Known cost: `forofOpen` checks `Array.prototype[Symbol.iterator]` and
  `%ArrayIteratorPrototype%.next` with two uncached property reads per loop entry.

### S4 as built

- Switch: `JS_SUSPEND=activation|osr`, read at every compile
  (`Js.Compile.JsIR.suspendOnActivations`); the default is `activation` (parity with
  osr on every observable result was reached). With `activation` an `Async` function is a
  suspendable function exactly like a generator (two entries, site 0, saved frame);
  `compileBaselineV4` skips all await-OSR preparation and `compileBaselineAstOrHl`
  sends every script to baseline, generators mixed with async included.
- `await` is a suspension site with `suspendKind = kindAwait`; delivery of Next /
  Throw is the code a `yield` uses. The start site calls `asyncStart` instead of
  `coroStart` (chosen from `FuncKind`).
- Completion is the design's and the generator driver's: `asyncStep` calls the resume
  entry through a protected call; a pending exception rejects the result promise, a
  return (state still executing) resolves it. The body has no implicit outermost
  handler and the compiler emits no async-specific completion code.
- Driver (`CoroutineRuntime`): `asyncStart` (promise in the `driver` slot, first
  step, returns the promise), `asyncStep`, `asyncFinish`. Promise side
  (`BrowserPromiseRuntime`): `promiseNew` / `promiseSettle` / `promiseAwait` in
  context slots 43-45, %PromisePrototype% and %Promise% in 39-40. A queue entry with
  `child = null` is an engine job: an await continuation (calls `asyncStep`) or a
  NewPromiseResolveThenableJob. Both run in FIFO order with ordinary reactions.
- Promise resolution is the spec's for every caller now: `resolvePromise` no longer
  short-cuts engine promises (settled ones used to be adopted in the same turn), and
  any object with a callable `then` is adopted by a job. `Promise.resolve(thenable)`
  adopts. `makePromise` takes its prototype from the context slot, not from
  `globalThis.Promise`. These changes apply in both modes.
- `this` in a suspendable function is read from the rooted `$b4$coro_this` temp, not
  from `[rbp+16]`: the caller-pushed copy is not a GC root and went stale when the
  receiver moved during a collection inside the frame (generators had the same bug).
- A computed read on `undefined` / `null` (`u[k]`, key not a string literal) returned
  undefined in baseline code; it throws a TypeError now, like the named read. Code
  after an `await` used to run in the CPS recompile, which threw - on activations it
  is ordinary baseline code, so the gap became visible. Computed *writes* on a
  nullish receiver still do not throw.
- Front end: `async m(){}` and `async [k](){}` in object literals; `arguments` in async functions (same
  rest-parameter rewrite as ordinary functions); a separate AST node for async
  arrows, lowered as an arrow (lexical `this`) on activations only - the OSR path
  keeps compiling it as an anonymous async function until it is deleted.
- The 15 tests in `--jsruntime-test` / `--await-osr-lazy-test` (since S5a: `--await-deferred-body-test`) that asserted await-OSR
  internals (descriptor and materialisation counts, slice sizes, frame origins) now
  assert what their scripts compute, so they exercise the activation path (the
  slicer tests became deferred-body await tests); one duplicate was deleted. Under
  `JS_SUSPEND=osr` four of them fail - the old path computes those results wrongly.
- Not done: top-level await still takes the old synchronous-peek fallback; a `then`
  getter that throws is not caught by the resolve function; `arguments` inside an
  async arrow is not the enclosing function's.

### S5a as built

Stage S5 is split: S5a deleted the old await machinery on the baseline, front-end
and runtime side; S5b deletes what that leaves unreferenced in the optimizing-tier
IR pipeline (`compiler/IR/`, `js/Compile/JsIRToHL.fs`).

- Gone: the `JS_SUSPEND` switch (one mechanism, no mode), every
  `JS_BASELINE_AWAIT_OSR_*` flag, the installer and slicer, the syntax scaffold, the
  promise-stub desugar, tier routing by program shape (every script is baseline's),
  `BaselineOsr.fs`, the frame-state walk of `JsIRFrameState.fs`, the JsIR slicing
  helpers, baseline's resume-closure builder and frame-origin loader, the async
  capability prologue, the 2- and 4-argument builtin-call words, the builtins
  `promise_resolve_any` / `promise_reject_any` / `linearity_closure_create_env` /
  `baseline_osr_snapshot*` / `baseline_osr_enter_snapshot`, `Promise.__setContinuationAny`
  and `adoptPromise`. Async arrows are always lexical.
- Kept until S5b (deleted there), because the optimizing tier's `LLetAwait` lowering
  (`compiler/IR/LowerToLowIR.fs`) still emits a call to it: the builtin
  `promise_set_continuation_any`, and with it the reaction shape it creates (`child`
  undefined) and the code in `BrowserPromiseRuntime` that runs such a reaction
  (`isEngineContinuationReaction`, the continuation branch of `runPlainReaction`,
  `requeueReactionTailBeforePending`). That tier is only reached for JS with
  `JS_DIRECT_OPTIMIZING=1` or `JS_JSIR_HL_FRONTEND=1`, and an `await` there does not
  complete on master either (the microtask loop hits its iteration cap).
- Kept until S5b: `JsIRFrameState.canonicalFunctionName` (used by `JsIRToHL.fs`; now
  in `JsIR.fs`) and `formatOrigin` (used by the optimizing tier's await-resume dump).
- Top-level await is unchanged: `emitTopLevelAwaitSyncPeekInline` in `BaselineV4.fs`
  peeks the operand with `promise_get_state_any` / `promise_get_value_any`; a pending
  operand ends the script. A real implementation compiles the program body as a
  suspendable function (Q8).
- Tests: `--await-osr-lazy-test` is `--await-deferred-body-test`, `--await-osr-scaffold-test`
  is `--await-behaviour-test`. The Linearity await-resume and JsIR frame-state unit
  tests are deleted. 64 behavioural await tests in `--jsruntime-test` that were gated
  behind the retired scaffold flags (and so never ran) run unconditionally now. The
  conformance gate has no per-mode marks.

### S5b as built

The optimizing-tier side. `JsIRToHL` no longer emits a suspension node (a suspendable
function on that tier is rejected), so everything below HighLang that only suspension
used is gone. What S5a kept "for S5b" went with it.

- Node kinds deleted, with every match arm in the pipeline, the F# pack
  (`compiler/FSharp/`), the F# experiment and `test-cps`: `HL.Await`, `HL.Yield`,
  `HL.Rethrow`, `HL.AwaitPoint`, Core `TAwait` / `TYield`, CfgIR `SAwait` / `SYield`,
  the `AwaitResume` continuation kind (CPS and linear), `LLetAwait`, and
  `LFunDef.IsJsEntry`. None had a producer left: JsIRToHL, QuoteLang and the F#
  front-ends only ever matched them.
- `Linearity.fs`: the await-resume microtask program, box-capture rewrite, resume
  program builder, resume-info collection, frame-origin propagation, capture
  descriptions, catch-handler hoisting, stale-pop and leak repairs, and the helper
  families only they reached (3333 -> ~890 lines).
- `LowerToLowIR.fs`: the `LLetAwait` lowering and the JS-entry ABI machinery that only
  await-resume continuations used (`JsEntryFuncs`, `collectJsEntryFunctions`).
- `HLToCore.fs`: `hasSuspension` and the suspension-only sequencing path
  (`appendSequencedTail`).
- Frame origins: `compiler/IR/FrameState.fs` and `js/Compile/JsIRFrameState.fs` are
  deleted, with the origin tracking in `CpsEmit`, `SSA`, `CoreUniquify`, `HLToCore`,
  `ClosureConvert`, `CoreToCFG`, `Linearity` and `VarInit.FrameOrigin`. The one thing
  that table still decided was "is this parameter the closure environment"
  (`FrameEnv`); every such parameter is also named `env` / `env_*` / `env$*`, which the
  same four checks already accepted, so the checks are by name only now. This is not
  proved by the compiler: it was measured (a temporary probe logged any parameter the
  tag accepted and the name did not - none over the runtime, the 437 HL-tier cases,
  `test-cps` and the 75-row F# sweep) and the compiled runtime is byte-identical
  (same `codeHash`) before and after the pipeline deletions.
- Runtime: `promise_set_continuation_any`, the `child = undefined` reaction path in
  `BrowserPromiseRuntime` (`isEngineContinuationReaction`, the continuation branch of
  `runPlainReaction`, `requeueReactionTailBeforePending`), the raw-promise builtins
  `promise_create` ... `promise_reject`, the generator builtins `gen_create` /
  `gen_save_cont` / `gen_set_done` / `gen_check_throw`, the eager `forOfIter` global,
  and their metadata arms.
- Kept: `CpsRethrow` / `LRethrow` (not on the list; `HL.Rethrow` was their only source,
  so they are dead too); the multi-catch `get_exn_tag` path in `HLToCore.fs` (no
  producer builds such a `Try` and no `get_exn_tag` builtin exists, but removing the
  arm needs a replacement, not a deletion); the raw-promise branches inside
  `promise_get_state_any` / `promise_get_value_any`, which top-level await still calls.

## What it deletes (after S5/S7)

Generator rewrite in `JsIRToHL.fs` (~200); forced-CPS check in `Compile.fs` (~90);
slicer and installer `Compile.fs` 3728-4343 (~615); syntax scaffold and promise-stub
desugar (~665); baseline OSR glue (~370); `BaselineOsr.fs` and `JsIRFrameState.fs`
(~1,030); JsIR slicing helpers (~150); settle/continuation builtins (~350);
Linearity await-resume and repair passes (~1,700-2,300); origin propagation through
`FrameState.fs` / CpsEmit / SSA / CoreToCFG / ClosureConvert (~500); Linearity/OSR unit
tests and the two await-OSR gates (~2,000); the yield vocabulary (~60 match arms); and
conditionally the await vocabulary (~300-400).

Runtime builtins need no CPS await: the "prelude" is F# quotations with no await or
yield. The only remaining client of CPS await is JS compiled by the HL tier when
baseline is off.

## Decisions (owner, 2026-10-03)

- Await goes on the activation mechanism (stage S4), not on the CPS tier. The earlier
  strategy - baseline until the first await, then tier up into a CPS-compiled
  continuation - is retired in S5. Considered and rejected: compiling every function
  that contains `await` on the CPS tier from the start (no mid-function transfer). It
  deletes the same machinery, but needs the CPS tier to be page-correct, costs about
  30 ms per function to compile (JS runtime batch: 264 functions in ~7.9 s), and
  needs a closure representation shared between the tiers.
- The CPS tier's own correctness problems for JS (finally dropped on
  break/continue/loops/switch/labels, try/catch/finally failing to compile, continue
  out of try/finally overflowing the compiler stack, for-of not compiling) get fixed
  regardless; it still compiles the runtime and may compile JS.

## Open questions

- Q1. Route every script containing a suspendable function to baseline regardless of
  tier selection? (Recommended; it lets the CPS await vocabulary be deleted.) First
  confirm which tier the `--jsruntime-test` helper uses.
- Q2. Write barrier: baseline env-slot stores have none. Plan is a fresh frame array
  per suspend plus one store through the existing `arr_set` builtin; must be confirmed
  against the collector.
- Q3. Async functions pay a save/restore at entry even if they never await. Accept for
  uniformity; optimise only if measured.
- Q4. Await always takes a microtask turn, even for settled promises (spec-correct).
  Tests encoding synchronous continuation get fixed, not accommodated.
- Q5. Await of non-engine thenables: `promiseResolve` only recognises engine promises;
  fix in S4.
- Q6. Deep `yield*` chains use native stack proportional to depth per `next()`. Accept.
- Q7. Baseline appears to have no `arguments` object; if one is added it must be
  materialised at site 0 like rest.
- Q8. Top-level await and modules are out of scope.
