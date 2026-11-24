# Wasm tier-up: opt-in hot calls and live-loop OSR

Status: opt-in baseline → checked CPS tiering for in-process compiled modules.

This is a process-local, opt-in mechanism. It does not change the default
compiler tier, any page quota, or prepared artifacts. Baseline modules with
the flags unset emit exactly the bytes they emitted before.

## Selection

| Variable | Meaning |
|---|---|
| `WASM_TIER=baseline` | Required base tier. Tier-up never uses CPS or unset as its base. |
| `WASM_HOT_CALL=<k>` | Promote a function after its k-th baseline entry; entry k+1 executes CPS. |
| `WASM_HOT_BACKEDGE=<k>` | Transfer a live loop on the k-th taken backedge. |
| `WASM_TIER_TRACE=1` | Emit `[wasm-tier] promote ...` / `[wasm-tier] enter ...` lines. |

Unset, empty and `0` disable a mechanism. A negative or non-numeric value is a
configuration error. Setting either hot flag without `WASM_TIER=baseline`
is an error on the in-process compile path. Prepared baseline artifacts
carry no hooks and never promote.

Thresholds are deterministic: call `k` means the first `k` entries run the
baseline body and entry `k+1` enters the published CPS body; backedge `k`
means the `k`-th taken branch back to the loop label transfers. Transfer pays
no extra fuel and no call depth.

## Native layout

`CompiledCode` owns one tier table and one hook thunk. Each instance context
holds two pointers, written only when the module opted in:

```
HotOffset      = -96   -> tier table (0 = off)
HotHookOffset  = -104  -> hook thunk (0 = off)
PrefixSize     = 112
```

The table has one 4-word (32-byte) record per module function and one per
module-global loop ordinal (`Validation.loopSites` pre-order):

```
word 0  countdown   k remaining; -1 disabled; -2 attempted (terminal)
word 1  entry       published CPS entry pointer (0 = none)
word 2  key         function index, or (function<<32)|siteId
word 3  enterCount  entries observed by the published entry itself
```

Function records are `32*f`, loop records `32*(N+ordinal)` bytes from the table
base. Publication is one aligned 64-bit store; readers see either the old
baseline route or a complete new entry. Only the published CPS entry touches
word 3: the baseline route never counts or traces an enter.

## Routes and stability

Baseline bodies keep one stable `body` entry. Direct calls and
`call_indirect` read the module descriptor (which continues to point at the
baseline body and carries the unchanged type id); host exports and `table.get`
wrappers call the same `main` → `body` path. Every route therefore reaches the
same publication check:

* `body` checks the function's `entry` field before its prologue. Nonzero:
  tail-jump with the caller frame intact, so the CPS entry pays its own entry
  guard exactly once. The baseline route does no counting and calls no hook;
  the published entry increments `enterCount` and emits the optional first
  `enter` trace.
* after the prologue and *before* the baseline entry guard, if no entry is
  published yet, the countdown is decremented. At zero the managed hook
  compiles one bounded CPS unit and publishes it; that same k+1 invocation
  transfers before the baseline guard runs, so the baseline guard is never
  charged for it and the next call's pre-prologue check covers later entries.
* a taken branch to a loop label first pays that iteration's normal loop fuel
  charge, then checks the loop record. A nonzero entry transfers on that same
  backedge only after the charge; at zero it compiles one side entry, and a
  successful publication transfers on the same edge. A declined attempt resumes
  at the post-charge loop body, never at the header.

A wrapper retained before promotion keeps working: it still reaches `body`,
which observes the published entry.

## OSR entry convention

The side entry is a synthetic checked CPS function with parameters exactly
`[target; instance; depth]`, no extra arguments, no entry work/fuel/depth
charge. It reads the snapshot from the invocation packet
(`[instance+ArgsOffset]`):

```
p[0] = function index
p[1] = module-global loop ordinal
p[2 .. 2+L-1] = locals, parameters first then declared locals
then the validated header operand stack, bottom to top (StackHeight words)
```

The loader sizes `Invoke`'s argument packet to
`2 + max(locals + headerStackHeight)` over reachable loop sites, in addition
to the call/import arity. The side entry resumes at the post-charge loop body
and runs the continuation to function end. It returns the function result in
RAX and uses the shared trap cell, so a trap or a return reaches the original
`Invoke` caller exactly once. No state is passed through JS and the function
entry is not replayed. The baseline trampoline pays the loop's fuel charge
before any transfer, so neither the first (publishing) edge nor a later
already-published edge can transfer without it.

The side entry, like a published call entry, carries its own native entry
prefix: it increments `enterCount` and emits the optional first `enter` trace.
The baseline trampoline never counts or traces the transfer it performs.

## Bounds and lifetime

* One speculative compilation per record: the countdown becomes `-2` on
  success or decline. A declined function or site leaves the baseline body
  and entry untouched. A lock-protected attempted flag, independent of the
  benignly racy baseline countdown, guarantees that two racing triggers cannot
  turn a decline into a second attempt.
* A function whose validated entry work exceeds `TierUp.MaxSpeculativeWork`
  (512) is declined before translation/lowering. Admitted units compile
  synchronously on the triggering thread; the work threshold is not a time limit.
* Retained bytes are the baseline mapping plus every published CPS mapping.
  A product that would push the sum past `MaxEmittedBytes` (64 MiB) is
  discarded, never mapped.
* Speculative regions are owned by `CompiledCode` and stay mapped while any
  instance or wrapper can reach them. They are freed only when its last
  reference is released. The shared table and hook thunk die at the same
  point.
* Publication is serialized by a compile lock; the published pointer is an
  aligned 64-bit store. Instances on different VM entry threads may race the
  hotness counters (they share code-level policy), which only affects *when*
  promotion happens, never correctness.

## Checked memory in CPS

The Wasm frontend emits one memory operation per scalar access to an exported
tagged-byte backing. Its unsigned bounds check covers the **whole** access
before the first physical slot is read or written. The Wasm pack owns the
little-endian x64 emitters for 1, 2, 4 and 8 bytes; sign extension remains
explicit in the frontend. A load is not reusable across a write or host
call. A store writes only tagged integers, not heap references. Neither
operation allocates or calls out while holding the backing address.

These primitives use the same additive pack interface as JS and F#. Neither
the generic optimizer nor the other frontends need to know the slot layout.
Private memory uses ordinary loads and stores rather than tagged slots. The
baseline emitter does its own bounds checks without going through CPS. After
a successful tagged check, both tiers emit the same cached conversion bytes.
For a 4- or 8-byte load, SSE2 shifts four tagged slots per vector and packs
the byte lanes in little-endian order. It reads exactly the checked slots,
including at the last legal address. Each tier widens signed results itself.

The logical address is `u64(u32(address)) + u64(u32(staticOffset))`, not a
wrapping i32 add. Each guard compares `logicalAddress + width` to the current
length in the instance. Only the success arm reads the current backing pointer.
For private memory it produces a raw address. A tagged access instead takes
the instance and logical offset as operands: its emitter forms the scaled
address and consumes it without an intermediate IR binding. Neither length
nor base can be reused across growth or host calls.

In CPS, an earlier successful access at `base + offset` proves any subsequent
access with the **same captured base** and no greater `offset + width` in that
straight-line segment. Branches, loop entries, calls and growth discard these
facts. No later check moves ahead of an earlier store. Failure branches to one
out-of-bounds exit in the current function or OSR entry, which sets the trap
reason and returns zero. A unit without
checked accesses has no such exit. Core-to-CFG branches directly to a
valueless break target when the edge need not unwind a catch frame.

### Shared loop locations

`WasmIR.Module` retains the original instruction-list cell at each loop site
and each enclosing control frame needed by a site. Its head is the construct;
its tail is the continuation. The validator records these references as it
finishes each instruction list. Sibling sites share suffixes, and nested sites
share parent frames; there is no second instruction tree.

Baseline matches a loop instruction by identity to its validated site. A CPS
side entry follows that site's enclosing frames instead of searching the
function from its start. It still analyzes branches in the resumed code to
decide which enclosing loops need a restart path. The tier contract test
transfers inside each arm of an `if`, finishes that arm, restarts the outer
loop, and compares the result and effects at fuel exhaustion against baseline.

## Artifact identity

Prepared artifacts stay on the selected tier. A cold baseline writer emits no
counter, hook or tier-up check; a cold CPS writer emits CPS bodies directly.
The header carries the tier tag (`cps`/`baseline`) and the compiler assembly
identities; hook mode is deliberately not serialized.
Consequently:

* the baseline-only AVIF proof is unaffected and must stay forced baseline
  with no promotion;
* a prepared artifact can never promote, even if the consuming process sets
  the hot flags;
* a promotion fixture always compiles in process with `WASM_TIER=baseline`
  and exactly one hot flag.

## Witnesses

With `WASM_TIER_TRACE=1`, successful publication prints (stderr, forwarded
from the document worker):

```
[wasm-tier] promote call FuncId=<module function index>
[wasm-tier] promote backedge FuncId=<n> site=<per-function SiteId>
```

The first actual optimized entry prints `enter` for the same identity. The
printed witness comes from the published CPS entry's own native prefix, not
from any baseline route: the prefix atomically increments `enterCount` and,
only when the old value was zero and `WASM_TIER_TRACE=1`, calls the hook to
emit the line. With tracing off the prefix performs only the atomic increment
and calls nothing. Tests can additionally inspect `CompiledModule`/
`ValidatedInstance` without stderr: `TierUpMode`, `TierPublicationCount`,
`TierCallEntryCount`, `TierBackedgeEntryCount`, `TierCallPublished`,
`TierBackedgePublished`, `TierCallAttempted`, `TierBackedgeAttempted`.
