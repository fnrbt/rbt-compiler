# Heap layouts: inventory and unification plan

Status 2026-11-17: inventory from reading the source at master 4cff1f89. Nothing here has been built or measured yet.
The rule (ARCHITECTURE-BOUNDARY.md, "Heap layouts belong to the backend") is one layout per storage purpose. The backend
provides three primitives: untraced bytes, traced slots, and root-masked records. Languages add semantics on top of them.
The compiler IR already speaks in that vocabulary: `HeapRecordKind = RecordSlots | RecordBytes` (compiler/IR/BuiltinMetadata.fs)
plus a root mask (`:gc=<hex>`, compiler/IR/LowIR.fs). The heap and the collector do not. They still have 13 encodings.

## 1. What is on the heap today

Header word (32 bits, first word of every object): `[tag:8][magic:8][count:16]`, except strings `[tag:8][length:24]`.
The collector (js/Runtime/Builtins.fs `gcObjectSizeAt`, `gcScanObject`, `gcIsValidForwardableHeader`) branches on tag,
magic and the count field:

| # | Tag / magic | Layout | Size from | Traced | Used for | Purpose class |
|---|---|---|---|---|---|---|
| 1 | 0 / 0x42 | `[hdr][f64]` | fixed 16 | none | heap number | bytes |
| 2 | 1 | `[hdr: len 24 bit][u16...]` | len | none | JS string (also F# string) | bytes |
| 3 | 2 / 0x42 | `[hdr][shapeId][props][dynMap][hidden]` | count (4) | 3 refs after shapeId | JS object | record |
| 4 | 2 / 0x43 | `[hdr][parent][slots...]` | count | all | baseline closure environment | slots |
| 5 | 3 / 0x42, 0x43 | `[hdr][funcIdx][companion][name][captures...]` | count | after funcIdx | JS function / closure | record |
| 6a | 4 / 0x42, count < 0xFFFF | `[hdr: len 16][companion or Smi capacity][elems...]` | len, or Smi capacity in companion | companion + elems | small JS array; F# ResizeArray; coroutine activation; aux arrays | slots |
| 6b | 4 / 0x42, count = 0xFFFF | `[hdr][len:32][cap:32][mapRef][elems...]` | cap | mapRef + len elems | large JS array (65,535+) | slots |
| 7 | 4 / 0x44 | as 6a/6b | as 6a/6b | none | ArrayBuffer backing store, one Smi per byte | bytes |
| 8 | 5, count 1 | `[hdr][value]` | count | 1 | box (LowerToLowIR BoxLayout) | slots |
| 9 | 5, count 4 | object layout (#3) under tag 5 | count | as #3 | symbol | record |
| 10 | 6 | `[hdr][?][bcLen][?][bytecode][pad][expando]` | bcLen | 2 fixed slots | RegExp | bytes + 2 refs |
| 11 | 8 / 0x42 | `[hdr: cap 16][slots...]` | count | all | out-of-line JS property values | slots |
| 12 | 9 | `[hdr][..][flags][count][cap][buckets]` | fixed | 4 | per-object dynamic map | record |
| 13 | 10 / 0x42 | `[hdr: count 16][rootMask:32][fields...]` | count | by mask (32 bits; all if 0xFFFFFFFF) | F# record, tuple, cons, DU case, **F# array** | record (and slots for arrays) |
| 14 | 11 / 0x42 | `[hdr: len 16][0][bytes...]` | len | none | F# `byte[]` | bytes |
| - | 7 | `[7][forwarded]` | of the original | 1 | forwarding during GC | collector-private |

Outside the JS heap (native tables carried by the runtime image): shape blocks (`NativeShapeHeader` + descriptors, 1 KB),
hidden shapes and transitions, accessor-setter overflow. Shared F# records that are also JS objects are layout #3: their
typed fields live in hidden storage, so they add no layout.

So there are 4 slot-block encodings (#4, #6a/b, #8, #11, plus F# arrays inside #13), 4 byte encodings (#1, #2, #7,
#14), and 5 record encodings (#3, #5, #9, #12, #13).

## 2. Findings

**F1: why F# arrays stop at 65,534 elements.** F# arrays are F# aggregates (#13), and an aggregate's length is the
16-bit count field of its header. `fsharp_array_alloc_root` / `_raw` and `fsharp_byte_array_alloc`
(js/FSharpRuntime/FSharpRuntimeBuiltins.fs:83-140) **return 0 (null), not an exception**, for 65,534+ elements. A constant
array literal fails at compile time instead (LowCodeGen `heapRecordHeader` / `heapBytesHeader`). The workarounds are
`engine/VmWire.fs:58` (chunking) and `engine/vm/VmEntry.fs:31`, plus the docs.python.org and GitHub refusals. JS arrays
and F# `ResizeArray` (aliased to the JS array builtins) do not have the limit. They switch to the large layout #6b.

**F2: unchecked allocation of unbounded size (from reading the source; not reproduced).** The same three builtins
allocate with a raw `allocPtr()` / `allocPtrSet` bump. They do no limit check and never collect. Their size goes up to
65,533 × 4 = 256 KB, which is four times the 64 KB `nurseryReserveBytes`. CLAUDE.md requires unbounded allocations to
check their size and collect ("Allocation limits"). These sites are not on the list of bounded raw bumps kept on purpose.
If the nursery is nearly full, a large `Array.zeroCreate` can write past the nursery end. Behind nursery 1 lies old space
0. Expected to show in the small-heap gate with a script that allocates large F# arrays late in a nursery; no such
script exists. The fix is independent of the unification: use `allocBytes` (checked, collects, zero-filled), and throw on
overflow instead of returning 0. Callers then need the "builtin that starts to collect" check from CLAUDE.md. They are
registered through `define`, not no-GC, so the call sites should already root across them. Verify that.

**F3: the same byte storage, encoded twice.** F# `byte[]` (#14) is 1 byte per byte, 16-bit length. The ArrayBuffer
store (#7) is a raw-marked JS array, one 4-byte Smi per byte: 4x the memory, and the collector copies 4x. This is the case
the "one layout per purpose" rule was written for (memory note, 2026-11-02).

**F4: two layouts for one JS array.** #6a and #6b differ only in where the length lives. The switch is the sentinel
0xFFFF. In addition, #6a can keep its capacity as a Smi in the companion word. Every reader branches on it: the collector,
the baseline inline paths, and the three Builtins.fs sites that warn "+4 is the raw Length, so no Smi may be written
there" (14690, 14860, 16416).

**F5: tag numbers have four definitions and no single owner.**
- `js/Value/Tagged.fs` `HeapTag`
- `compiler/IR/Types.fs` `HeapTag` ("must match")
- `js/Runtime/SpecBuiltins.fs` `HeapTagI64`
- `compiler/QuoteLang/TypedPtr.fs` `Offsets` (the only one with tags 8 and 9)

On top of that, Builtins.fs and FSharpRuntimeBuiltins.fs use the literals `2L`, `3L`, `8L`, `10L`, `11L`.

**F6: tags shared by unrelated kinds.**
- Tag 5 is both a box (1 slot) and a symbol (object layout), told apart by the count.
- Tag 2 with magic 0x43 is a closure environment, not an object.

Both were already the cause of a GC bug: every tag-5 object was sized as 8 bytes, so moving a symbol cut it down to its
header (comment at Builtins.fs `gcObjectSizeAt`).

**F7: comments and constants that no longer match the code** (cleanup only, no behavior):
- The `JsStringHeader` comment says `magic:8|length:16`, but the code reads 24 bits.
- `Sizes.LargeArrayHeader = 32L`, but the struct is 16 bytes.
- The `Offsets` large-array comment omits `mapRef`.
- `gcObjectSizeAt` tests `fsharpAggregateTag` twice; the second test is dead.

**Not a defect, a limit to keep in mind:** a record mask is 32 bits. The front-end refuses any aggregate past 32 slots
that mixes references and raw scalars (`fsharpAggregateRootMask`, LayoutEmit.fs:266), so nothing silently goes
untraced. Once F# arrays leave the record kind (step 2), every aggregate left in it is a real record, and 32 bits is
enough for those.

## 3. Target

The header stays one 32-bit word, `[tag:8][flags:8][count:16]`. It holds the kind and, for fixed-size kinds, the size.

| Primitive | Layout | Traced | Gets |
|---|---|---|---|
| **Slots** | `[hdr][length:32][slots...]` (capacity ≥ length where the language grows it) | every slot | JS array storage (#6a/b), property values (#11), closure environments (#4), boxes (#8), coroutine activations, F# arrays of references |
| **Bytes** | `[hdr][length:32][bytes...]`, with an element width in the flags | none | F# `byte[]` and other raw-element arrays, ArrayBuffer store (#7), later possibly strings (#2) and numbers (#1) |
| **Record** | `[hdr: count 16][rootMask:32][fields...]` | by mask | F# records, tuples, cons cells, DU cases; later the fixed JS kinds (#3, #5, #9, #12) if that pays |

Lengths are 32 bits wherever the size is not fixed: no sentinel and no 16-bit ceiling. Each primitive has one checked
allocator in the backend (size overflow check, collects, zero-fills, old space for blocks the nursery cannot take) and
one scan case. JS keeps holes, prototypes, `length` and the array dynamic map. F# keeps fixed length and its bounds check.
Neither one adds a layout.

## 4. Steps (one storage family per change, each gated)

Each step lists what it changes and the gates it must pass, beyond the usual recipe in STATUS.md.

0. **F2 alone.** Route `fsharp_array_alloc_*` and `fsharp_byte_array_alloc` through `allocBytes`, throw on overflow,
   and add a small-heap script that allocates large F# arrays late in a nursery (it should fail before the change).
   Gates: small-heap, stress 4096/16384, FCS sweep, test-cps. Small; can go first, on its own.
1. **One tag table (F5, F7).** A backend module owns the tag and magic numbers. The other definitions and the literals
   read from it. Mechanical: `tools/output-hash.sh` must be identical.
2. **Slots and Bytes primitives, F# arrays first.** This lifts the 65,534 limit. F# arrays (root and raw) move out of
   #13 onto the new primitives, and F# `byte[]` moves onto Bytes. Then remove the `VmWire`/`VmEntry` chunking.
   Gates: sweep (0 WRONG), boundary tests at 65,533 / 65,534 / 65,535 / 1M elements, growth past a nursery,
   old-space allocation, a dirty-card scan across a large array, snapshot round trip, small-heap, engine oracle
   (corpus allowlists for GitHub and Python docs drop).
3. **ArrayBuffer onto Bytes (F3).** Typed-array element access reads bytes, not Smis, so the raw-payload magic and its
   special cases go away. This is a JS-side change (typed-array builtins, DOM bridge buffer chains). Gates: jsruntime,
   typed-array conformance cases, DOM leg, `tests/gc-small-heap/typed-arrays-hold-raw-bytes` (expect `.max-slots` to
   drop).
4. **JS array storage onto Slots (F4).** One layout and no sentinel: delete the companion-Smi capacity. Touches the
   baseline inline paths and inline caches, so it is the riskiest step. Measure array-heavy benchmarks before and after.
   Gates: full conformance, both tiers, stress 4096, trap mode.
5. **Environments, boxes and property arrays onto Slots (F6).** Tag 5 and tag 2/0x43 lose their double meaning.
6. **Optional:** express the fixed JS kinds as records with masks, leaving the collector three scan cases plus strings.
   Decide from the collector profile (`tools/gcsample`), not up front.

Steps 0 and 1 are independent and cheap. Step 2 is what corpus pages wait for. Steps 3-5 remove duplication without
user-visible change, and each can stop if its measurement is worse.

## Open questions

- In step 2, should F# arrays of references be JS arrays (as `ResizeArray` already is: no new code, but each access pays
  the small/large branch until step 4), or the new Slots primitive (a little more code now, and the layout step 4 converges
  on)? Recommendation: the new primitive. Reusing JS arrays brings the very sentinel that step 4 removes.
- A JS array header grows by nothing in the target (the companion word becomes the length). A box grows by 4 bytes,
  which rounds to 8 anyway (16 bytes vs 8). Check the box count on a page before step 5.
