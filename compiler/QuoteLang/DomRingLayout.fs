/// Shared layout of the DOM command ring — addresses, header slots, and opcodes.
///
/// Referenced by BOTH sides so they cannot diverge:
///  - the managed applier `Browser.DomCommandRing` (app), which mmaps the arena
///    and drains it into `Browser.MutableDom`, and
///  - the QuoteLang DOM shell (compiler), whose method bodies `store64i` mutation
///    commands straight into the ring with no managed crossing.
///
/// See docs/DOM-BATCHED-BOUNDARY-DESIGN.md.
module Js.QuoteLang.DomRingLayout

// Fixed mmap bases (MAP_FIXED_NOREPLACE above 0x500000000000), clear of the
// perf-buffer / dyn-key / route-table cluster (0x500100800000..0x50010D......).
[<Literal>]
let HeaderBase = 0x500130000000L
[<Literal>]
let RingBase = 0x500140000000L
[<Literal>]
let RingBytes = 134217728   // 128 MiB (virtual; pages commit on use)

// Header slots (absolute addresses; one int64 each).
let writeCursorAddr = HeaderBase + 0L    // next ring byte JS will write (JS-advanced)
let readCursorAddr  = HeaderBase + 8L    // next ring byte managed will read (managed-advanced)
let jsIdCounterAddr = HeaderBase + 16L   // next JS-minted id ordinal (JS-advanced)
let dirtyAddr       = HeaderBase + 24L   // non-zero when mutations are pending
let bodyIdAddr      = HeaderBase + 32L   // registry id of document.body (managed-seeded)
let docElemIdAddr   = HeaderBase + 40L   // registry id of documentElement (managed-seeded)
let headIdAddr      = HeaderBase + 48L   // registry id of document.head (managed-seeded)
let dropWriteAddr   = HeaderBase + 56L   // drop-ring write cursor (collector-advanced)
let dropReadAddr    = HeaderBase + 64L   // drop-ring read cursor (managed-advanced)
let weakActiveAddr  = HeaderBase + 72L  // non-zero when thin DOM installed; gates the collector pass
let overflowAddr    = HeaderBase + 80L   // count of commands dropped on ring-full
let ringBaseAddr    = RingBase

// Weak id -> wrapper table (the GC cleaner; see design doc §6). Entries are
// [id:int64, wrapperBits:int64]; refs are NOT traced as roots. The minor
// collector's post-scan pass updates forwarded refs, and clears dead entries
// while appending their ids to the drop ring. Allocated in Js.Runtime.Builtins
// (alongside the collector) so the baked addresses are always mapped.
[<Literal>]
let WeakTableBase = 0x500132000000L
[<Literal>]
let WeakTableCapacity = 65536L     // entries (16 bytes each; power of two)
[<Literal>]
let DropRingBase = 0x500133000000L
[<Literal>]
let DropRingCapacity = 1048576L    // ids (8 bytes each)

// JS-minted id partition: a partition bit distinguishes JS-minted from
// managed-minted ids; both share the one managed registry, no coordination.
// Ids round-trip through JS numbers (JsHeap.int/intValue), whose Smi encoding
// is 32-bit (v <<< 3 | 1) with payload range -2^28 .. 2^28-1 — so the partition
// bit sits at 2^27 to keep every id strictly inside Smi range (measured: a
// 2^28 id decodes as its NEGATIVE after the round trip; sign-bit overflow).
// Gives 2^27 ids per side — ample for real pages.
[<Literal>]
let JsIdBit = 0x8000000L   // 1 <<< 27

// Opcodes (word 0 of each record). Record layouts are documented in the applier.
[<Literal>]
let OP_CREATE_ELEMENT = 1L   // [op, id, tagChain]
[<Literal>]
let OP_CREATE_TEXT = 2L      // [op, id, textChain]
[<Literal>]
let OP_CREATE_COMMENT = 3L   // [op, id, textChain]
[<Literal>]
let OP_CREATE_FRAGMENT = 4L  // [op, id, 0] (uniform create record; chain unused)
[<Literal>]
let OP_APPEND_CHILD = 16L    // [op, parent, child]
[<Literal>]
let OP_INSERT_BEFORE = 17L   // [op, parent, newChild, refChild]
[<Literal>]
let OP_REMOVE = 18L          // [op, node]
[<Literal>]
let OP_SET_ATTR = 32L        // [op, node, nameChain, valChain]
[<Literal>]
let OP_REMOVE_ATTR = 33L     // [op, node, nameChain]
[<Literal>]
let OP_SET_TEXT = 34L        // [op, node, textChain]
[<Literal>]
let OP_SET_STYLE = 35L       // [op, node, nameChain, valChain]
[<Literal>]
let OP_ADD_CLASS = 36L       // [op, node, classChain]
[<Literal>]
let OP_REMOVE_CLASS = 37L    // [op, node, classChain]
