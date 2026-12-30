module Js.IR.RuntimeContextLayout

open Js.IR.Types

[<Literal>]
let ContextSize = 1584

[<Literal>]
let PreemptPending = 1568L

[<Literal>]
let PreemptHandler = 1576L

/// The end of the allocation region (absolute address): AllocPtr stays below it. The JS runtime
/// keeps a nursery reserve past it (Context.nurseryReserveBytes); a native runtime need not.
[<Literal>]
let AllocEnd = 8L

[<Literal>]
let MicrotaskQueueHead = 120L

[<Literal>]
let MicrotaskQueueTail = 128L

[<Literal>]
let GcYoungSurvivorEnd = 584L

[<Literal>]
let ShapeTransitionBucketsBase = 680L

/// Global megamorphic own-data property cache: 8192 * 16B (128 KiB), placed immediately
/// after DescriptorMissCache (1M*8 + 4096*16 = 8,454,144 = 0x810000).
[<Literal>]
let MegaPropCacheOffset = 8454144L

[<Literal>]
let MegaPropCacheCapacity = 8192L

[<Literal>]
let MegaPropCacheEntrySize = 16L

[<Literal>]
let MegaPropCacheMask = 8191L

[<Literal>]
let ShapeTransitionBucketCapacity = 688L

[<Literal>]
let ShapeTransitionEntriesBase = 696L

[<Literal>]
let ShapeTransitionEntryCapacity = 704L

[<Literal>]
let ShapeTransitionCount = 712L

[<Literal>]
let TypedArraySetFn = 720L

[<Literal>]
let TypedArraySubarrayFn = 728L

[<Literal>]
let TypedArraySliceFn = 736L

[<Literal>]
let HiddenShapeTransitionBucketsBase = 744L

[<Literal>]
let HiddenShapeTransitionCount = 752L

[<Literal>]
let HiddenShapeEntriesBase = 760L

[<Literal>]
let HiddenShapeEntryCapacity = 768L

[<Literal>]
let HiddenShapeCount = 776L

[<Literal>]
let HiddenSlotICEntriesBase = 784L

[<Literal>]
let HiddenSlotICEntryCapacity = 792L

[<Literal>]
let RuntimeScratchRoot4 = 800L

[<Literal>]
let RuntimeScratchRoot5 = 808L

[<Literal>]
let RuntimeScratchRoot6 = 816L

[<Literal>]
let DomNodeForHandleFunction = 824L

[<Literal>]
let DomHostHandleOfFunction = 832L

[<Literal>]
let DomScriptDidLoadHandler = 840L

[<Literal>]
let TimerRunForFunction = 848L

[<Literal>]
let WebRtcDispatchHandler = 856L

[<Literal>]
let AccessorSetterOverflowBucketsBase = 864L

[<Literal>]
let AccessorSetterOverflowBucketCapacity = 872L

[<Literal>]
let AccessorSetterOverflowEntriesBase = 880L

[<Literal>]
let AccessorSetterOverflowEntryCapacity = 888L

[<Literal>]
let AccessorSetterOverflowCount = 896L

[<Literal>]
let CurrentBaselineSite = 904L

[<Literal>]
let RuntimeContextHeapSlotsBase = 912L

// Collector state after the generic heap slots (912 + 64 * 8).
/// The old semispace in use. OldGenBase / OldGenEnd are the whole reservation.
[<Literal>]
let GcOldCurBase = 1424L
/// Size of each old semispace.
[<Literal>]
let GcOldSpaceSize = 1432L
/// A nursery collection that would take old space past this runs as a full one.
[<Literal>]
let GcOldLimit = 1440L
/// Object-start bitmap of the reservation: a bit per 8 bytes.
[<Literal>]
let GcObjectBitsBase = 1448L
/// Per card, the reference of the object over the card's first byte (32 bits).
[<Literal>]
let GcObjectCoverBase = 1456L
/// Bytes a large allocation will ask of old space after the coming collection.
[<Literal>]
let GcPendingLarge = 1464L

/// Card size: 512 bytes.
[<Literal>]
let CardShift = 9
/// A byte of the card summary covers 2 MiB of heap.
[<Literal>]
let CardSummaryShift = 21

[<Literal>]
let RuntimeContextHeapSlotCount = 64L

/// A traced embedder-owned value in the reserved context tail.
/// Retained until the owning world is reset; existing field offsets stay unchanged.
[<Literal>]
let EmbedderStateRoot = 1472L

/// A traced root for the module values of a compiled F# entry that keeps them across calls
/// (TypedLower `buildEntryMain` with persistent module state): the module record, initialised
/// at the world's first call. Like `EmbedderStateRoot`, it belongs to the world: a new world
/// from the runtime image starts without it, and checkpoints carry it with the context bytes.
[<Literal>]
let EmbedderModuleRoot = 1480L

/// Untraced RegExp legacy capture count followed by nine UTF-16 start/end pairs.
/// As context bytes, these follow a JS world through checkpoint and restoration.
[<Literal>]
let RegexLegacyCaptures = 1488L

// ---------------------------------------------------------------------------
// Field kinds. The runtime declares which 64-bit context fields hold a JS value
// (the collector scans and updates them: Builtins.contextRootSlotNames); a load of
// one of them states Value at its creation. The other fields hold integers and raw
// addresses but are not declared field by field: a load of one keeps the width's
// convention.
// ---------------------------------------------------------------------------
let private rootSlotOffsets = System.Collections.Generic.HashSet<int64>()
let mutable private contextAddress = 0L

let declareRootSlots (offsets: int64 list) =
    lock rootSlotOffsets (fun () -> for o in offsets do rootSlotOffsets.Add o |> ignore)

/// Where the context lives in this process (runtime code reads its fields through literal addresses).
let setContextAddress (address: int64) = contextAddress <- address

/// The kind of a 64-bit load of the context field at `offset`.
let loadKindAt (offset: int64) : LoadKind =
    let isRoot = lock rootSlotOffsets (fun () -> rootSlotOffsets.Contains offset)
    if isRoot then LoadKind.stated ValueKind.Value
    else LoadKind.stated ValueKind.Int

/// The kind of a 64-bit load of absolute address `address`: a context field's, when it is one.
let loadKindAtAddress (address: int64) : LoadKind =
    if contextAddress = 0L then LoadKind.stated ValueKind.Int
    else loadKindAt (address - contextAddress)
