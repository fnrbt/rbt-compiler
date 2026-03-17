/// Native GC runtime state for the JavaScript heap.
/// The collector body now lives in QuoteLang/native code; this module only owns
/// host-side initialization for semispace metadata and the card table buffer.
module Js.Runtime.Gc

open System.Runtime.InteropServices
open Js.Runtime.Context

/// Forwarding pointer marker written into moved objects during minor collection.
[<Literal>]
let ForwardingMarker = 0x7FFFFFFF

/// Card table backing storage for the future old-to-young write barrier.
let mutable cardTableSize = 0
let mutable cardTableBase = 0n

/// Generation counter mirrored into tab snapshots.
/// The native collector does not update this yet.
let mutable gcGeneration : int = 0

let initCardTable (heapSize: int) =
    let numCards = (heapSize + 511) / 512
    cardTableSize <- numCards
    if cardTableBase <> 0n then
        Marshal.FreeHGlobal(cardTableBase)
    cardTableBase <- Marshal.AllocHGlobal(numCards)
    for i in 0 .. numCards - 1 do
        Marshal.WriteByte(cardTableBase + nativeint i, 0uy)

/// Initialize context fields that describe the heap layout for the native collector.
let initGcFields (heapBase: nativeint) (spaceSize: int) (oldGenBase: nativeint) (oldGenEnd: nativeint) =
    let fromBase = heapBase
    let toBase = heapBase + nativeint spaceSize
    writeCtx64 (int ContextOffsets.YoungFromBase) (int64 fromBase)
    writeCtx64 (int ContextOffsets.YoungToBase) (int64 toBase)
    writeCtx64 (int ContextOffsets.YoungSize) (int64 spaceSize)
    writeCtx64 (int ContextOffsets.AllocEnd) (int64 fromBase + int64 spaceSize)
    initCardTable (spaceSize * 2 + int (oldGenEnd - oldGenBase))
    writeCtx64 (int ContextOffsets.CardTableBase) (int64 cardTableBase)
    writeCtx64 (int ContextOffsets.OldGenBase) (int64 oldGenBase)
    writeCtx64 (int ContextOffsets.OldAllocPtr) (int64 oldGenBase)
    writeCtx64 (int ContextOffsets.OldGenEnd) (int64 oldGenEnd)
    writeCtx64 (int ContextOffsets.DirtyCardMin) -1L
    writeCtx64 (int ContextOffsets.DirtyCardMax) -1L
    writeCtx64 (int ContextOffsets.GcRootSpillBase) 0L
    writeCtx64 (int ContextOffsets.GcRootSpillCount) 0L
