/// Native GC runtime state for the JavaScript heap.
/// The collector body lives in QuoteLang (Builtins.createGcCollectBuiltin); this module owns
/// the host side: the heap layout in the context, and the card and object tables.
module Js.Runtime.Gc

open System.Runtime.InteropServices
open Js.Runtime.Context

[<DllImport("libc", EntryPoint = "mmap", SetLastError = true)>]
extern nativeint private mmapTable(nativeint addr, unativeint length, int prot, int flags, int fd, int64 offset)

[<DllImport("libc", EntryPoint = "munmap", SetLastError = true)>]
extern int private munmapTable(nativeint addr, unativeint length)

/// Zeroed memory that costs nothing until it is touched.
let private mapTable (bytes: int64) : nativeint =
    let PROT_RW = 1 ||| 2
    let MAP_PRIVATE_ANON = 0x02 ||| Js.Asm.Memory.Unix.MAP_ANON_FLAG
    let p = mmapTable(0n, unativeint bytes, PROT_RW, MAP_PRIVATE_ANON, -1, 0L)
    if p = nativeint -1 then failwithf "cannot map a GC table of %d bytes" bytes
    p

let mutable cardTableSize = 0
let mutable cardTableBase = 0n
let mutable cardSummaryBase = 0n
let mutable objectBitsBase = 0n
let mutable objectCoverBase = 0n
let mutable private tableBytes = (0L, 0L, 0L, 0L)

/// Generation counter mirrored into tab snapshots.
/// The native collector does not update this yet.
let mutable gcGeneration : int = 0

let private unmapIf (p: nativeint) (bytes: int64) =
    if p <> 0n then munmapTable(p, unativeint bytes) |> ignore

/// The tables for a heap of `heapBytes` of which `oldBytes` are old space (both halves).
/// The summary's scan reads eight bytes at a time, so each table ends with a spare word.
let initTables (heapBytes: int64) (oldBytes: int64) =
    let (a, b, c, d) = tableBytes
    unmapIf cardTableBase a
    unmapIf cardSummaryBase b
    unmapIf objectBitsBase c
    unmapIf objectCoverBase d
    let cards = (heapBytes >>> Js.IR.RuntimeContextLayout.CardShift) + 16L
    let summary = (heapBytes >>> Js.IR.RuntimeContextLayout.CardSummaryShift) + 16L
    let bits = (oldBytes >>> 6) + 16L
    let cover = ((oldBytes >>> Js.IR.RuntimeContextLayout.CardShift) + 16L) * 4L
    cardTableSize <- int cards
    cardTableBase <- mapTable cards
    cardSummaryBase <- mapTable summary
    objectBitsBase <- mapTable bits
    objectCoverBase <- mapTable cover
    tableBytes <- (cards, summary, bits, cover)

/// Publish the tables and the fixed geometry of the heap in the context.
let publishTables () =
    writeCtx64 (int ContextOffsets.CardTableBase) (int64 cardTableBase)
    writeCtx64 (int ContextOffsets.CardSummaryBase) (int64 cardSummaryBase)
    writeCtx64 (int Js.IR.RuntimeContextLayout.GcObjectBitsBase) (int64 objectBitsBase)
    writeCtx64 (int Js.IR.RuntimeContextLayout.GcObjectCoverBase) (int64 objectCoverBase)

/// Initialize context fields that describe the heap layout for the native collector.
let initGcFields (heapBase: nativeint) (spaceSize: int) (oldGenBase: nativeint) (oldGenEnd: nativeint) =
    let fromBase = heapBase
    let toBase = heapBase + nativeint spaceSize
    let oldSpace = (oldGenEnd - oldGenBase) / 2n
    writeCtx64 (int ContextOffsets.YoungFromBase) (int64 fromBase)
    writeCtx64 (int ContextOffsets.YoungToBase) (int64 toBase)
    writeCtx64 (int ContextOffsets.YoungSize) (int64 spaceSize)
    writeCtx64 (int ContextOffsets.YoungLimit) (int64 (oldGenBase - heapBase))
    writeCtx64 (int ContextOffsets.GcYoungSurvivorEnd) (int64 fromBase + 8L)
    writeCtx64 (int ContextOffsets.AllocEnd) (int64 (nurseryAllocLimit fromBase (int64 spaceSize)))
    initTables (int64 (oldGenEnd - heapBase)) (int64 (oldGenEnd - oldGenBase))
    publishTables ()
    writeCtx64 (int ContextOffsets.OldGenBase) (int64 oldGenBase)
    writeCtx64 (int ContextOffsets.OldAllocPtr) (int64 oldGenBase)
    writeCtx64 (int ContextOffsets.OldGenEnd) (int64 oldGenEnd)
    writeCtx64 (int Js.IR.RuntimeContextLayout.GcOldCurBase) (int64 oldGenBase)
    writeCtx64 (int Js.IR.RuntimeContextLayout.GcOldSpaceSize) (int64 oldSpace)
    writeCtx64 (int Js.IR.RuntimeContextLayout.GcOldLimit) (int64 (oldGenBase + oldSpace))
    writeCtx64 (int ContextOffsets.GcRootSpillBase) 0L
    writeCtx64 (int ContextOffsets.GcRootSpillCount) 0L
