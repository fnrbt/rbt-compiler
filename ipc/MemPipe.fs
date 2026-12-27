module Rbt.Ipc.MemPipe

// ============================================================================
// RMP1: Reusable bidirectional shared-memory pipe with buffer chains.
//
// Pure F#, zero BCL I/O, zero reflection, zero Marshal, zero Buffer.BlockCopy.
// Compiles cleanly under .NET, NativeAOT, dotnet fsi, and rbtc (rbt-os kernel).
//
// Binary layout (little-endian, cache-line padded 64B header sections):
//   +0x000  Static header (64B)
//   +0x040  Ring A->B (128B header + 64 * 16B slots = 0x480 bytes)
//   +0x4C0  Ring B->A (128B header + 64 * 16B slots = 0x480 bytes)
//   +0x940  Return Ring A header (B->A, returns A-owned chunks, 128B)
//   +0x9C0  Return Ring B header (A->B, returns B-owned chunks, 128B)
//   +0x1000 Return Ring A slots (retCap * 4B)
//   ...     Return Ring B slots (retCap * 4B)
//   ...     Chunk Descriptor Table (chunkCount * 16B: next, offset, len, flags)
//   ...     4096-aligned Data Pool (chunkCount * chunkSize bytes)
//
// Each peer owns a disjoint half of the chunk pool:
//   Peer A owns [0 .. chunkCount/2 - 1]
//   Peer B owns [chunkCount/2 .. chunkCount - 1]
// Return rings have capacity >= chunkCount/2, so returning freed chunks to
// their owner never blocks. Messages exceeding a peer's owned pool stream
// transparently across continuation segments flagged with FlagMore.
// ============================================================================

[<Literal>]
let Magic = 0x31504D52u // "RMP1"

[<Literal>]
let Version = 1u

[<Literal>]
let RingCap = 64

[<Literal>]
let RingSlotSize = 16

[<Literal>]
let DescSize = 16

[<Literal>]
let FlagMore = 1u

[<Literal>]
let FlagClose = 2u

[<Literal>]
let MinChunkSize = 4096

[<Literal>]
let private PageBytes = 4096

// Static header field offsets
[<Literal>]
let private OffMagic = 0x000
[<Literal>]
let private OffVersion = 0x004
[<Literal>]
let private OffTotalBytes = 0x008
[<Literal>]
let private OffChunkSize = 0x00C
[<Literal>]
let private OffChunkCount = 0x010
[<Literal>]
let private OffRingCap = 0x014
[<Literal>]
let private OffRetCap = 0x018
[<Literal>]
let private OffRetASlotsOff = 0x01C
[<Literal>]
let private OffRetBSlotsOff = 0x020
[<Literal>]
let private OffDescTableOff = 0x024
[<Literal>]
let private OffDataOffset = 0x028
[<Literal>]
let private OffClosed = 0x02C

// Ring base offsets
[<Literal>]
let private OffRingAtoB = 0x040
[<Literal>]
let private OffRingBtoA = 0x4C0
[<Literal>]
let private OffRetAHeader = 0x940
[<Literal>]
let private OffRetBHeader = 0x9C0

// Cache-line padded offsets within any ring header
[<Literal>]
let private RingOffWriteHead = 0x00
[<Literal>]
let private RingOffProducerWaiters = 0x04
[<Literal>]
let private RingOffReadTail = 0x40
[<Literal>]
let private RingOffConsumerWaiters = 0x44
[<Literal>]
let private RingOffInlineSlots = 0x80

// Chunk descriptor offsets within DescSize (16B)
[<Literal>]
let private DescOffNext = 0
[<Literal>]
let private DescOffOffset = 4
[<Literal>]
let private DescOffLen = 8
[<Literal>]
let private DescOffFlags = 12

/// Low-level shared-memory backing interface.
/// FutexWait returns: 0 = woken/value changed, 1 = value mismatch (EAGAIN), 2 = timeout/error.
type MemPipeBacking = {
    TotalBytes: int
    ReadU32: int -> uint32
    WriteU32: int -> uint32 -> unit
    ReadI32: int -> int
    WriteI32: int -> int -> unit
    AddI32: int -> int -> int
    ReadBytes: int -> byte[] -> int -> int -> unit
    WriteBytes: int -> byte[] -> int -> int -> unit
    MemoryBarrier: unit -> unit
    FutexWait: int -> int -> int -> int
    FutexWake: int -> int -> int
}

let private isPow2 (n: int) : bool =
    n > 0 && (n &&& (n - 1)) = 0

let private nextPow2 (n: int) : int =
    let mutable p = 1
    while p < n && p < 0x40000000 do
        p <- p <<< 1
    p

let private alignUp (v: int) (align: int) : int =
    let m = align - 1
    (v + m) &&& (~~~m)

let private computeLayout (chunkSize: int) (chunkCount: int) : Result<int * int * int * int * int * int, string> =
    if chunkSize < MinChunkSize || not (isPow2 chunkSize) then
        Error "chunkSize must be a power of two >= 4096"
    elif chunkCount < 4 || (chunkCount &&& 1) <> 0 then
        Error "chunkCount must be even and >= 4"
    else
        let half = chunkCount / 2
        let retCap = nextPow2 (if half < 4 then 4 else half)
        let retASlotsOff = PageBytes
        let retBSlotsOff = retASlotsOff + retCap * 4
        let descTableOff = alignUp (retBSlotsOff + retCap * 4) 64
        let dataOffset = alignUp (descTableOff + chunkCount * DescSize) PageBytes
        let total64 = int64 dataOffset + int64 chunkCount * int64 chunkSize
        if total64 > 0x7FFF0000L then
            Error "MemPipe region exceeds 2 GiB int32 offset limit"
        else
            Ok (retCap, retASlotsOff, retBSlotsOff, descTableOff, dataOffset, int total64)

let computeRegionBytes (chunkSize: int) (chunkCount: int) : int =
    match computeLayout chunkSize chunkCount with
    | Ok (_, _, _, _, _, totalBytes) -> totalBytes
    | Error _ -> -1

let initRegion (backing: MemPipeBacking) (chunkSize: int) (chunkCount: int) : Result<unit, string> =
    match computeLayout chunkSize chunkCount with
    | Error e -> Error e
    | Ok (retCap, retASlotsOff, retBSlotsOff, descTableOff, dataOffset, totalBytes) ->
        if backing.TotalBytes < totalBytes then
            Error "backing region smaller than required MemPipe size"
        else
            // Zero header page + return rings + descriptor table
            let zeros = Array.zeroCreate<byte> 4096
            let mutable off = 0
            while off < dataOffset do
                let n = if dataOffset - off < 4096 then dataOffset - off else 4096
                backing.WriteBytes off zeros 0 n
                off <- off + n
            // Static header
            backing.WriteU32 OffMagic Magic
            backing.WriteU32 OffVersion Version
            backing.WriteI32 OffTotalBytes totalBytes
            backing.WriteI32 OffChunkSize chunkSize
            backing.WriteI32 OffChunkCount chunkCount
            backing.WriteI32 OffRingCap RingCap
            backing.WriteI32 OffRetCap retCap
            backing.WriteI32 OffRetASlotsOff retASlotsOff
            backing.WriteI32 OffRetBSlotsOff retBSlotsOff
            backing.WriteI32 OffDescTableOff descTableOff
            backing.WriteI32 OffDataOffset dataOffset
            backing.WriteI32 OffClosed 0
            // Initialize chunk descriptors to unlinked (-1)
            let mutable ci = 0
            while ci < chunkCount do
                let dOff = descTableOff + ci * DescSize
                backing.WriteI32 (dOff + DescOffNext) -1
                backing.WriteI32 (dOff + DescOffOffset) 0
                backing.WriteI32 (dOff + DescOffLen) 0
                backing.WriteU32 (dOff + DescOffFlags) 0u
                ci <- ci + 1
            // Populate Return Ring A with [0..half-1] and Return Ring B with [half..chunkCount-1]
            let half = chunkCount / 2
            let mutable i = 0
            while i < half do
                backing.WriteI32 (retASlotsOff + i * 4) i
                backing.WriteI32 (retBSlotsOff + i * 4) (half + i)
                i <- i + 1
            backing.WriteU32 (OffRetAHeader + RingOffWriteHead) (uint32 half)
            backing.WriteU32 (OffRetAHeader + RingOffReadTail) 0u
            backing.WriteU32 (OffRetBHeader + RingOffWriteHead) (uint32 half)
            backing.WriteU32 (OffRetBHeader + RingOffReadTail) 0u
            backing.MemoryBarrier ()
            Ok ()

type MemPipeEndpoint = {
    Backing: MemPipeBacking
    IsPeerB: bool
    ChunkSize: int
    ChunkCount: int
    OwnedCount: int
    RingCap: int
    RetCap: int
    DescTableOff: int
    DataOffset: int
    SendRingHdr: int
    SendRingSlots: int
    RecvRingHdr: int
    RecvRingSlots: int
    MyRetHdr: int
    MyRetSlots: int
    PeerRetHdr: int
    PeerRetSlots: int
    OwnedStart: int
    OwnedEnd: int
    FreeStack: int[]
    mutable FreeTop: int
    Scratch: byte[]
    mutable ClosedLocal: bool
}

let private attachPeer (backing: MemPipeBacking) (isPeerB: bool) : Result<MemPipeEndpoint, string> =
    if backing.TotalBytes < PageBytes then
        Error "MemPipe backing too small for header page"
    elif backing.ReadU32 OffMagic <> Magic then
        Error "MemPipe bad magic"
    elif backing.ReadU32 OffVersion <> Version then
        Error "MemPipe unsupported version"
    else
        let totalBytes = backing.ReadI32 OffTotalBytes
        let chunkSize = backing.ReadI32 OffChunkSize
        let chunkCount = backing.ReadI32 OffChunkCount
        let ringCap = backing.ReadI32 OffRingCap
        let retCap = backing.ReadI32 OffRetCap
        let retASlotsOff = backing.ReadI32 OffRetASlotsOff
        let retBSlotsOff = backing.ReadI32 OffRetBSlotsOff
        let descTableOff = backing.ReadI32 OffDescTableOff
        let dataOffset = backing.ReadI32 OffDataOffset
        if totalBytes <= 0 || totalBytes > backing.TotalBytes ||
           chunkSize < MinChunkSize || not (isPow2 chunkSize) ||
           chunkCount < 4 || (chunkCount &&& 1) <> 0 ||
           ringCap <> RingCap || retCap < chunkCount / 2 || not (isPow2 retCap) ||
           dataOffset < PageBytes ||
           int64 dataOffset + int64 chunkCount * int64 chunkSize > int64 totalBytes then
            Error "MemPipe invalid header geometry"
        else
            let half = chunkCount / 2
            let sendHdr = if isPeerB then OffRingBtoA else OffRingAtoB
            let recvHdr = if isPeerB then OffRingAtoB else OffRingBtoA
            let myRetHdr = if isPeerB then OffRetBHeader else OffRetAHeader
            let myRetSlots = if isPeerB then retBSlotsOff else retASlotsOff
            let peerRetHdr = if isPeerB then OffRetAHeader else OffRetBHeader
            let peerRetSlots = if isPeerB then retASlotsOff else retBSlotsOff
            let ownedStart = if isPeerB then half else 0
            let ownedEnd = if isPeerB then chunkCount else half
            Ok {
                Backing = backing
                IsPeerB = isPeerB
                ChunkSize = chunkSize
                ChunkCount = chunkCount
                OwnedCount = half
                RingCap = ringCap
                RetCap = retCap
                DescTableOff = descTableOff
                DataOffset = dataOffset
                SendRingHdr = sendHdr
                SendRingSlots = sendHdr + RingOffInlineSlots
                RecvRingHdr = recvHdr
                RecvRingSlots = recvHdr + RingOffInlineSlots
                MyRetHdr = myRetHdr
                MyRetSlots = myRetSlots
                PeerRetHdr = peerRetHdr
                PeerRetSlots = peerRetSlots
                OwnedStart = ownedStart
                OwnedEnd = ownedEnd
                FreeStack = Array.zeroCreate<int> half
                FreeTop = 0
                Scratch = Array.zeroCreate<byte> 16
                ClosedLocal = false
            }

let attachPeerA (backing: MemPipeBacking) : Result<MemPipeEndpoint, string> =
    attachPeer backing false

let attachPeerB (backing: MemPipeBacking) : Result<MemPipeEndpoint, string> =
    attachPeer backing true

let isClosed (ep: MemPipeEndpoint) : bool =
    ep.ClosedLocal || ep.Backing.ReadI32 OffClosed <> 0

let hasPending (ep: MemPipeEndpoint) : bool =
    let b = ep.Backing
    b.ReadU32 (ep.RecvRingHdr + RingOffWriteHead) <> b.ReadU32 (ep.RecvRingHdr + RingOffReadTail)

let private wakeOffset (b: MemPipeBacking) (off: int) : unit =
    b.FutexWake off 0x7FFFFFFF |> ignore

let close (ep: MemPipeEndpoint) : unit =
    if not ep.ClosedLocal then
        ep.ClosedLocal <- true
        let b = ep.Backing
        b.WriteI32 OffClosed 1
        b.MemoryBarrier ()
        wakeOffset b (OffRingAtoB + RingOffWriteHead)
        wakeOffset b (OffRingAtoB + RingOffReadTail)
        wakeOffset b (OffRingBtoA + RingOffWriteHead)
        wakeOffset b (OffRingBtoA + RingOffReadTail)
        wakeOffset b (OffRetAHeader + RingOffWriteHead)
        wakeOffset b (OffRetBHeader + RingOffWriteHead)

let private descOff (ep: MemPipeEndpoint) (chunkIdx: int) : int =
    ep.DescTableOff + chunkIdx * DescSize

let chunkDataOff (ep: MemPipeEndpoint) (chunkIdx: int) : int =
    ep.DataOffset + chunkIdx * ep.ChunkSize

let private drainMyRetRing (ep: MemPipeEndpoint) : int =
    let b = ep.Backing
    let mask = uint32 (ep.RetCap - 1)
    let mutable tail = b.ReadU32 (ep.MyRetHdr + RingOffReadTail)
    let head = b.ReadU32 (ep.MyRetHdr + RingOffWriteHead)
    let mutable drained = 0
    while tail <> head && ep.FreeTop < ep.OwnedCount do
        let slot = int (tail &&& mask)
        let idx = b.ReadI32 (ep.MyRetSlots + slot * 4)
        if idx >= ep.OwnedStart && idx < ep.OwnedEnd then
            ep.FreeStack.[ep.FreeTop] <- idx
            ep.FreeTop <- ep.FreeTop + 1
            drained <- drained + 1
        tail <- tail + 1u
    if drained > 0 then
        b.MemoryBarrier ()
        b.WriteU32 (ep.MyRetHdr + RingOffReadTail) tail
        b.MemoryBarrier ()
    drained

let private allocChunkBlocking (ep: MemPipeEndpoint) : Result<int, string> =
    if ep.FreeTop > 0 then
        ep.FreeTop <- ep.FreeTop - 1
        Ok ep.FreeStack.[ep.FreeTop]
    else
        let b = ep.Backing
        let mutable result = Error "MemPipe closed"
        let mutable doneLoop = false
        while not doneLoop do
            if drainMyRetRing ep > 0 then
                ep.FreeTop <- ep.FreeTop - 1
                result <- Ok ep.FreeStack.[ep.FreeTop]
                doneLoop <- true
            elif isClosed ep then
                doneLoop <- true
            else
                let head = b.ReadU32 (ep.MyRetHdr + RingOffWriteHead)
                let mutable spins = 0
                while spins < 64 && b.ReadU32 (ep.MyRetHdr + RingOffWriteHead) = head && not (isClosed ep) do
                    spins <- spins + 1
                if b.ReadU32 (ep.MyRetHdr + RingOffWriteHead) <> head then
                    ()
                elif isClosed ep then
                    doneLoop <- true
                else
                    b.AddI32 (ep.MyRetHdr + RingOffConsumerWaiters) 1 |> ignore
                    b.MemoryBarrier ()
                    if b.ReadU32 (ep.MyRetHdr + RingOffWriteHead) = head && not (isClosed ep) then
                        b.FutexWait (ep.MyRetHdr + RingOffWriteHead) (int head) -1 |> ignore
                    b.AddI32 (ep.MyRetHdr + RingOffConsumerWaiters) -1 |> ignore
        result

let private returnChain (ep: MemPipeEndpoint) (headChunk: int) : unit =
    if headChunk >= 0 then
        let b = ep.Backing
        let mask = uint32 (ep.RetCap - 1)
        let mutable head = b.ReadU32 (ep.PeerRetHdr + RingOffWriteHead)
        let mutable cur = headChunk
        let mutable count = 0
        let peerStart = if ep.IsPeerB then 0 else ep.OwnedCount
        let peerEnd = if ep.IsPeerB then ep.OwnedCount else ep.ChunkCount
        let mutable steps = 0
        while cur >= 0 && cur < ep.ChunkCount && steps < ep.ChunkCount do
            let dOff = descOff ep cur
            let next = b.ReadI32 (dOff + DescOffNext)
            b.WriteI32 (dOff + DescOffNext) -1
            b.WriteI32 (dOff + DescOffOffset) 0
            b.WriteI32 (dOff + DescOffLen) 0
            b.WriteU32 (dOff + DescOffFlags) 0u
            if cur >= peerStart && cur < peerEnd then
                let slot = int (head &&& mask)
                b.WriteI32 (ep.PeerRetSlots + slot * 4) cur
                head <- head + 1u
                count <- count + 1
            cur <- next
            steps <- steps + 1
        if count > 0 then
            b.MemoryBarrier ()
            b.WriteU32 (ep.PeerRetHdr + RingOffWriteHead) head
            b.MemoryBarrier ()
            if b.ReadI32 (ep.PeerRetHdr + RingOffConsumerWaiters) > 0 then
                b.FutexWake (ep.PeerRetHdr + RingOffWriteHead) 1 |> ignore

let private pushSendDescriptor (ep: MemPipeEndpoint) (headChunk: int) (totalBytes: int) (kind: uint32) (flags: uint32) : Result<unit, string> =
    let b = ep.Backing
    let mask = uint32 (ep.RingCap - 1)
    let mutable ok = false
    let mutable doneLoop = false
    while not doneLoop do
        if isClosed ep then
            doneLoop <- true
        else
            let head = b.ReadU32 (ep.SendRingHdr + RingOffWriteHead)
            let tail = b.ReadU32 (ep.SendRingHdr + RingOffReadTail)
            if int (head - tail) < ep.RingCap then
                let slotOff = ep.SendRingSlots + int (head &&& mask) * RingSlotSize
                b.WriteI32 slotOff headChunk
                b.WriteI32 (slotOff + 4) totalBytes
                b.WriteU32 (slotOff + 8) kind
                b.WriteU32 (slotOff + 12) flags
                b.MemoryBarrier ()
                b.WriteU32 (ep.SendRingHdr + RingOffWriteHead) (head + 1u)
                b.MemoryBarrier ()
                if b.ReadI32 (ep.SendRingHdr + RingOffConsumerWaiters) > 0 then
                    b.FutexWake (ep.SendRingHdr + RingOffWriteHead) 1 |> ignore
                ok <- true
                doneLoop <- true
            else
                let mutable spins = 0
                while spins < 64 && b.ReadU32 (ep.SendRingHdr + RingOffReadTail) = tail && not (isClosed ep) do
                    spins <- spins + 1
                if b.ReadU32 (ep.SendRingHdr + RingOffReadTail) = tail && not (isClosed ep) then
                    b.AddI32 (ep.SendRingHdr + RingOffProducerWaiters) 1 |> ignore
                    b.MemoryBarrier ()
                    if b.ReadU32 (ep.SendRingHdr + RingOffReadTail) = tail && not (isClosed ep) then
                        b.FutexWait (ep.SendRingHdr + RingOffReadTail) (int tail) -1 |> ignore
                    b.AddI32 (ep.SendRingHdr + RingOffProducerWaiters) -1 |> ignore
    if ok then Ok () else Error "MemPipe closed"

let private popRecvDescriptor (ep: MemPipeEndpoint) (timeoutMs: int) : Result<(int * int * uint32 * uint32) option, string> =
    let b = ep.Backing
    let mask = uint32 (ep.RingCap - 1)
    let mutable outcome : Result<(int * int * uint32 * uint32) option, string> = Ok None
    let mutable doneLoop = false
    while not doneLoop do
        let head = b.ReadU32 (ep.RecvRingHdr + RingOffWriteHead)
        let tail = b.ReadU32 (ep.RecvRingHdr + RingOffReadTail)
        if head <> tail then
            b.MemoryBarrier ()
            let slotOff = ep.RecvRingSlots + int (tail &&& mask) * RingSlotSize
            let headChunk = b.ReadI32 slotOff
            let totalBytes = b.ReadI32 (slotOff + 4)
            let kind = b.ReadU32 (slotOff + 8)
            let flags = b.ReadU32 (slotOff + 12)
            b.MemoryBarrier ()
            b.WriteU32 (ep.RecvRingHdr + RingOffReadTail) (tail + 1u)
            b.MemoryBarrier ()
            if b.ReadI32 (ep.RecvRingHdr + RingOffProducerWaiters) > 0 then
                b.FutexWake (ep.RecvRingHdr + RingOffReadTail) 1 |> ignore
            if (flags &&& FlagClose) <> 0u then
                outcome <- Ok None
            else
                outcome <- Ok (Some (headChunk, totalBytes, kind, flags))
            doneLoop <- true
        elif isClosed ep then
            outcome <- Ok None
            doneLoop <- true
        elif timeoutMs = 0 then
            outcome <- Ok None
            doneLoop <- true
        else
            let mutable spins = 0
            while spins < 64 && b.ReadU32 (ep.RecvRingHdr + RingOffWriteHead) = head && not (isClosed ep) do
                spins <- spins + 1
            if b.ReadU32 (ep.RecvRingHdr + RingOffWriteHead) <> head then
                ()
            elif isClosed ep then
                outcome <- Ok None
                doneLoop <- true
            else
                b.AddI32 (ep.RecvRingHdr + RingOffConsumerWaiters) 1 |> ignore
                b.MemoryBarrier ()
                let waitRc =
                    if b.ReadU32 (ep.RecvRingHdr + RingOffWriteHead) = head && not (isClosed ep) then
                        b.FutexWait (ep.RecvRingHdr + RingOffWriteHead) (int head) timeoutMs
                    else 0
                b.AddI32 (ep.RecvRingHdr + RingOffConsumerWaiters) -1 |> ignore
                if waitRc = 2 then
                    outcome <- Ok None
                    doneLoop <- true
    outcome

// ============================================================================
// Zero-copy Buffer-Chain Writer
// ============================================================================

type MemChainWriter = {
    Endpoint: MemPipeEndpoint
    Kind: uint32
    mutable HeadChunk: int
    mutable TailChunk: int
    mutable CurPos: int
    mutable SegmentBytes: int
    mutable TotalBytes: int
    mutable Failed: string
}

let beginWrite (ep: MemPipeEndpoint) (kind: uint32) : MemChainWriter =
    { Endpoint = ep
      Kind = kind
      HeadChunk = -1
      TailChunk = -1
      CurPos = 0
      SegmentBytes = 0
      TotalBytes = 0
      Failed = "" }

let private finalizeCurrentChunkLen (w: MemChainWriter) : unit =
    if w.TailChunk >= 0 then
        let dOff = descOff w.Endpoint w.TailChunk
        w.Endpoint.Backing.WriteI32 (dOff + DescOffLen) w.CurPos

let private flushPartial (w: MemChainWriter) : bool =
    if w.HeadChunk < 0 then true
    else
        finalizeCurrentChunkLen w
        match pushSendDescriptor w.Endpoint w.HeadChunk w.SegmentBytes w.Kind FlagMore with
        | Ok () ->
            w.HeadChunk <- -1
            w.TailChunk <- -1
            w.CurPos <- 0
            w.SegmentBytes <- 0
            true
        | Error e ->
            w.Failed <- e
            false

let private tryAllocChunkNow (ep: MemPipeEndpoint) : int =
    if ep.FreeTop > 0 then
        ep.FreeTop <- ep.FreeTop - 1
        ep.FreeStack.[ep.FreeTop]
    elif drainMyRetRing ep > 0 then
        ep.FreeTop <- ep.FreeTop - 1
        ep.FreeStack.[ep.FreeTop]
    else
        -1

let private ensureWritableChunk (w: MemChainWriter) : bool =
    if w.Failed <> "" then false
    elif w.TailChunk >= 0 && w.CurPos < w.Endpoint.ChunkSize then true
    else
        let ep = w.Endpoint
        let mutable nextIdx = tryAllocChunkNow ep
        if nextIdx < 0 && w.HeadChunk >= 0 then
            // All owned chunks are currently chained in this message: flush a
            // FlagMore continuation segment so arbitrarily large streams work.
            if not (flushPartial w) then
                false
            else
                match allocChunkBlocking ep with
                | Ok idx ->
                    nextIdx <- idx
                    true
                | Error e ->
                    w.Failed <- e
                    false
        elif nextIdx < 0 then
            match allocChunkBlocking ep with
            | Ok idx ->
                nextIdx <- idx
                true
            | Error e ->
                w.Failed <- e
                false
        else
            true
        |> fun ok ->
            if not ok then false
            else
                let b = ep.Backing
                let dOff = descOff ep nextIdx
                b.WriteI32 (dOff + DescOffNext) -1
                b.WriteI32 (dOff + DescOffOffset) 0
                b.WriteI32 (dOff + DescOffLen) 0
                b.WriteU32 (dOff + DescOffFlags) 0u
                if w.TailChunk >= 0 then
                    finalizeCurrentChunkLen w
                    b.WriteI32 (descOff ep w.TailChunk + DescOffNext) nextIdx
                else
                    w.HeadChunk <- nextIdx
                w.TailChunk <- nextIdx
                w.CurPos <- 0
                true

let writeBytes (w: MemChainWriter) (src: byte[]) (srcOff: int) (count: int) : unit =
    if w.Failed = "" && count > 0 then
        if srcOff < 0 || srcOff > src.Length - count then
            w.Failed <- "writeBytes out of range"
        else
            let ep = w.Endpoint
            let b = ep.Backing
            let mutable off = srcOff
            let mutable rem = count
            while rem > 0 && w.Failed = "" do
                if ensureWritableChunk w then
                    let avail = ep.ChunkSize - w.CurPos
                    let n = if rem < avail then rem else avail
                    b.WriteBytes (chunkDataOff ep w.TailChunk + w.CurPos) src off n
                    w.CurPos <- w.CurPos + n
                    w.SegmentBytes <- w.SegmentBytes + n
                    w.TotalBytes <- w.TotalBytes + n
                    off <- off + n
                    rem <- rem - n

let writeU8 (w: MemChainWriter) (v: byte) : unit =
    let s = w.Endpoint.Scratch
    s.[0] <- v
    writeBytes w s 0 1

let writeI32 (w: MemChainWriter) (v: int) : unit =
    let s = w.Endpoint.Scratch
    s.[0] <- byte (v &&& 0xFF)
    s.[1] <- byte ((v >>> 8) &&& 0xFF)
    s.[2] <- byte ((v >>> 16) &&& 0xFF)
    s.[3] <- byte ((v >>> 24) &&& 0xFF)
    writeBytes w s 0 4

let writeU32 (w: MemChainWriter) (v: uint32) : unit =
    writeI32 w (int v)

let writeI64 (w: MemChainWriter) (v: int64) : unit =
    let s = w.Endpoint.Scratch
    s.[0] <- byte (v &&& 0xFFL)
    s.[1] <- byte ((v >>> 8) &&& 0xFFL)
    s.[2] <- byte ((v >>> 16) &&& 0xFFL)
    s.[3] <- byte ((v >>> 24) &&& 0xFFL)
    s.[4] <- byte ((v >>> 32) &&& 0xFFL)
    s.[5] <- byte ((v >>> 40) &&& 0xFFL)
    s.[6] <- byte ((v >>> 48) &&& 0xFFL)
    s.[7] <- byte ((v >>> 56) &&& 0xFFL)
    writeBytes w s 0 8

let abort (w: MemChainWriter) : unit =
    let ep = w.Endpoint
    let b = ep.Backing
    let mutable cur = w.HeadChunk
    let mutable steps = 0
    while cur >= 0 && cur < ep.ChunkCount && steps < ep.OwnedCount do
        let next = b.ReadI32 (descOff ep cur + DescOffNext)
        b.WriteI32 (descOff ep cur + DescOffNext) -1
        if ep.FreeTop < ep.OwnedCount then
            ep.FreeStack.[ep.FreeTop] <- cur
            ep.FreeTop <- ep.FreeTop + 1
        cur <- next
        steps <- steps + 1
    w.HeadChunk <- -1
    w.TailChunk <- -1
    w.CurPos <- 0
    w.SegmentBytes <- 0
    w.TotalBytes <- 0

let commit (w: MemChainWriter) : Result<int, string> =
    if w.Failed <> "" then
        let err = w.Failed
        abort w
        Error err
    else
        if w.TailChunk >= 0 then
            finalizeCurrentChunkLen w
        match pushSendDescriptor w.Endpoint w.HeadChunk w.SegmentBytes w.Kind 0u with
        | Ok () ->
            let total = w.TotalBytes
            w.HeadChunk <- -1
            w.TailChunk <- -1
            w.CurPos <- 0
            w.SegmentBytes <- 0
            w.TotalBytes <- 0
            Ok total
        | Error e ->
            abort w
            Error e

// ============================================================================
// Zero-copy Buffer-Chain Reader
// ============================================================================

type MemChainReader = {
    Endpoint: MemPipeEndpoint
    Kind: uint32
    mutable SegHeadChunk: int
    mutable CurChunk: int
    mutable CurOffset: int
    mutable CurLen: int
    mutable SegRemaining: int
    mutable HasMore: bool
    mutable Released: bool
    mutable Failed: string
}

let readMessage (ep: MemPipeEndpoint) (timeoutMs: int) : Result<MemChainReader option, string> =
    match popRecvDescriptor ep timeoutMs with
    | Error e -> Error e
    | Ok None -> Ok None
    | Ok (Some (headChunk, totalBytes, kind, flags)) ->
        let b = ep.Backing
        let curOffset, curLen =
            if headChunk >= 0 && headChunk < ep.ChunkCount then
                let dOff = descOff ep headChunk
                b.ReadI32 (dOff + DescOffOffset), b.ReadI32 (dOff + DescOffLen)
            else
                0, 0
        Ok (Some {
            Endpoint = ep
            Kind = kind
            SegHeadChunk = headChunk
            CurChunk = headChunk
            CurOffset = curOffset
            CurLen = curLen
            SegRemaining = totalBytes
            HasMore = (flags &&& FlagMore) <> 0u
            Released = false
            Failed = ""
        })

let private advanceSegment (r: MemChainReader) : bool =
    let ep = r.Endpoint
    if r.SegHeadChunk >= 0 then
        returnChain ep r.SegHeadChunk
        r.SegHeadChunk <- -1
    r.CurChunk <- -1
    r.CurOffset <- 0
    r.CurLen <- 0
    r.SegRemaining <- 0
    if not r.HasMore then
        false
    else
        match popRecvDescriptor ep -1 with
        | Ok (Some (headChunk, totalBytes, _kind, flags)) ->
            r.SegHeadChunk <- headChunk
            r.CurChunk <- headChunk
            r.SegRemaining <- totalBytes
            r.HasMore <- (flags &&& FlagMore) <> 0u
            if headChunk >= 0 && headChunk < ep.ChunkCount then
                let dOff = descOff ep headChunk
                r.CurOffset <- ep.Backing.ReadI32 (dOff + DescOffOffset)
                r.CurLen <- ep.Backing.ReadI32 (dOff + DescOffLen)
            true
        | Ok None ->
            r.HasMore <- false
            r.Failed <- "MemPipe closed mid-message"
            false
        | Error e ->
            r.HasMore <- false
            r.Failed <- e
            false

let private advanceChunk (r: MemChainReader) : bool =
    let ep = r.Endpoint
    if r.CurChunk < 0 then
        advanceSegment r
    else
        let next = ep.Backing.ReadI32 (descOff ep r.CurChunk + DescOffNext)
        if next >= 0 && next < ep.ChunkCount then
            let dOff = descOff ep next
            r.CurChunk <- next
            r.CurOffset <- ep.Backing.ReadI32 (dOff + DescOffOffset)
            r.CurLen <- ep.Backing.ReadI32 (dOff + DescOffLen)
            true
        else
            advanceSegment r

let readBytesInto (r: MemChainReader) (dst: byte[]) (dstOff: int) (count: int) : Result<int, string> =
    if r.Released then Error "MemChainReader already released"
    elif r.Failed <> "" then Error r.Failed
    elif count < 0 || dstOff < 0 || dstOff > dst.Length - count then Error "readBytesInto out of range"
    else
        let ep = r.Endpoint
        let b = ep.Backing
        let mutable got = 0
        let mutable doneLoop = false
        while got < count && not doneLoop && r.Failed = "" do
            if r.CurChunk < 0 || r.CurLen <= 0 || r.SegRemaining <= 0 then
                if not (advanceChunk r) then
                    doneLoop <- true
            else
                let avail = if r.CurLen < r.SegRemaining then r.CurLen else r.SegRemaining
                let need = count - got
                let n = if need < avail then need else avail
                b.ReadBytes (chunkDataOff ep r.CurChunk + r.CurOffset) dst (dstOff + got) n
                r.CurOffset <- r.CurOffset + n
                r.CurLen <- r.CurLen - n
                r.SegRemaining <- r.SegRemaining - n
                got <- got + n
        if r.Failed <> "" then Error r.Failed else Ok got

let readBytesExact (r: MemChainReader) (dst: byte[]) (dstOff: int) (count: int) : Result<unit, string> =
    match readBytesInto r dst dstOff count with
    | Error e -> Error e
    | Ok n when n = count -> Ok ()
    | Ok _ -> Error "MemPipe truncated message"

let readU8 (r: MemChainReader) : Result<byte, string> =
    let s = r.Endpoint.Scratch
    match readBytesExact r s 0 1 with
    | Ok () -> Ok s.[0]
    | Error e -> Error e

let readI32 (r: MemChainReader) : Result<int, string> =
    let s = r.Endpoint.Scratch
    match readBytesExact r s 0 4 with
    | Ok () ->
        Ok ((int s.[0] &&& 0xFF)
            ||| ((int s.[1] &&& 0xFF) <<< 8)
            ||| ((int s.[2] &&& 0xFF) <<< 16)
            ||| ((int s.[3] &&& 0xFF) <<< 24))
    | Error e -> Error e

let readU32 (r: MemChainReader) : Result<uint32, string> =
    match readI32 r with
    | Ok v -> Ok (uint32 v)
    | Error e -> Error e

let readI64 (r: MemChainReader) : Result<int64, string> =
    let s = r.Endpoint.Scratch
    match readBytesExact r s 0 8 with
    | Ok () ->
        let lo =
            uint64 (int s.[0] &&& 0xFF)
            ||| (uint64 (int s.[1] &&& 0xFF) <<< 8)
            ||| (uint64 (int s.[2] &&& 0xFF) <<< 16)
            ||| (uint64 (int s.[3] &&& 0xFF) <<< 24)
        let hi =
            uint64 (int s.[4] &&& 0xFF)
            ||| (uint64 (int s.[5] &&& 0xFF) <<< 8)
            ||| (uint64 (int s.[6] &&& 0xFF) <<< 16)
            ||| (uint64 (int s.[7] &&& 0xFF) <<< 24)
        Ok (int64 (lo ||| (hi <<< 32)))
    | Error e -> Error e

let release (r: MemChainReader) : unit =
    if not r.Released then
        r.Released <- true
        let ep = r.Endpoint
        if r.SegHeadChunk >= 0 then
            returnChain ep r.SegHeadChunk
            r.SegHeadChunk <- -1
        while r.HasMore do
            match popRecvDescriptor ep -1 with
            | Ok (Some (headChunk, _, _, flags)) ->
                if headChunk >= 0 then returnChain ep headChunk
                r.HasMore <- (flags &&& FlagMore) <> 0u
            | _ ->
                r.HasMore <- false
        r.CurChunk <- -1
        r.CurOffset <- 0
        r.CurLen <- 0
        r.SegRemaining <- 0

let toByteArray (r: MemChainReader) : Result<byte[], string> =
    if r.Released then Error "MemChainReader already released"
    elif not r.HasMore then
        let total = r.SegRemaining
        if total < 0 then Error "MemPipe negative message length"
        elif total = 0 then
            release r
            Ok [||]
        else
            let out = Array.zeroCreate<byte> total
            match readBytesExact r out 0 total with
            | Ok () ->
                release r
                Ok out
            | Error e ->
                release r
                Error e
    else
        let chunks = ResizeArray<byte[]>()
        let mutable total = 0
        let mutable err = ""
        let mutable doneLoop = false
        while not doneLoop && err = "" do
            let tmp = Array.zeroCreate<byte> (if r.SegRemaining > 0 then r.SegRemaining else r.Endpoint.ChunkSize)
            match readBytesInto r tmp 0 tmp.Length with
            | Error e -> err <- e
            | Ok 0 -> doneLoop <- true
            | Ok n ->
                if n = tmp.Length then chunks.Add tmp
                else
                    let trimmed = Array.zeroCreate<byte> n
                    Array.blit tmp 0 trimmed 0 n
                    chunks.Add trimmed
                total <- total + n
        release r
        if err <> "" then Error err
        else
            let out = Array.zeroCreate<byte> total
            let mutable off = 0
            for i = 0 to chunks.Count - 1 do
                let c = chunks.[i]
                Array.blit c 0 out off c.Length
                off <- off + c.Length
            Ok out

let writeMessageBytes (ep: MemPipeEndpoint) (kind: uint32) (data: byte[]) : Result<int, string> =
    let w = beginWrite ep kind
    writeBytes w data 0 data.Length
    commit w

let readMessageBytes (ep: MemPipeEndpoint) (timeoutMs: int) : Result<(uint32 * byte[]) option, string> =
    match readMessage ep timeoutMs with
    | Error e -> Error e
    | Ok None -> Ok None
    | Ok (Some r) ->
        let kind = r.Kind
        match toByteArray r with
        | Ok bytes -> Ok (Some (kind, bytes))
        | Error e -> Error e
