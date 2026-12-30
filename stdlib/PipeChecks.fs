/// Freestanding native (`rbtc --run` / `rbtc --kernel`) & `.NET 10` verification suite
/// for `Rbt.Pipe` (`stdlib/Pipe.fs`). Zero BCL dependencies, zero external file paths.
module Rbt.Pipe.Checks

open Rbt.Pipe

// =============================================================================
// Freestanding Assertion & Metrics Tracker (Works under both rbtc --run & .NET)
// =============================================================================

type CheckState =
    { mutable Passed: int
      mutable Failed: int
      mutable FirstFailCode: int
      mutable TotalBytesCopied: int64
      mutable TotalActiveLeases: int64
      mutable TotalSensitiveBytesZeroed: int64
      mutable TotalZeroCopyBytes: int64
      mutable TotalInPlaceTransforms: int64
      mutable TotalFanOutShares: int64
      mutable TotalBackpressureStalls: int64
      mutable BatchDoorbells: int64
      mutable AllSensitiveWiped: bool }

let createState () : CheckState =
    { Passed = 0
      Failed = 0
      FirstFailCode = 0
      TotalBytesCopied = 0L
      TotalActiveLeases = 0L
      TotalSensitiveBytesZeroed = 0L
      TotalZeroCopyBytes = 0L
      TotalInPlaceTransforms = 0L
      TotalFanOutShares = 0L
      TotalBackpressureStalls = 0L
      BatchDoorbells = 0L
      AllSensitiveWiped = true }

let inline private check (st: CheckState) (code: int) (cond: bool) : unit =
    if cond then
        st.Passed <- st.Passed + 1
    else
        st.Failed <- st.Failed + 1
        if st.FirstFailCode = 0 then st.FirstFailCode <- code

let private recordTelemetry (st: CheckState) (t: TelemetrySnapshot) : unit =
    st.TotalBytesCopied <- st.TotalBytesCopied + t.BytesCopied
    st.TotalActiveLeases <- st.TotalActiveLeases + t.ActiveLeases
    st.TotalSensitiveBytesZeroed <- st.TotalSensitiveBytesZeroed + t.SensitiveBytesZeroed
    st.TotalZeroCopyBytes <- st.TotalZeroCopyBytes + t.BytesMovedZeroCopy
    st.TotalInPlaceTransforms <- st.TotalInPlaceTransforms + t.InPlaceTransforms
    st.TotalFanOutShares <- st.TotalFanOutShares + t.FanOutShares
    st.TotalBackpressureStalls <- st.TotalBackpressureStalls + t.BackpressureStalls

let private allZero (buf: byte[]) : bool =
    let mutable ok = true
    let mutable i = 0
    while ok && i < buf.Length do
        if buf.[i] <> 0uy then ok <- false
        i <- i + 1
    ok

let private fnv1a64 (data: byte[]) (off: int) (len: int) : uint64 =
    let mutable h = 14695981039346656037UL
    for i = 0 to len - 1 do
        h <- h ^^^ uint64 data.[off + i]
        h <- h * 1099511628211UL
    h

let private asciiBytes (s: string) : byte[] =
    let out = Array.zeroCreate<byte> s.Length
    for i = 0 to s.Length - 1 do
        out.[i] <- byte s.[i]
    out

let private concatBytes (parts: byte[][]) : byte[] =
    let mutable total = 0
    for i = 0 to parts.Length - 1 do
        total <- total + parts.[i].Length
    let out = Array.zeroCreate<byte> total
    let mutable pos = 0
    for i = 0 to parts.Length - 1 do
        let p = parts.[i]
        PipeEdge.copyBytes p 0 out pos p.Length
        pos <- pos + p.Length
    out

// =============================================================================
// 1. Self-Contained Framed Media Container (Video + Audio) for Demux->Decode->GPU
// =============================================================================
// Packet header (12 bytes):
//   [0..3]  uint32 BE magic = 0x52425450 ("RBTP")
//   [4]     trackKind: 1 = Video, 2 = Audio
//   [5]     flags: bit0 = Keyframe
//   [6..7]  uint16 LE width (pixels, or 0 for audio)
//   [8..11] uint32 BE payloadLen
// Followed immediately by `payloadLen` compressed bitstream bytes.

type MediaPacket =
    { IsVideo: bool
      IsKeyframe: bool
      Width: int
      Height: int
      Pts: int64
      Payload: Chunk }

type VfsFileCap =
    { FileId: int64
      Data: byte[]
      mutable OpenCount: int
      mutable ClosedCount: int }

type VideoHwCap =
    { DeviceId: int
      mutable NextBo: int64
      mutable DecodedFrames: int
      mutable LiveBoCount: int
      mutable ReleasedBoCount: int }

type CompositCap =
    { SurfaceId: int64
      BackpressureEveryN: int
      mutable PresentedFrames: int
      mutable KeyframesPresented: int
      mutable TotalVramBytes: int64 }

type LegacyCpuCap =
    { mutable FramesRead: int }

let private buildFramedMedia (videoCount: int) (audioCount: int) : byte[] =
    let totalPkts = videoCount + audioCount
    let payloadLen = 24
    let recSize = 12 + payloadLen
    let buf = Array.zeroCreate<byte> (totalPkts * recSize)
    let mutable off = 0
    let mutable vIdx = 0
    let mutable aIdx = 0
    for i = 0 to totalPkts - 1 do
        let isVideo = (vIdx < videoCount) && (aIdx >= audioCount || (i % 2 = 0))
        let isKf = isVideo && (vIdx % 5 = 0)
        // Magic "RBTP"
        buf.[off + 0] <- 0x52uy
        buf.[off + 1] <- 0x42uy
        buf.[off + 2] <- 0x54uy
        buf.[off + 3] <- 0x50uy
        buf.[off + 4] <- if isVideo then 1uy else 2uy
        buf.[off + 5] <- if isKf then 1uy else 0uy
        let w = if isVideo then 1920 else 0
        buf.[off + 6] <- byte (w &&& 0xFF)
        buf.[off + 7] <- byte ((w >>> 8) &&& 0xFF)
        buf.[off + 8] <- 0uy
        buf.[off + 9] <- 0uy
        buf.[off + 10] <- 0uy
        buf.[off + 11] <- byte payloadLen
        for k = 0 to payloadLen - 1 do
            buf.[off + 12 + k] <- byte ((i * 13 + k * 7 + (if isKf then 0x65 else 0x41)) &&& 0xFF)
        if isVideo then vIdx <- vIdx + 1 else aIdx <- aIdx + 1
        off <- off + recSize
    buf

let private vfsSource (pid: int) (fileCap: VfsFileCap) : Source<Chunk> =
    Pipe.source "VfsSource" (EdgeCaps.sharedMem pid) (fun ctx ->
        let mutable emitted = false
        { Next =
            fun () ->
                if emitted then End
                else
                    emitted <- true
                    fileCap.OpenCount <- fileCap.OpenCount + 1
                    let phys = 0x40000000L + fileCap.FileId * 0x10000L
                    let chunk =
                        EdgeContext.acquireSharedMem
                            fileCap.FileId phys fileCap.Data 0 fileCap.Data.Length 0 fileCap.Data.Length
                            (fun () -> fileCap.ClosedCount <- fileCap.ClosedCount + 1)
                            ctx
                    Item (Envelope.ofChunk chunk)
          Close = fun () -> () })

let private demuxStage (pid: int) : Stage<Chunk, MediaPacket> =
    let caps = EdgeCaps.sharedMem pid
    Pipe.stage "MediaDemuxStage" caps caps SlotHint.empty (fun ctx ->
        let mutable activeFile : Chunk option = None
        let mutable cursor = 0
        let mutable ptsSeq = 0L
        let mutable closed = false

        let releaseFile () =
            match activeFile with
            | Some fc ->
                PipeEdge.releaseChunk fc
                activeFile <- None
            | None -> ()

        { PushInput =
            fun inEnv ->
                if closed then
                    EdgeContext.releaseEnvelope inEnv ctx
                    End
                elif activeFile.IsSome then
                    Yield
                else
                    activeFile <- Some (Envelope.value inEnv)
                    cursor <- 0
                    Item ()
          PullOutput =
            fun () ->
                if closed then End
                else
                    match activeFile with
                    | None -> End
                    | Some fc ->
                        let totalLen = Chunk.length fc
                        if cursor >= totalLen then
                            releaseFile ()
                            End
                        elif cursor + 12 > totalLen then
                            releaseFile ()
                            Fail Truncated
                        else
                            match Chunk.readU32BE cursor fc with
                            | Error e -> releaseFile (); Fail e
                            | Ok magic when magic <> 0x52425450u ->
                                releaseFile ()
                                Fail (InvalidData "bad packet magic")
                            | Ok _ ->
                                match Chunk.readU8 (cursor + 4) fc,
                                      Chunk.readU8 (cursor + 5) fc,
                                      Chunk.readU16LE (cursor + 6) fc,
                                      Chunk.readU32BE (cursor + 8) fc with
                                | Ok kind, Ok flags, Ok w, Ok pLenU ->
                                    let pLen = int pLenU
                                    let pOff = cursor + 12
                                    if pOff + pLen > totalLen then
                                        releaseFile ()
                                        Fail Truncated
                                    else
                                        match Chunk.slice pOff pLen fc with
                                        | Error e -> releaseFile (); Fail e
                                        | Ok sub ->
                                            match PipeEdge.retainChunk sub with
                                            | Error e -> releaseFile (); Fail e
                                            | Ok retained ->
                                                cursor <- pOff + pLen
                                                let pts = ptsSeq * 16667L
                                                ptsSeq <- ptsSeq + 1L
                                                let pkt =
                                                    { IsVideo = (kind = 1uy)
                                                      IsKeyframe = ((flags &&& 1uy) <> 0uy)
                                                      Width = int w
                                                      Height = if kind = 1uy then 1080 else 0
                                                      Pts = pts
                                                      Payload = retained }
                                                Item (Envelope.ofOwned pkt (Chunk.leaseId retained) (int64 pLen) SharedMemLease)
                                | _ ->
                                    releaseFile ()
                                    Fail Truncated
          FinishInput = fun () -> ()
          Close =
            fun () ->
                if not closed then
                    closed <- true
                    releaseFile () })

let private video1DecodeStage (pid: int) (gpuDev: int) (hw: VideoHwCap) : Stage<MediaPacket, FrameToken> =
    let nv12 = 0x3231564Eu
    Pipe.stage "Video1Stage.decode" (EdgeCaps.sharedMem pid) (EdgeCaps.gpuVram gpuDev) SlotHint.empty (fun ctx ->
        let mutable hasOut = false
        let mutable outEnv = Unchecked.defaultof<Envelope<FrameToken>>
        let mutable closed = false

        { PushInput =
            fun inEnv ->
                if closed then
                    EdgeContext.releaseEnvelope inEnv ctx
                    End
                elif hasOut then
                    Yield
                else
                    let pkt = Envelope.value inEnv
                    if not pkt.IsVideo then
                        EdgeContext.releaseEnvelope inEnv ctx
                        Item ()
                    else
                        match Chunk.readU8 0 pkt.Payload with
                        | Error e ->
                            EdgeContext.releaseEnvelope inEnv ctx
                            Fail e
                        | Ok _ ->
                            let w = if pkt.Width > 0 then pkt.Width else 1920
                            let h = if pkt.Height > 0 then pkt.Height else 1080
                            let vramBytes = (w * h * 3) / 2
                            let bo = hw.NextBo
                            hw.NextBo <- bo + 1L
                            hw.DecodedFrames <- hw.DecodedFrames + 1
                            hw.LiveBoCount <- hw.LiveBoCount + 1
                            let frame =
                                EdgeContext.acquireGpuFrame
                                    bo w h w nv12 vramBytes pkt.Pts pkt.Pts pkt.IsKeyframe
                                    (fun () ->
                                        hw.LiveBoCount <- hw.LiveBoCount - 1
                                        hw.ReleasedBoCount <- hw.ReleasedBoCount + 1)
                                    ctx
                            EdgeContext.releaseEnvelope inEnv ctx
                            outEnv <- Envelope.ofFrame frame
                            hasOut <- true
                            Item ()
          PullOutput =
            fun () ->
                if hasOut then
                    let v = outEnv
                    hasOut <- false
                    outEnv <- Unchecked.defaultof<Envelope<FrameToken>>
                    Item v
                else End
          FinishInput = fun () -> ()
          Close =
            fun () ->
                if not closed then
                    closed <- true
                    if hasOut then
                        EdgeContext.releaseEnvelope outEnv ctx
                        hasOut <- false
                        outEnv <- Unchecked.defaultof<Envelope<FrameToken>> })

let private compositSink (gpuDev: int) (surf: CompositCap) : Sink<FrameToken> =
    Pipe.sink "CompositSink.present" (EdgeCaps.gpuVram gpuDev) SlotHint.empty (fun ctx ->
        let mutable activeScanout : FrameToken option = None
        let mutable pushCalls = 0
        let mutable stalledThisItem = false
        let mutable closed = false

        let releaseScanout () =
            match activeScanout with
            | Some f ->
                PipeEdge.releaseFrame f
                activeScanout <- None
            | None -> ()

        { Reserve = fun _ -> NoSlot
          Push =
            fun env ->
                if closed then
                    EdgeContext.releaseEnvelope env ctx
                    End
                else
                    let shouldStall =
                        surf.BackpressureEveryN > 0
                        && ((pushCalls + 1) % surf.BackpressureEveryN = 0)
                        && not stalledThisItem
                    if shouldStall then
                        stalledThisItem <- true
                        Yield
                    else
                        stalledThisItem <- false
                        pushCalls <- pushCalls + 1
                        let frame = Envelope.value env
                        match PipeEdge.tryFrameBoHandle frame with
                        | Error e ->
                            EdgeContext.releaseEnvelope env ctx
                            Fail e
                        | Ok _bo ->
                            match PipeEdge.retainFrame frame with
                            | Error e ->
                                EdgeContext.releaseEnvelope env ctx
                                Fail e
                            | Ok retained ->
                                releaseScanout ()
                                activeScanout <- Some retained
                                surf.PresentedFrames <- surf.PresentedFrames + 1
                                if FrameToken.isKeyframe frame then
                                    surf.KeyframesPresented <- surf.KeyframesPresented + 1
                                surf.TotalVramBytes <- surf.TotalVramBytes + int64 (FrameToken.vramBytes frame)
                                EdgeContext.releaseEnvelope env ctx
                                Item ()
          Flush = fun () -> Ok ()
          Close =
            fun () ->
                if not closed then
                    closed <- true
                    releaseScanout () })

let private legacyCpuSink (pid: int) (target: LegacyCpuCap) : Sink<FrameToken> =
    Pipe.sink "LegacyCpuSink.readback" (EdgeCaps.inProcessOnly pid) SlotHint.empty (fun ctx ->
        { Reserve = fun _ -> NoSlot
          Push =
            fun env ->
                target.FramesRead <- target.FramesRead + 1
                EdgeContext.releaseEnvelope env ctx
                Item ()
          Flush = fun () -> Ok ()
          Close = fun () -> () })

// =============================================================================
// 2. TLS In-Place + NIC DMA + HTTP/1.1 + CAS Scatter Pipeline
// =============================================================================

type TlsKey =
    { KeyBytes: byte[]
      IvSeed: uint32 }

type NicRingCap =
    { RingId: int64
      Packets: byte[][]
      mutable ObservedHeadroom: int
      mutable ObservedTailroom: int
      mutable ObservedAlign: int
      mutable ObservedSensitive: bool
      mutable Allocated: int
      mutable Returned: int
      AllocatedBufs: byte[][] }

type CasCap =
    { mutable Digest: uint64
      mutable TotalBytes: int64
      mutable ChunkCount: int
      mutable Pinned: int
      mutable Released: int }

let inline private tlsStreamByte (key: TlsKey) (seqNo: int) (idx: int) : byte =
    let k = key.KeyBytes.[(idx + seqNo * 7) % key.KeyBytes.Length]
    let mix = (uint32 k) ^^^ (key.IvSeed + uint32 (seqNo * 131 + idx * 17))
    byte ((mix ^^^ (mix >>> 8)) &&& 0xFFu)

let private encryptTlsRecord (key: TlsKey) (seqNo: int) (plain: byte[]) : byte[] =
    let out = Array.zeroCreate<byte> (5 + plain.Length + 16)
    out.[0] <- 0x17uy
    out.[1] <- 0x03uy
    out.[2] <- 0x03uy
    let rlen = plain.Length + 16
    out.[3] <- byte ((rlen >>> 8) &&& 0xFF)
    out.[4] <- byte (rlen &&& 0xFF)
    let mutable acc = 0x5Au
    for i = 0 to plain.Length - 1 do
        let ct = plain.[i] ^^^ tlsStreamByte key seqNo i
        out.[5 + i] <- ct
        acc <- (acc * 33u) ^^^ uint32 ct
    for t = 0 to 15 do
        out.[5 + plain.Length + t] <- byte ((acc + uint32 (t * 29)) &&& 0xFFu)
    out

let private nicDmaSource (dmaDev: int) (ring: NicRingCap) : Source<Chunk> =
    Pipe.source "NicDmaSource" (EdgeCaps.dmaRing dmaDev) (fun ctx ->
        let hint = EdgeContext.hint ctx
        ring.ObservedHeadroom <- hint.Headroom
        ring.ObservedTailroom <- hint.Tailroom
        ring.ObservedAlign <- hint.Align
        ring.ObservedSensitive <- hint.Sensitive
        let mutable idx = 0
        { Next =
            fun () ->
                if idx >= ring.Packets.Length then End
                else
                    let descIdx = idx
                    let raw = ring.Packets.[idx]
                    idx <- idx + 1
                    let total = hint.Headroom + raw.Length + hint.Tailroom
                    let align = if hint.Align <= 1 then 1 else hint.Align
                    let aligned = ((total + align - 1) / align) * align
                    let dmaBuf = Array.zeroCreate<byte> aligned
                    PipeEdge.copyBytes raw 0 dmaBuf hint.Headroom raw.Length
                    ring.AllocatedBufs.[descIdx] <- dmaBuf
                    ring.Allocated <- ring.Allocated + 1
                    let dmaAddr = 0x80000000L + int64 descIdx * int64 aligned
                    let chunk =
                        EdgeContext.acquireDma
                            ring.RingId descIdx dmaAddr dmaBuf 0 aligned hint.Headroom raw.Length
                            (fun () -> ring.Returned <- ring.Returned + 1)
                            ctx
                    Item (Envelope.ofChunk chunk)
          Close = fun () -> () })

let private tlsDecryptStage (dmaDev: int) (key: TlsKey) : Stage<Chunk, Chunk> =
    let caps = EdgeCaps.dmaRing dmaDev
    let hint : SlotHint =
        { MinBytes = 0
          Headroom = 128
          Tailroom = 16
          Align = 4096
          Sensitive = true }
    Pipe.passThrough "TlsStage.decryptInPlace" caps caps hint (fun _ctx ->
        let mutable seqNo = 0
        { Transform =
            fun inEnv ->
                let c = Envelope.value inEnv
                if Chunk.length c < 21 then Fail Truncated
                else
                    match Chunk.readU8 0 c with
                    | Error e -> Fail e
                    | Ok t when t <> 0x17uy -> Fail (InvalidData "not TLS app data")
                    | Ok _ ->
                        let payLen = Chunk.length c - 21
                        match Chunk.slice 5 payLen c with
                        | Error e -> Fail e
                        | Ok sub ->
                            let s = seqNo
                            seqNo <- seqNo + 1
                            match Chunk.markSensitive sub with
                            | Error e -> Fail e
                            | Ok sens ->
                                match Chunk.transformInPlace (fun i b -> b ^^^ tlsStreamByte key s i) sens with
                                | Error e -> Fail e
                                | Ok plain ->
                                    Item (Envelope.withValue plain (int64 (Chunk.length plain)) inEnv)
          Close = fun () -> () })

let private httpBodyStage (dmaDev: int) : Stage<Chunk, Chunk> =
    let caps = EdgeCaps.dmaRing dmaDev
    Pipe.passThrough "Http1Stage.body" caps caps SlotHint.empty (fun _ctx ->
        let mutable hdrDone = false
        { Transform =
            fun inEnv ->
                let c = Envelope.value inEnv
                if hdrDone then Item inEnv
                else
                    let idx = Chunk.indexOfAscii 0 "\r\n\r\n" c
                    if idx < 0 then Fail (InvalidData "no http header end")
                    else
                        hdrDone <- true
                        let start = idx + 4
                        if start >= Chunk.length c then End
                        else
                            match Chunk.sliceFrom start c with
                            | Error e -> Fail e
                            | Ok body -> Item (Envelope.withValue body (int64 (Chunk.length body)) inEnv)
          Close = fun () -> () })

let private casScatterSink (dmaDev: int) (cas: CasCap) : Sink<Chunk> =
    let hint : SlotHint = { MinBytes = 0; Headroom = 0; Tailroom = 0; Align = 4096; Sensitive = false }
    Pipe.sink "CasSink.scatter" (EdgeCaps.dmaRing dmaDev) hint (fun ctx ->
        let mutable vec = ChunkVec.empty
        let mutable closed = false
        let releaseAll () =
            for i = 0 to ChunkVec.count vec - 1 do
                PipeEdge.releaseChunk (ChunkVec.get i vec)
                cas.Released <- cas.Released + 1
            vec <- ChunkVec.empty
        { Reserve = fun _ -> NoSlot
          Push =
            fun env ->
                if closed then
                    EdgeContext.releaseEnvelope env ctx
                    End
                else
                    let c = Envelope.value env
                    match PipeEdge.retainChunk c with
                    | Error e ->
                        EdgeContext.releaseEnvelope env ctx
                        Fail e
                    | Ok pinned ->
                        vec <- ChunkVec.append pinned vec
                        cas.Pinned <- cas.Pinned + 1
                        EdgeContext.releaseEnvelope env ctx
                        Item ()
          Flush =
            fun () ->
                let mutable h = 14695981039346656037UL
                let mutable total = 0L
                let mutable err : PipeError option = None
                let count = ChunkVec.count vec
                let mutable i = 0
                while err.IsNone && i < count do
                    match PipeEdge.tryChunkSpan (ChunkVec.get i vec) with
                    | Error e -> err <- Some e
                    | Ok (data, off, len) ->
                        for k = 0 to len - 1 do
                            h <- h ^^^ uint64 data.[off + k]
                            h <- h * 1099511628211UL
                        total <- total + int64 len
                    i <- i + 1
                releaseAll ()
                match err with
                | Some e -> Error e
                | None ->
                    cas.Digest <- h
                    cas.TotalBytes <- total
                    cas.ChunkCount <- count
                    Ok ()
          Close =
            fun () ->
                if not closed then
                    closed <- true
                    releaseAll () })

// =============================================================================
// 3. Fault, Throttle & Capability Revocation Stages
// =============================================================================

let private failAfterStage<'T> (afterN: int) (err: PipeError) (caps: EdgeCaps) : Stage<'T, 'T> =
    Pipe.passThrough "FaultGate.failAfter" caps caps SlotHint.empty (fun _ctx ->
        let mutable n = 0
        { Transform =
            fun env ->
                n <- n + 1
                if n >= afterN then Fail err else Item env
          Close = fun () -> () })

let private revokeAfterStage<'T> (afterN: int) (reason: string) (caps: EdgeCaps) : Stage<'T, 'T> =
    Pipe.passThrough "LaunchRoot.guard" caps caps SlotHint.empty (fun _ctx ->
        let mutable n = 0
        { Transform =
            fun env ->
                n <- n + 1
                if n >= afterN then Revoked reason else Item env
          Close = fun () -> () })

let private throttleStage<'T> (stallsPerItem: int) (caps: EdgeCaps) : Stage<'T, 'T> =
    Pipe.passThrough "Throttle" caps caps SlotHint.empty (fun _ctx ->
        let mutable s = 0
        { Transform =
            fun env ->
                if s < stallsPerItem then
                    s <- s + 1
                    Yield
                else
                    s <- 0
                    Item env
          Close = fun () -> () })

// =============================================================================
// 4. Individual Test Groups
// =============================================================================

/// Group 1: Generation-checked LeaseId (UAF + double-release), Headroom/Tailroom,
/// WriteSlot, ChunkVec, and Sensitive zero-on-release.
let private testCoreLeaseAndGeometry (st: CheckState) : unit =
    let secret = asciiBytes "TOP_SECRET_TLS_KEY_MATERIAL_1234"
    let rawBuf1 = Array.zeroCreate<byte> 512
    PipeEdge.copyBytes secret 0 rawBuf1 64 secret.Length
    let rawBuf2 = Array.zeroCreate<byte> 512
    rawBuf2.[64] <- 0x77uy

    let mutable observedStaleRejected = false
    let mutable observedDoubleReleaseFalse = false
    let mutable observedRecycledOk = false
    let mutable observedHeadroomOk = false
    let mutable observedVecLen = 0
    let mutable releaseCallbacks1 = 0
    let mutable releaseCallbacks2 = 0

    let hint : SlotHint = { MinBytes = 32; Headroom = 64; Tailroom = 16; Align = 256; Sensitive = true }

    let testSink =
        Pipe.sink "CoreTestSink" (EdgeCaps.inProcess 1) hint (fun ctx ->
            { Reserve = fun _ -> NoSlot
              Push =
                fun env ->
                    let c1 = Envelope.value env
                    // Headroom prepend + tailroom append with 0 bytes copied!
                    let hdr = [| 0xDEuy; 0xADuy; 0xBEuy; 0xEFuy |]
                    let tag = [| 0xCAuy; 0xFEuy; 0xBAuy; 0xBEuy |]
                    let framedOk =
                        match Chunk.prependInHeadroom hdr 0 4 c1 with
                        | Ok h1 ->
                            match Chunk.appendInTailroom tag 0 4 h1 with
                            | Ok h2 ->
                                match Chunk.readU32BE 0 h2, Chunk.readU32BE (secret.Length + 4) h2 with
                                | Ok 0xDEADBEEFu, Ok 0xCAFEBABEu -> Chunk.length h2 = secret.Length + 8
                                | _ -> false
                            | Error _ -> false
                        | Error _ -> false
                    observedHeadroomOk <- framedOk

                    // Release c1 once -> valid (true), wipes rawBuf1; second release -> false (no-op)!
                    let r1 = PipeEdge.tryReleaseChunk c1
                    let r2 = PipeEdge.tryReleaseChunk c1
                    observedDoubleReleaseFalse <- r1 && (not r2)

                    // Recycle slot 0 with a fresh lease c2 (generation increments!)
                    let c2 = EdgeContext.acquireInProcess rawBuf2 64 32 (fun () -> releaseCallbacks2 <- releaseCallbacks2 + 1) ctx
                    let staleLive = Chunk.isLive c1
                    let staleReadOk = match Chunk.readU8 0 c1 with Error UseAfterRelease -> true | _ -> false
                    let staleSliceOk = match Chunk.slice 0 4 c1 with Error UseAfterRelease -> true | _ -> false
                    let staleSame = Chunk.sameBacking c1 c2
                    let staleRel = PipeEdge.tryReleaseChunk c1
                    observedStaleRejected <-
                        (not staleLive)
                        && staleReadOk
                        && staleSliceOk
                        && (not staleSame)
                        && (not staleRel)
                        && (Chunk.isLive c2)

                    observedRecycledOk <- (Chunk.readU8 0 c2 = Ok 0x77uy)

                    // Exercise WriteSlot + ChunkVec
                    let ws = EdgeContext.reserveWriteSlot 32 1L 0 0L (fun () -> ()) ctx
                    let _ = WriteSlot.writeU32BE 0 0x11223344u ws
                    match WriteSlot.seal 4 ws with
                    | Ok sc ->
                        let v = ChunkVec.ofTwo c2 sc
                        observedVecLen <- ChunkVec.totalLength v
                        PipeEdge.releaseChunk sc
                    | Error _ ->
                        WriteSlot.abort ws
                    PipeEdge.releaseChunk c2
                    Item ()
              Flush = fun () -> Ok ()
              Close = fun () -> () })

    let src =
        Pipe.source "CoreTestSrc" (EdgeCaps.inProcess 1) (fun ctx ->
            let mutable sent = false
            { Next =
                fun () ->
                    if sent then End
                    else
                        sent <- true
                        let c = EdgeContext.acquireInProcess rawBuf1 64 secret.Length (fun () -> releaseCallbacks1 <- releaseCallbacks1 + 1) ctx
                        Item (Envelope.ofChunk c)
              Close = fun () -> () })

    match src |> Pipe.toSink testSink |> Pipe.run with
    | Error _ -> check st 100 false
    | Ok rep ->
        recordTelemetry st rep.Telemetry
        let wiped = allZero rawBuf1 && allZero rawBuf2
        if not wiped then st.AllSensitiveWiped <- false
        check st 101 observedHeadroomOk
        check st 102 observedDoubleReleaseFalse
        check st 103 observedStaleRejected
        check st 104 observedRecycledOk
        check st 105 (observedVecLen = 36)
        check st 106 wiped
        check st 107 (releaseCallbacks1 = 1 && releaseCallbacks2 = 1)
        check st 108 (rep.Telemetry.BytesCopied = 0L)
        check st 109 (rep.Telemetry.ActiveLeases = 0L)
        check st 110 (rep.Telemetry.LeasesAcquired = rep.Telemetry.LeasesReleased)

/// Group 2: Video Demux -> Decode -> GPU Scanout + Fail-Closed CPU Readback Rejection.
let private testVideoAndFailClosed (st: CheckState) : unit =
    let mediaBytes = buildFramedMedia 20 12
    let vfs = { FileId = 101L; Data = mediaBytes; OpenCount = 0; ClosedCount = 0 }
    let hw = { DeviceId = 0; NextBo = 0xB0000000L; DecodedFrames = 0; LiveBoCount = 0; ReleasedBoCount = 0 }
    let surf = { SurfaceId = 201L; BackpressureEveryN = 4; PresentedFrames = 0; KeyframesPresented = 0; TotalVramBytes = 0L }

    let pipe =
        vfsSource 10 vfs
        |> Pipe.through (demuxStage 20)
        |> Pipe.through (video1DecodeStage 20 1 hw)
        |> Pipe.toSink (compositSink 1 surf)

    match Pipe.compile CompilePolicy.strictZeroCopy pipe with
    | Error _ -> check st 200 false
    | Ok (compiled, plan) ->
        check st 201 plan.ZeroCopy
        check st 202 (not plan.HasCpuReadback)
        check st 203 (plan.BounceCopyCount = 0)
        check st 204 (plan.Hops.Length = 3)
        check st 205 (plan.Hops.[0].Transport = HopSharedMemLease)
        check st 206 (plan.Hops.[1].Transport = HopSharedMemLease)
        check st 207 (plan.Hops.[2].Transport = HopGpuHandle)

        match Pipe.runCompiled compiled with
        | Error _ -> check st 208 false
        | Ok rep ->
            recordTelemetry st rep.Telemetry
            check st 209 (hw.DecodedFrames = 20)
            check st 210 (surf.PresentedFrames = 20)
            check st 211 (surf.KeyframesPresented = 4)
            check st 212 (surf.TotalVramBytes = 20L * 3110400L)
            check st 213 (hw.LiveBoCount = 0 && hw.ReleasedBoCount = 20)
            check st 214 (vfs.OpenCount = 1 && vfs.ClosedCount = 1)
            check st 215 (rep.Telemetry.BytesCopied = 0L)
            check st 216 (rep.Telemetry.ActiveLeases = 0L)
            check st 217 (rep.Telemetry.BackpressureStalls = 5L)

    // Fail-closed GPU -> CPU readback MUST fail BEFORE frame 0!
    let badVfs = { FileId = 102L; Data = mediaBytes; OpenCount = 0; ClosedCount = 0 }
    let badHw = { DeviceId = 1; NextBo = 0xB1000000L; DecodedFrames = 0; LiveBoCount = 0; ReleasedBoCount = 0 }
    let badCpu = { FramesRead = 0 }
    let illegalPipe =
        vfsSource 10 badVfs
        |> Pipe.through (demuxStage 20)
        |> Pipe.through (video1DecodeStage 20 1 badHw)
        |> Pipe.toSink (legacyCpuSink 99 badCpu)

    let badPlan = Pipe.plan illegalPipe
    check st 218 badPlan.HasCpuReadback
    check st 219 (badPlan.BounceCopyCount = 1)
    let policyNoReadback = { RequireZeroCopy = false; AllowCpuReadback = false }
    match Pipe.compile policyNoReadback illegalPipe with
    | Error (CpuReadbackDisallowed _) -> check st 220 true
    | _ -> check st 220 false
    match Pipe.compile CompilePolicy.strictZeroCopy illegalPipe with
    | Error (CpuReadbackDisallowed _) -> check st 221 true
    | _ -> check st 221 false
    check st 222 (badVfs.OpenCount = 0 && badHw.DecodedFrames = 0 && badCpu.FramesRead = 0)

/// Group 3: NIC DMA -> TLS In-Place Decrypt -> HTTP/1.1 -> CAS + Mid-Stream Fault/Cancel Sensitive Wipe.
let private testTlsDmaAndSensitiveWipe (st: CheckState) : unit =
    let key : TlsKey =
        { KeyBytes = [| 0x42uy; 0x99uy; 0xF1uy; 0x07uy; 0xC3uy; 0x55uy; 0x8Auy; 0x1Duy |]
          IvSeed = 0x9E3779B9u }
    let hdr = asciiBytes "HTTP/1.1 200 OK\r\nAuthorization: Bearer SECRET_KEY\r\n\r\n"
    let b0 = asciiBytes "RBT_PIPE_ZERO_COPY_BODY_0_"
    let b1 = asciiBytes "TLS_IN_PLACE_DMA_CHUNK_1_PAYLOAD_DATA_"
    let b2 = asciiBytes "FINAL_CAS_SCATTER_CHUNK_2!"
    let expectedBody = concatBytes [| b0; b1; b2 |]
    let expectedDigest = fnv1a64 expectedBody 0 expectedBody.Length

    let packets =
        [| encryptTlsRecord key 0 (concatBytes [| hdr; b0 |])
           encryptTlsRecord key 1 b1
           encryptTlsRecord key 2 b2 |]

    let mkRing () =
        { RingId = 301L
          Packets = packets
          ObservedHeadroom = 0
          ObservedTailroom = 0
          ObservedAlign = 0
          ObservedSensitive = false
          Allocated = 0
          Returned = 0
          AllocatedBufs = Array.zeroCreate<byte[]> packets.Length }

    // 3a: Normal completion
    let ring = mkRing ()
    let cas = { Digest = 0UL; TotalBytes = 0L; ChunkCount = 0; Pinned = 0; Released = 0 }
    let pipe =
        nicDmaSource 2 ring
        |> Pipe.through (tlsDecryptStage 2 key)
        |> Pipe.through (httpBodyStage 2)
        |> Pipe.toSink (casScatterSink 2 cas)

    match Pipe.compile CompilePolicy.strictZeroCopy pipe with
    | Error _ -> check st 300 false
    | Ok (compiled, plan) ->
        check st 301 plan.ZeroCopy
        check st 302 (plan.EffectiveHint.Headroom = 128 && plan.EffectiveHint.Tailroom = 16 && plan.EffectiveHint.Align = 4096 && plan.EffectiveHint.Sensitive)
        check st 303 (plan.Hops.Length = 3 && plan.Hops.[0].Transport = HopDmaDesc && plan.Hops.[1].Transport = HopDmaDesc && plan.Hops.[2].Transport = HopDmaDesc)
        match Pipe.runCompiled compiled with
        | Error _ -> check st 304 false
        | Ok rep ->
            recordTelemetry st rep.Telemetry
            let mutable allWiped = (ring.Allocated = 3)
            for i = 0 to ring.Allocated - 1 do
                if not (allZero ring.AllocatedBufs.[i]) then allWiped <- false
            if not allWiped then st.AllSensitiveWiped <- false
            check st 305 (ring.ObservedHeadroom = 128 && ring.ObservedTailroom = 16 && ring.ObservedAlign = 4096 && ring.ObservedSensitive)
            check st 306 (cas.ChunkCount = 3 && cas.TotalBytes = int64 expectedBody.Length && cas.Digest = expectedDigest)
            check st 307 (rep.Telemetry.InPlaceTransforms = 3L)
            check st 308 (rep.Telemetry.BytesCopied = 0L && rep.Telemetry.ActiveLeases = 0L)
            check st 309 (ring.Allocated = ring.Returned && cas.Pinned = cas.Released)
            check st 310 (allWiped && rep.Telemetry.SensitiveBytesZeroed >= 3L * 4096L)

    // 3b: Mid-stream IoError + Backpressure -> 0 leaked leases + 100% Sensitive wipe!
    let ringFault = mkRing ()
    let casFault = { Digest = 0UL; TotalBytes = 0L; ChunkCount = 0; Pinned = 0; Released = 0 }
    let faultStage =
        tlsDecryptStage 2 key
        >=> throttleStage 2 (EdgeCaps.dmaRing 2)
        >=> httpBodyStage 2
        >=> failAfterStage 2 (IoError -5) (EdgeCaps.dmaRing 2)
    match nicDmaSource 2 ringFault |> Pipe.through faultStage |> Pipe.toSink (casScatterSink 2 casFault) |> Pipe.run with
    | Ok _ -> check st 311 false
    | Error failRep ->
        recordTelemetry st failRep.Telemetry
        let mutable wipedFault = (ringFault.Allocated >= 2)
        for i = 0 to ringFault.Allocated - 1 do
            if not (allZero ringFault.AllocatedBufs.[i]) then wipedFault <- false
        if not wipedFault then st.AllSensitiveWiped <- false
        check st 312 (failRep.Reason = IoError -5)
        check st 313 (failRep.Telemetry.ActiveLeases = 0L && failRep.Telemetry.BytesCopied = 0L)
        check st 314 (failRep.Telemetry.BackpressureStalls >= 4L)
        check st 315 (ringFault.Allocated = ringFault.Returned && casFault.Pinned = casFault.Released)
        check st 316 wipedFault

    // 3c: Mid-stream Cancel -> 0 leaked leases + 100% Sensitive wipe!
    let ringCancel = mkRing ()
    let casCancel = { Digest = 0UL; TotalBytes = 0L; ChunkCount = 0; Pinned = 0; Released = 0 }
    match nicDmaSource 2 ringCancel
          |> Pipe.through (tlsDecryptStage 2 key)
          |> Pipe.through (httpBodyStage 2)
          |> Pipe.toSink (casScatterSink 2 casCancel)
          |> Pipe.runWithCancel (fun () -> casCancel.Pinned >= 1) with
    | Ok _ -> check st 317 false
    | Error failRep ->
        recordTelemetry st failRep.Telemetry
        let mutable wipedCancel = (ringCancel.Allocated >= 1)
        for i = 0 to ringCancel.Allocated - 1 do
            if not (allZero ringCancel.AllocatedBufs.[i]) then wipedCancel <- false
        if not wipedCancel then st.AllSensitiveWiped <- false
        check st 318 (failRep.Reason = Cancelled)
        check st 319 (failRep.Telemetry.ActiveLeases = 0L && failRep.Telemetry.BytesCopied = 0L)
        check st 320 (ringCancel.Allocated = ringCancel.Returned && casCancel.Pinned = casCancel.Released)
        check st 321 wipedCancel

/// Group 4: Transparent Same-Process (InProcessSlice) vs Cross-Process (SharedMemLease)
/// vs Cross-Process Incompatible (ZeroCopyViolation).
let private testTransportNegotiation (st: CheckState) : unit =
    let payload = [| [| 1uy; 2uy; 3uy; 4uy |]; [| 5uy; 6uy; 7uy; 8uy |] |]
    let mutable sumSame = 0
    let mutable sumCross = 0

    let sumSink (pid: int) (onlyInProc: bool) (accRef: int -> unit) : Sink<Chunk> =
        let caps = if onlyInProc then EdgeCaps.inProcessOnly pid else EdgeCaps.inProcess pid
        Pipe.sink "SumSink" caps SlotHint.empty (fun ctx ->
            { Reserve = fun _ -> NoSlot
              Push =
                fun env ->
                    let c = Envelope.value env
                    for i = 0 to Chunk.length c - 1 do
                        match Chunk.readU8 i c with
                        | Ok b -> accRef (int b)
                        | Error _ -> ()
                    EdgeContext.releaseEnvelope env ctx
                    Item ()
              Flush = fun () -> Ok ()
              Close = fun () -> () })

    // 4a: Same-process (PID 10 -> PID 10) selects HopInProcessSlice
    let samePipe = Pipe.ofByteArrays "SameSrc" 10 payload |> Pipe.toSink (sumSink 10 false (fun v -> sumSame <- sumSame + v))
    match Pipe.compile CompilePolicy.strictZeroCopy samePipe with
    | Error _ -> check st 400 false
    | Ok (c, p) ->
        check st 401 (p.ZeroCopy && p.Hops.Length = 1 && p.Hops.[0].Transport = HopInProcessSlice)
        match Pipe.runCompiled c with
        | Error _ -> check st 402 false
        | Ok r ->
            recordTelemetry st r.Telemetry
            check st 403 (sumSame = 36 && r.Telemetry.BytesCopied = 0L && r.Telemetry.ActiveLeases = 0L)

    // 4b: Cross-process (PID 10 -> PID 20) transparently promotes to HopSharedMemLease!
    let crossPipe = Pipe.ofByteArrays "CrossSrc" 10 payload |> Pipe.toSink (sumSink 20 false (fun v -> sumCross <- sumCross + v))
    match Pipe.compile CompilePolicy.strictZeroCopy crossPipe with
    | Error _ -> check st 404 false
    | Ok (c, p) ->
        check st 405 (p.ZeroCopy && p.Hops.Length = 1 && p.Hops.[0].Transport = HopSharedMemLease)
        match Pipe.runCompiled c with
        | Error _ -> check st 406 false
        | Ok r ->
            recordTelemetry st r.Telemetry
            check st 407 (sumCross = 36 && r.Telemetry.BytesCopied = 0L && r.Telemetry.ActiveLeases = 0L)

    // 4c: Cross-process where both sides ONLY support InProcessSlice fails closed with ZeroCopyViolation!
    let isolatedSrc =
        Pipe.source "IsoSrc" (EdgeCaps.inProcessOnly 10) (fun _ctx ->
            { Next = (fun () -> End)
              Close = (fun () -> ()) })
    let badCrossPipe = isolatedSrc |> Pipe.toSink (sumSink 20 true (fun _ -> ()))
    match Pipe.compile CompilePolicy.strictZeroCopy badCrossPipe with
    | Error (ZeroCopyViolation _) -> check st 408 true
    | _ -> check st 408 false

/// Group 5: Fan-Out with Asymmetric Backpressure + Filter/Map/Tap + Capability Revocation.
let private testFanOutAndRevocation (st: CheckState) : unit =
    let items = Array.init 15 (fun i -> [| byte (i + 1); byte (i + 10) |])
    let mutable countA = 0
    let mutable sumA = 0
    let mutable countB = 0
    let mutable sumB = 0

    let mkSlowSink (name: string) (stallEvery: int) (onItem: int -> unit) : Sink<Chunk> =
        Pipe.sink name (EdgeCaps.inProcess 5) SlotHint.empty (fun ctx ->
            let mutable calls = 0
            let mutable stalled = false
            { Reserve = fun _ -> NoSlot
              Push =
                fun env ->
                    if ((calls + 1) % stallEvery = 0) && not stalled then
                        stalled <- true
                        Yield
                    else
                        stalled <- false
                        calls <- calls + 1
                        let c = Envelope.value env
                        match Chunk.readU8 0 c with
                        | Ok b -> onItem (int b)
                        | Error _ -> ()
                        EdgeContext.releaseEnvelope env ctx
                        Item ()
              Flush = fun () -> Ok ()
              Close = fun () -> () })

    let sinkA = mkSlowSink "BranchA" 2 (fun b -> countA <- countA + 1; sumA <- sumA + b)
    let sinkB = mkSlowSink "BranchB" 3 (fun b -> countB <- countB + 1; sumB <- sumB + b)
    let mutable tapped = 0

    // Expected: keep items 1..15 where b % 2 = 1 -> 1,3,5,7,9,11,13,15 (8 items, sum = 64)
    let fanPipe =
        Pipe.ofByteArrays "FanSrc" 5 items
        |> Pipe.filter (fun c -> match Chunk.readU8 0 c with Ok b -> (int b % 2 = 1) | Error _ -> false)
        |> Pipe.tap (fun _ -> tapped <- tapped + 1)
        |> Pipe.map (fun c -> c)
        |> Pipe.toSink (Pipe.fanOut sinkA sinkB)

    match Pipe.compile CompilePolicy.strictZeroCopy fanPipe with
    | Error _ -> check st 500 false
    | Ok (c, p) ->
        check st 501 p.ZeroCopy
        match Pipe.runCompiled c with
        | Error _ -> check st 502 false
        | Ok r ->
            recordTelemetry st r.Telemetry
            // Exact 1-to-1 delivery to BOTH branches under asymmetric stalls (no duplicates, no drops!)
            check st 503 (tapped = 8 && countA = 8 && countB = 8)
            check st 504 (sumA = 64 && sumB = 64)
            check st 505 (r.Telemetry.FanOutShares = 8L)
            check st 506 (r.Telemetry.BytesCopied = 0L && r.Telemetry.ActiveLeases = 0L)

    // Mid-stream Launch.Root revocation via >=>
    let mutable revDelivered = 0
    let revSink = mkSlowSink "RevSink" 99 (fun _ -> revDelivered <- revDelivered + 1)
    let revPipe =
        Pipe.ofByteArrays "RevSrc" 5 items
        |> Pipe.through (revokeAfterStage 5 "root revoked" (EdgeCaps.inProcess 5))
        |> Pipe.toSink revSink
    match Pipe.run revPipe with
    | Error f ->
        recordTelemetry st f.Telemetry
        check st 507 (f.Reason = CapRevoked "root revoked")
        check st 508 (revDelivered = 4)
        check st 509 (f.Telemetry.ActiveLeases = 0L && f.Telemetry.BytesCopied = 0L)
    | Ok _ -> check st 507 false

/// Group 6: Rbt.Batch Ring Interop (`Pipe.batchSource`, `Pipe.batch`, `Pipe.batchStage`, `Pipe.batchSink`).
let private testBatchInterop (st: CheckState) : unit =
    // 6a: Pipelined batchSource (4 chunks/doorbell) -> Sensitive in-place XOR -> batchSink (4 chunks/doorbell + RingFull Yield + Fence on Flush)
    let totalItems = 14
    let batchSize = 4
    let backingBufs = Array.zeroCreate<byte[]> totalItems
    let mutable fillDoorbells = 0
    let mutable submitDoorbells = 0
    let mutable ringFullYields = 0
    let mutable fenceWaits = 0
    let mutable receivedCount = 0
    let mutable receivedXor = 0

    let batchSrc =
        Pipe.batchSource "RbtBatchReadSource" (EdgeCaps.sharedMem 10) batchSize (fun ctx ->
            let hint = EdgeContext.hint ctx
            let mutable nextItem = 0
            { FillBatch =
                fun outBuf ->
                    if nextItem >= totalItems then End
                    else
                        fillDoorbells <- fillDoorbells + 1
                        let mutable n = 0
                        while n < outBuf.Length && nextItem < totalItems do
                            let idx = nextItem
                            nextItem <- nextItem + 1
                            let totalLen = hint.Headroom + 16 + hint.Tailroom
                            let align = if hint.Align <= 1 then 1 else hint.Align
                            let aligned = ((totalLen + align - 1) / align) * align
                            let buf = Array.zeroCreate<byte> aligned
                            buf.[hint.Headroom] <- byte (idx + 1)
                            buf.[hint.Headroom + 1] <- 0xAAuy
                            backingBufs.[idx] <- buf
                            let c = EdgeContext.acquireSharedMem 700L (0x60000000L + int64 (idx * aligned)) buf 0 aligned hint.Headroom 16 (fun () -> ()) ctx
                            outBuf.[n] <- Envelope.ofChunk c
                            n <- n + 1
                        Item n
              Close = fun () -> () })

    let xorStage =
        let hint : SlotHint = { MinBytes = 16; Headroom = 64; Tailroom = 16; Align = 256; Sensitive = true }
        Pipe.passThrough "BatchInPlaceXor" (EdgeCaps.sharedMem 20) (EdgeCaps.sharedMem 20) hint (fun _ctx ->
            { Transform =
                fun env ->
                    let c = Envelope.value env
                    match Chunk.transformInPlace (fun _ b -> b ^^^ 0x55uy) c with
                    | Error e -> Fail e
                    | Ok outC -> Item (Envelope.withValue outC (int64 (Chunk.length outC)) env)
              Close = fun () -> () })

    let batchSnk =
        Pipe.batchSink "RbtBatchWriteSink" (EdgeCaps.sharedMem 30) SlotHint.empty batchSize (fun ctx ->
            let mutable submitAttempts = 0
            let mutable stalledOnce = false
            { Reserve = fun _ -> NoSlot
              SubmitBatch =
                fun items count ->
                    // Simulate Rbt.Batch RingFull backpressure on every 2nd submit!
                    if ((submitAttempts + 1) % 2 = 0) && not stalledOnce then
                        stalledOnce <- true
                        ringFullYields <- ringFullYields + 1
                        Yield
                    else
                        stalledOnce <- false
                        submitAttempts <- submitAttempts + 1
                        submitDoorbells <- submitDoorbells + 1
                        for i = 0 to count - 1 do
                            let c = Envelope.value items.[i]
                            match Chunk.readU8 0 c with
                            | Ok b ->
                                receivedCount <- receivedCount + 1
                                receivedXor <- receivedXor ^^^ int b
                            | Error _ -> ()
                            EdgeContext.releaseEnvelope items.[i] ctx
                        Item ()
              Flush =
                fun () ->
                    fenceWaits <- fenceWaits + 1
                    Ok ()
              Close = fun () -> () })

    let batchPipe =
        batchSrc
        |> Pipe.through xorStage
        |> Pipe.toSink batchSnk

    match Pipe.compile CompilePolicy.strictZeroCopy batchPipe with
    | Error _ -> check st 600 false
    | Ok (compiled, plan) ->
        check st 601 (plan.ZeroCopy && plan.EffectiveHint.Headroom = 64 && plan.EffectiveHint.Align = 256 && plan.EffectiveHint.Sensitive)
        check st 602 (plan.Hops.Length = 2 && plan.Hops.[0].Transport = HopSharedMemLease && plan.Hops.[1].Transport = HopSharedMemLease)
        match Pipe.runCompiled compiled with
        | Error _ -> check st 603 false
        | Ok rep ->
            recordTelemetry st rep.Telemetry
            st.BatchDoorbells <- st.BatchDoorbells + int64 (fillDoorbells + submitDoorbells)
            let mutable expectedXor = 0
            for idx = 0 to totalItems - 1 do
                expectedXor <- expectedXor ^^^ ((idx + 1) ^^^ 0x55)
            let mutable allWiped = true
            for idx = 0 to totalItems - 1 do
                if not (allZero backingBufs.[idx]) then allWiped <- false
            if not allWiped then st.AllSensitiveWiped <- false
            // 14 items with batchSize=4 -> 4 fill doorbells + 4 submit doorbells (instead of 14+14!)
            check st 604 (fillDoorbells = 4 && submitDoorbells = 4 && fenceWaits = 1)
            check st 605 (ringFullYields >= 2)
            check st 606 (receivedCount = totalItems && receivedXor = expectedXor)
            check st 607 (rep.Telemetry.BytesCopied = 0L && rep.Telemetry.ActiveLeases = 0L)
            check st 608 allWiped

    // 6b: Pipe.batch combinator + mid-batch cancel proves 0 leaked leases & 100% Sensitive wipe!
    let cancelBufs = Array.init 10 (fun i -> [| byte (i + 0x30); 0xFEuy; 0xEDuy; 0x99uy |])
    let mutable batchCountSeen = 0
    let mutable totalChunkItems = 0
    let sliceSink : Sink<BatchSlice<Chunk>> =
        let hint : SlotHint = { MinBytes = 0; Headroom = 0; Tailroom = 0; Align = 1; Sensitive = true }
        Pipe.sink "BatchSliceSink" (EdgeCaps.inProcess 7) hint (fun ctx ->
            { Reserve = fun _ -> NoSlot
              Push =
                fun env ->
                    let slice : BatchSlice<Chunk> = Envelope.value env
                    batchCountSeen <- batchCountSeen + 1
                    totalChunkItems <- totalChunkItems + slice.Count
                    EdgeContext.releaseEnvelope env ctx
                    Item ()
              Flush = fun () -> Ok ()
              Close = fun () -> () })

    // Full run of Pipe.batch 3 over 10 items -> 4 batches (3+3+3+1)
    match Pipe.ofByteArrays "BSrc" 7 cancelBufs |> Pipe.batch 3 |> Pipe.toSink sliceSink |> Pipe.run with
    | Error _ -> check st 609 false
    | Ok rep ->
        recordTelemetry st rep.Telemetry
        let mutable wiped = true
        for i = 0 to cancelBufs.Length - 1 do
            if not (allZero cancelBufs.[i]) then wiped <- false
        if not wiped then st.AllSensitiveWiped <- false
        check st 610 (batchCountSeen = 4 && totalChunkItems = 10)
        check st 611 (rep.Telemetry.BytesCopied = 0L && rep.Telemetry.ActiveLeases = 0L)
        check st 612 wiped

    // Mid-batch cancel on Pipe.batchSource -> undelivered buffered leases MUST release & wipe!
    let cancelBufs2 = Array.zeroCreate<byte[]> 8
    let mutable allocated2 = 0
    let cancelBatchSrc =
        Pipe.batchSource "CancelBatchSrc" (EdgeCaps.sharedMem 11) 4 (fun ctx ->
            let mutable doneBatch = false
            { FillBatch =
                fun outBuf ->
                    if doneBatch then End
                    else
                        doneBatch <- true
                        for i = 0 to 3 do
                            let b = [| 0xDEuy; 0xADuy; byte i; 0x77uy |]
                            cancelBufs2.[i] <- b
                            allocated2 <- allocated2 + 1
                            let c = EdgeContext.acquireSharedMem 800L (int64 i * 64L) b 0 4 0 4 (fun () -> ()) ctx
                            outBuf.[i] <- Envelope.ofChunk c
                        Item 4
              Close = fun () -> () })
    let mutable seenBeforeCancel = 0
    let cancelSink =
        let hint : SlotHint = { MinBytes = 0; Headroom = 0; Tailroom = 0; Align = 1; Sensitive = true }
        Pipe.sink "CancelSink" (EdgeCaps.sharedMem 12) hint (fun ctx ->
            { Reserve = fun _ -> NoSlot
              Push =
                fun env ->
                    seenBeforeCancel <- seenBeforeCancel + 1
                    EdgeContext.releaseEnvelope env ctx
                    Item ()
              Flush = fun () -> Ok ()
              Close = fun () -> () })
    match cancelBatchSrc |> Pipe.toSink cancelSink |> Pipe.runWithCancel (fun () -> seenBeforeCancel >= 1) with
    | Error failRep ->
        recordTelemetry st failRep.Telemetry
        let mutable wiped2 = (allocated2 = 4)
        for i = 0 to allocated2 - 1 do
            if not (allZero cancelBufs2.[i]) then wiped2 <- false
        if not wiped2 then st.AllSensitiveWiped <- false
        check st 613 (failRep.Reason = Cancelled && seenBeforeCancel = 1)
        check st 614 (failRep.Telemetry.ActiveLeases = 0L && failRep.Telemetry.BytesCopied = 0L)
        check st 615 wiped2
    | Ok _ -> check st 613 false

    // 6c: Pipe.batchStage composable with >=> (stage composition over Pipe.ofItems)
    let mutable stageBatches = 0
    let mutable stageSum = 0
    let sumBatchSink : Sink<BatchSlice<int>> =
        Pipe.sink "SumBatchSink" (EdgeCaps.inProcess 8) SlotHint.empty (fun ctx ->
            { Reserve = fun _ -> NoSlot
              Push =
                fun env ->
                    let bs : BatchSlice<int> = Envelope.value env
                    stageBatches <- stageBatches + 1
                    for i = 0 to bs.Count - 1 do
                        stageSum <- stageSum + bs.Items.[i]
                    EdgeContext.releaseEnvelope env ctx
                    Item ()
              Flush = fun () -> Ok ()
              Close = fun () -> () })
    let passthroughInt =
        Pipe.passThrough "IdInt" (EdgeCaps.inProcess 8) (EdgeCaps.inProcess 8) SlotHint.empty (fun _ctx ->
            { Transform = fun env -> Item env
              Close = fun () -> () })
    let composedBatch = passthroughInt >=> Pipe.batchStage 3 (EdgeCaps.inProcess 8)
    match Pipe.ofItems "Ints" 8 [| 1; 2; 3; 4; 5; 6; 7 |]
          |> Pipe.through composedBatch
          |> Pipe.toSink sumBatchSink
          |> Pipe.run with
    | Error _ -> check st 616 false
    | Ok rep ->
        recordTelemetry st rep.Telemetry
        check st 617 (stageBatches = 3 && stageSum = 28 && rep.Telemetry.BytesCopied = 0L && rep.Telemetry.ActiveLeases = 0L)

/// Runs all verification groups and returns the full metrics state.
let runAll () : CheckState =
    let st = createState ()
    testCoreLeaseAndGeometry st
    testVideoAndFailClosed st
    testTlsDmaAndSensitiveWipe st
    testTransportNegotiation st
    testFanOutAndRevocation st
    testBatchInterop st
    st

/// Freestanding `rbtc --run` / `rbtc --kernel` entrypoint.
/// Returns `int64 st.Passed` if all checks passed (and `BytesCopied = 0`, `ActiveLeases = 0`,
/// `AllSensitiveWiped = true`), or `-int64 st.FirstFailCode` on any failure!
let main (seed: int64) : int64 =
    let st = runAll ()
    if st.Failed = 0
       && st.TotalBytesCopied = 0L
       && st.TotalActiveLeases = 0L
       && st.AllSensitiveWiped
       && st.TotalSensitiveBytesZeroed > 0L
       && st.TotalZeroCopyBytes > 0L
    then
        int64 st.Passed + seed
    else
        -(int64 (if st.FirstFailCode <> 0 then st.FirstFailCode else 999))

/// Diagnostic entry returning packed metrics for `rbtc --run --arg`:
///   mode 0 -> Passed count (or negative fail code)
///   mode 1 -> TotalBytesCopied (must be 0)
///   mode 2 -> TotalActiveLeases (must be 0)
///   mode 3 -> TotalSensitiveBytesZeroed (must be > 0)
///   mode 4 -> AllSensitiveWiped (1 = 100% wiped, 0 = leak!)
///   mode 5 -> TotalZeroCopyBytes
///   mode 6 -> TotalInPlaceTransforms
///   mode 7 -> BatchDoorbells
let mainMetric (mode: int64) : int64 =
    let st = runAll ()
    if st.Failed <> 0 then -(int64 st.FirstFailCode)
    elif mode = 0L then int64 st.Passed
    elif mode = 1L then st.TotalBytesCopied
    elif mode = 2L then st.TotalActiveLeases
    elif mode = 3L then st.TotalSensitiveBytesZeroed
    elif mode = 4L then if st.AllSensitiveWiped then 1L else 0L
    elif mode = 5L then st.TotalZeroCopyBytes
    elif mode = 6L then st.TotalInPlaceTransforms
    elif mode = 7L then st.BatchDoorbells
    else -9999L
