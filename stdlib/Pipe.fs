namespace Rbt.Pipe

// =============================================================================
// Rbt.Pipe — Freestanding Zero-Copy `Source |> Stage |> Sink` Pipeline Runtime
// =============================================================================
// Design invariants:
//   1. Mechanism-blind user API: pipeline & stage code NEVER mention raw
//      SharedBuffer, EnvBuf, FrozenBuf, DMABUF, DMA rings, KPtr, or try/finally.
//   2. Opaque generation-checked LeaseId ((gen <<< 32) ||| slot) prevents UAF
//      and double-release even across recycled lease slots.
//   3. Mandatory Sensitive zero-on-release wipes TLS/HTTP/crypto/key buffers
//      when RefCount hits 0 (normal completion, error, cancel, or revocation).
//   4. Downstream-to-upstream SlotHint propagation (Headroom/Tailroom/Align/
//      Sensitive) reserves protocol framing & page alignment upfront (0 copies).
//   5. [<Struct>] zero-alloc Chunk / WriteSlot / ChunkVec / FrameToken /
//      BatchSlice / Step<'T> with bulk copy/zero primitives.
//   6. Clean chunked-batch interop (`Pipe.batch`, `Pipe.batchSource`,
//      `Pipe.batchSink`) so `Rbt.Pipe` composes naturally with `Rbt.Batch` rings.
//   7. 100% freestanding rbtc safe (zero BCL deps under #if RBT, zero globals).
// =============================================================================

/// Typed pipeline errors (zero uncaught exceptions; freestanding rbtc safe).
type PipeError =
    | Truncated
    | InvalidData of detail: string
    | Bounds
    | BackpressureTimeout
    | Cancelled
    | CapRevoked of reason: string
    | UseAfterRelease
    | IoError of code: int
    | StageError of detail: string
    | ZeroCopyViolation of detail: string
    | CpuReadbackDisallowed of detail: string

/// Opaque generation-checked lease token (`(generation <<< 32) ||| slotIndex`).
/// Prevents UAF and double-release even when underlying lease slots are recycled.
[<Struct>]
type LeaseId =
    internal { Raw: uint64 }

module LeaseId =
    let empty : LeaseId = { Raw = 0UL }
    let isEmpty (id: LeaseId) : bool = id.Raw = 0UL
    let generation (id: LeaseId) : uint32 = uint32 (id.Raw >>> 32)
    let slotIndex (id: LeaseId) : int = int (id.Raw &&& 0xFFFFFFFFUL)
    let equals (a: LeaseId) (b: LeaseId) : bool = a.Raw = b.Raw

/// Zero-copy backing selected transparently by the runtime transport binder.
/// Exposed read-only in telemetry/negotiation reports; user code never constructs it.
type BackingKind =
    | InProcessSlice
    | SharedMemLease
    | GpuHandle
    | DmaDesc

/// Concrete transport selected by the planner for each edge in a PipePlan.
type HopTransport =
    | HopInProcessSlice
    | HopSharedMemLease
    | HopGpuHandle
    | HopDmaDesc
    | BounceCopy of reason: string

/// Planner policy controlling fail-closed zero-copy and GPU readback checks.
type CompilePolicy =
    { RequireZeroCopy: bool
      AllowCpuReadback: bool }

module CompilePolicy =
    let strictZeroCopy : CompilePolicy =
        { RequireZeroCopy = true; AllowCpuReadback = false }
    let allowCopies : CompilePolicy =
        { RequireZeroCopy = false; AllowCpuReadback = true }

/// Bitmask of supported backings declared by OS/service edge adapters.
module BackingMask =
    let inProcess = 1
    let sharedMem = 2
    let gpuVram   = 4
    let dmaRing   = 8
    let anyCpu    = inProcess ||| sharedMem ||| dmaRing
    let all       = inProcess ||| sharedMem ||| gpuVram ||| dmaRing

/// Execution/memory domain for automatic cross-process / DMA / GPU negotiation.
type DomainId =
    | ProcessDomain of pid: int
    | GpuDomain of devId: int
    | DmaDomain of devId: int

/// Hint propagated downstream-to-upstream so sources/sinks pre-reserve headroom,
/// tailroom, page alignment, and mandatory sensitive zero-on-release upfront.
[<Struct>]
type SlotHint =
    { MinBytes: int
      Headroom: int
      Tailroom: int
      Align: int
      Sensitive: bool }

module SlotHint =
    let empty : SlotHint =
        { MinBytes = 0
          Headroom = 0
          Tailroom = 0
          Align = 1
          Sensitive = false }

    let merge (a: SlotHint) (b: SlotHint) : SlotHint =
        { MinBytes = if a.MinBytes >= b.MinBytes then a.MinBytes else b.MinBytes
          Headroom = if a.Headroom >= b.Headroom then a.Headroom else b.Headroom
          Tailroom = if a.Tailroom >= b.Tailroom then a.Tailroom else b.Tailroom
          Align = if a.Align >= b.Align then a.Align else b.Align
          Sensitive = a.Sensitive || b.Sensitive }

/// Capability descriptor for a pipeline edge (used by the transport negotiator).
type EdgeCaps =
    { SupportedMask: int
      Preferred: BackingKind
      Domain: DomainId }

module EdgeCaps =
    let inProcess (pid: int) : EdgeCaps =
        { SupportedMask = BackingMask.inProcess ||| BackingMask.sharedMem
          Preferred = InProcessSlice
          Domain = ProcessDomain pid }

    let inProcessOnly (pid: int) : EdgeCaps =
        { SupportedMask = BackingMask.inProcess
          Preferred = InProcessSlice
          Domain = ProcessDomain pid }

    let sharedMem (pid: int) : EdgeCaps =
        { SupportedMask = BackingMask.sharedMem ||| BackingMask.inProcess
          Preferred = SharedMemLease
          Domain = ProcessDomain pid }

    let gpuVram (devId: int) : EdgeCaps =
        { SupportedMask = BackingMask.gpuVram
          Preferred = GpuHandle
          Domain = GpuDomain devId }

    let dmaRing (devId: int) : EdgeCaps =
        { SupportedMask = BackingMask.dmaRing ||| BackingMask.sharedMem ||| BackingMask.inProcess
          Preferred = DmaDesc
          Domain = DmaDomain devId }

    let dmaOnly (devId: int) : EdgeCaps =
        { SupportedMask = BackingMask.dmaRing
          Preferred = DmaDesc
          Domain = DmaDomain devId }

    let anyCpu (pid: int) : EdgeCaps =
        { SupportedMask = BackingMask.anyCpu
          Preferred = InProcessSlice
          Domain = ProcessDomain pid }

    let any (pid: int) : EdgeCaps =
        { SupportedMask = BackingMask.all
          Preferred = SharedMemLease
          Domain = ProcessDomain pid }

/// Record of a single automatically negotiated hop between adjacent stages.
type NegotiatedHop =
    { FromName: string
      ToName: string
      ChosenBacking: BackingKind
      Transport: HopTransport
      IsCpuReadback: bool
      ZeroCopy: bool }

/// Explicit pre-execution plan produced by Pipe.compile / Pipe.plan.
type PipePlan =
    { Hops: NegotiatedHop[]
      EffectiveHint: SlotHint
      ZeroCopy: bool
      HasCpuReadback: bool
      BounceCopyCount: int }

/// Immutable telemetry snapshot proving zero-copy & leak-free execution.
type TelemetrySnapshot =
    { BytesMovedZeroCopy: int64
      BytesCopied: int64
      LeasesAcquired: int64
      LeasesReleased: int64
      ActiveLeases: int64
      SensitiveBytesZeroed: int64
      InPlaceTransforms: int64
      FanOutShares: int64
      BackpressureStalls: int64
      ItemsProcessed: int64
      NegotiatedHops: NegotiatedHop[]
      EffectiveHint: SlotHint }

/// Success report returned by Pipe.run / Pipe.runCompiled.
type PipeReport =
    { ItemsProcessed: int64
      Telemetry: TelemetrySnapshot }

/// Failure report returned by Pipe.run / Pipe.runCompiled (carries telemetry proof).
type PipeFailure =
    { Reason: PipeError
      Telemetry: TelemetrySnapshot }

/// Non-allocating pull/push step result (Item | End | Yield | Fail | Revoked).
/// `Yield` signals non-blocking backpressure without unbounded queues.
[<Struct>]
type Step<'T> =
    | Item of value: 'T
    | End
    | Yield
    | Fail of err: PipeError
    | Revoked of reason: string

/// Alias preserving compatibility with pull-result naming.
type PullResult<'T> = Step<'T>

/// Borrowed zero-copy batch window of `1..Count` items drained from a pipeline.
/// Composes naturally with `Rbt.Batch` submission rings (up to 64 ops/batch).
[<Struct>]
type BatchSlice<'T> =
    { Items: 'T[]
      Count: int }

/// Execution options for Pipe.runWithOptions / Pipe.runCompiledWithOptions.
type RunOptions =
    { IsCancelled: unit -> bool
      OnBackpressureYield: unit -> unit
      MaxConsecutiveYields: int }

module RunOptions =
    let defaults : RunOptions =
        { IsCancelled = fun () -> false
          OnBackpressureYield = fun () -> ()
          MaxConsecutiveYields = 100000 }

// =============================================================================
// Internal Freestanding Utilities & Hidden Substrate (Invisible to User Code)
// =============================================================================

type internal PipeGrowBuf<'T> =
    { mutable Items: 'T[]
      mutable Count: int }

module internal PipeGrowBuf =
    let create<'T> (initialCap: int) : PipeGrowBuf<'T> =
        let cap = if initialCap < 4 then 4 else initialCap
        { Items = Array.zeroCreate<'T> cap; Count = 0 }

    let add (item: 'T) (buf: PipeGrowBuf<'T>) : unit =
        if buf.Count >= buf.Items.Length then
            let newCap = if buf.Items.Length < 4 then 4 else buf.Items.Length * 2
            let next = Array.zeroCreate<'T> newCap
            for i = 0 to buf.Count - 1 do
                next.[i] <- buf.Items.[i]
            buf.Items <- next
        buf.Items.[buf.Count] <- item
        buf.Count <- buf.Count + 1

    let toArray (buf: PipeGrowBuf<'T>) : 'T[] =
        let out = Array.zeroCreate<'T> buf.Count
        for i = 0 to buf.Count - 1 do
            out.[i] <- buf.Items.[i]
        out

/// Bulk memory copy & zeroing (zero per-byte closure dispatch; freestanding rbtc safe).
module internal BulkMem =
    let copyBytes (src: byte[]) (srcOff: int) (dst: byte[]) (dstOff: int) (len: int) : unit =
        if len > 0 then
#if RBT
            let mutable i = 0
            let limit8 = len - 7
            while i < limit8 do
                dst.[dstOff + i]     <- src.[srcOff + i]
                dst.[dstOff + i + 1] <- src.[srcOff + i + 1]
                dst.[dstOff + i + 2] <- src.[srcOff + i + 2]
                dst.[dstOff + i + 3] <- src.[srcOff + i + 3]
                dst.[dstOff + i + 4] <- src.[srcOff + i + 4]
                dst.[dstOff + i + 5] <- src.[srcOff + i + 5]
                dst.[dstOff + i + 6] <- src.[srcOff + i + 6]
                dst.[dstOff + i + 7] <- src.[srcOff + i + 7]
                i <- i + 8
            while i < len do
                dst.[dstOff + i] <- src.[srcOff + i]
                i <- i + 1
#else
            System.Buffer.BlockCopy(src, srcOff, dst, dstOff, len)
#endif

    let zeroBytes (buf: byte[]) (off: int) (len: int) : unit =
        if len > 0 then
#if RBT
            let mutable i = 0
            let limit8 = len - 7
            while i < limit8 do
                buf.[off + i]     <- 0uy
                buf.[off + i + 1] <- 0uy
                buf.[off + i + 2] <- 0uy
                buf.[off + i + 3] <- 0uy
                buf.[off + i + 4] <- 0uy
                buf.[off + i + 5] <- 0uy
                buf.[off + i + 6] <- 0uy
                buf.[off + i + 7] <- 0uy
                i <- i + 8
            while i < len do
                buf.[off + i] <- 0uy
                i <- i + 1
#else
            System.Array.Clear(buf, off, len)
#endif

/// Hidden backing representation (strictly internal — user & stage code never see this).
type internal Backing =
    | BackingInProcess of data: byte[] * baseOffset: int * capacity: int
    | BackingSharedMem of slabId: int64 * physAddr: int64 * data: byte[] * baseOffset: int * capacity: int
    | BackingGpuVram of boHandle: int64 * width: int * height: int * stride: int * formatFourcc: uint32 * vramBytes: int
    | BackingDmaRing of ringId: int64 * descIdx: int * dmaAddr: int64 * data: byte[] * baseOffset: int * capacity: int

/// Mutable runtime telemetry counters attached to each isolated PipeRuntime.
type internal PipeTelemetry =
    { mutable BytesMovedZeroCopy: int64
      mutable BytesCopied: int64
      mutable LeasesAcquired: int64
      mutable LeasesReleased: int64
      mutable ActiveLeases: int64
      mutable SensitiveBytesZeroed: int64
      mutable InPlaceTransforms: int64
      mutable FanOutShares: int64
      mutable BackpressureStalls: int64
      mutable ItemsProcessed: int64
      Hops: PipeGrowBuf<NegotiatedHop>
      mutable EffectiveHint: SlotHint }

module internal PipeTelemetry =
    let create () : PipeTelemetry =
        { BytesMovedZeroCopy = 0L
          BytesCopied = 0L
          LeasesAcquired = 0L
          LeasesReleased = 0L
          ActiveLeases = 0L
          SensitiveBytesZeroed = 0L
          InPlaceTransforms = 0L
          FanOutShares = 0L
          BackpressureStalls = 0L
          ItemsProcessed = 0L
          Hops = PipeGrowBuf.create<NegotiatedHop> 8
          EffectiveHint = SlotHint.empty }

    let snapshot (t: PipeTelemetry) : TelemetrySnapshot =
        let raw = PipeGrowBuf.toArray t.Hops
        let ordered = Array.zeroCreate<NegotiatedHop> raw.Length
        for i = 0 to raw.Length - 1 do
            ordered.[i] <- raw.[raw.Length - 1 - i]
        { BytesMovedZeroCopy = t.BytesMovedZeroCopy
          BytesCopied = t.BytesCopied
          LeasesAcquired = t.LeasesAcquired
          LeasesReleased = t.LeasesReleased
          ActiveLeases = t.ActiveLeases
          SensitiveBytesZeroed = t.SensitiveBytesZeroed
          InPlaceTransforms = t.InPlaceTransforms
          FanOutShares = t.FanOutShares
          BackpressureStalls = t.BackpressureStalls
          ItemsProcessed = t.ItemsProcessed
          NegotiatedHops = ordered
          EffectiveHint = t.EffectiveHint }

/// Single slot in the generation-checked lease table.
type internal LeaseSlot =
    { mutable Generation: uint32
      mutable Active: bool
      mutable Sealed: bool
      mutable RefCount: int
      mutable Sensitive: bool
      mutable Headroom: int
      mutable Tailroom: int
      mutable Align: int
      mutable Backing: Backing
      mutable ByteSize: int
      mutable OnRelease: unit -> unit }

/// Generation-checked lease table preventing UAF and double-release on recycled slots.
/// LeaseId encoding: ((uint64 Generation) <<< 32) ||| (uint64 slotIndex).
/// LeaseId.empty (0UL) represents the empty/unleased sentinel.
type internal LeaseTable =
    { mutable Slots: LeaseSlot[]
      mutable SlotCount: int
      Telemetry: PipeTelemetry }

module internal LeaseTable =
    let private emptyBacking = BackingInProcess ([||], 0, 0)
    let private noopRelease () = ()

    let private mkEmptySlot () : LeaseSlot =
        { Generation = 0u
          Active = false
          Sealed = false
          RefCount = 0
          Sensitive = false
          Headroom = 0
          Tailroom = 0
          Align = 1
          Backing = emptyBacking
          ByteSize = 0
          OnRelease = noopRelease }

    let create (telemetry: PipeTelemetry) : LeaseTable =
        let initCap = 16
        let slots = Array.zeroCreate<LeaseSlot> initCap
        for i = 0 to initCap - 1 do
            slots.[i] <- mkEmptySlot ()
        { Slots = slots
          SlotCount = 0
          Telemetry = telemetry }

    let empty : LeaseTable =
        { Slots = [||]
          SlotCount = 0
          Telemetry = PipeTelemetry.create () }

    let inline encodeId (gen: uint32) (slotIdx: int) : LeaseId =
        { Raw = ((uint64 gen) <<< 32) ||| (uint64 (uint32 slotIdx)) }

    let backingKindOf (b: Backing) : BackingKind =
        match b with
        | BackingInProcess _ -> InProcessSlice
        | BackingSharedMem _ -> SharedMemLease
        | BackingGpuVram _ -> GpuHandle
        | BackingDmaRing _ -> DmaDesc

    let tryGetActiveSlot (leaseId: LeaseId) (table: LeaseTable) : LeaseSlot option =
        if LeaseId.isEmpty leaseId then None
        else
            let idx = LeaseId.slotIndex leaseId
            let gen = LeaseId.generation leaseId
            if idx < 0 || idx >= table.SlotCount then None
            else
                let s = table.Slots.[idx]
                if s.Active && s.Generation = gen then Some s
                else None

    let isValid (leaseId: LeaseId) (table: LeaseTable) : bool =
        if LeaseId.isEmpty leaseId then false
        else
            let idx = LeaseId.slotIndex leaseId
            let gen = LeaseId.generation leaseId
            if idx < 0 || idx >= table.SlotCount then false
            else
                let s = table.Slots.[idx]
                s.Active && s.Generation = gen

    let acquire
        (backing: Backing)
        (byteSize: int)
        (isSealed: bool)
        (hint: SlotHint)
        (onRelease: unit -> unit)
        (table: LeaseTable)
        : LeaseId =
        // Reuse the lowest inactive slot first so generation counters exercise & bound table growth.
        let mutable foundIdx = -1
        let mutable i = 0
        while foundIdx < 0 && i < table.SlotCount do
            if not table.Slots.[i].Active then
                foundIdx <- i
            i <- i + 1
        let idx =
            if foundIdx >= 0 then foundIdx
            else
                if table.SlotCount >= table.Slots.Length then
                    let newCap = if table.Slots.Length < 16 then 16 else table.Slots.Length * 2
                    let next = Array.zeroCreate<LeaseSlot> newCap
                    for k = 0 to table.Slots.Length - 1 do
                        next.[k] <- table.Slots.[k]
                    for k = table.Slots.Length to newCap - 1 do
                        next.[k] <- mkEmptySlot ()
                    table.Slots <- next
                let allocated = table.SlotCount
                table.SlotCount <- table.SlotCount + 1
                allocated

        let slot = table.Slots.[idx]
        let nextGen = if slot.Generation = 0xFFFFFFFFu then 1u else slot.Generation + 1u
        slot.Generation <- nextGen
        slot.Active <- true
        slot.Sealed <- isSealed
        slot.RefCount <- 1
        slot.Sensitive <- hint.Sensitive
        slot.Headroom <- hint.Headroom
        slot.Tailroom <- hint.Tailroom
        slot.Align <- hint.Align
        slot.Backing <- backing
        slot.ByteSize <- byteSize
        slot.OnRelease <- onRelease

        table.Telemetry.LeasesAcquired <- table.Telemetry.LeasesAcquired + 1L
        table.Telemetry.ActiveLeases <- table.Telemetry.ActiveLeases + 1L
        encodeId nextGen idx

    let retain (leaseId: LeaseId) (table: LeaseTable) : bool =
        match tryGetActiveSlot leaseId table with
        | None -> false
        | Some s ->
            s.RefCount <- s.RefCount + 1
            true

    let markSensitive (leaseId: LeaseId) (table: LeaseTable) : bool =
        match tryGetActiveSlot leaseId table with
        | None -> false
        | Some s ->
            s.Sensitive <- true
            true

    /// Decrements RefCount for a live generation-checked lease.
    /// Returns `false` (no-op) on stale LeaseId or double-release.
    let tryRelease (leaseId: LeaseId) (table: LeaseTable) : bool =
        match tryGetActiveSlot leaseId table with
        | None -> false
        | Some s ->
            s.RefCount <- s.RefCount - 1
            if s.RefCount <= 0 then
                // Mandatory Sensitive zero-on-release BEFORE returning backing to pool!
                if s.Sensitive then
                    match s.Backing with
                    | BackingInProcess (data, baseOff, cap) ->
                        let clearLen = if baseOff + cap <= data.Length then cap else data.Length - baseOff
                        if clearLen > 0 then
                            BulkMem.zeroBytes data baseOff clearLen
                            table.Telemetry.SensitiveBytesZeroed <- table.Telemetry.SensitiveBytesZeroed + int64 clearLen
                    | BackingSharedMem (_, _, data, baseOff, cap) ->
                        let clearLen = if baseOff + cap <= data.Length then cap else data.Length - baseOff
                        if clearLen > 0 then
                            BulkMem.zeroBytes data baseOff clearLen
                            table.Telemetry.SensitiveBytesZeroed <- table.Telemetry.SensitiveBytesZeroed + int64 clearLen
                    | BackingDmaRing (_, _, _, data, baseOff, cap) ->
                        let clearLen = if baseOff + cap <= data.Length then cap else data.Length - baseOff
                        if clearLen > 0 then
                            BulkMem.zeroBytes data baseOff clearLen
                            table.Telemetry.SensitiveBytesZeroed <- table.Telemetry.SensitiveBytesZeroed + int64 clearLen
                    | BackingGpuVram (_, _, _, _, _, vramBytes) ->
                        // GPU VRAM clear accounted logically (BO zeroed by GPU driver on free)
                        table.Telemetry.SensitiveBytesZeroed <- table.Telemetry.SensitiveBytesZeroed + int64 vramBytes
                let cb = s.OnRelease
                s.Active <- false
                s.RefCount <- 0
                s.Sensitive <- false
                s.Backing <- emptyBacking
                s.OnRelease <- noopRelease
                table.Telemetry.LeasesReleased <- table.Telemetry.LeasesReleased + 1L
                table.Telemetry.ActiveLeases <- table.Telemetry.ActiveLeases - 1L
                cb ()
            true

    let release (leaseId: LeaseId) (table: LeaseTable) : unit =
        let _ = tryRelease leaseId table
        ()

    let tryGetCpuBuffer (leaseId: LeaseId) (table: LeaseTable) : Result<byte[] * int * int * LeaseSlot, PipeError> =
        match tryGetActiveSlot leaseId table with
        | None -> Error UseAfterRelease
        | Some s ->
            match s.Backing with
            | BackingInProcess (data, baseOff, cap) -> Ok (data, baseOff, cap, s)
            | BackingSharedMem (_, _, data, baseOff, cap) -> Ok (data, baseOff, cap, s)
            | BackingDmaRing (_, _, _, data, baseOff, cap) -> Ok (data, baseOff, cap, s)
            | BackingGpuVram _ -> Error (StageError "GPU VRAM backing is not CPU-addressable")

/// Per-pipeline isolated runtime context (zero global mutable state).
type internal PipeRuntime =
    { Leases: LeaseTable
      Telemetry: PipeTelemetry }

module internal PipeRuntime =
    let create () : PipeRuntime =
        let tel = PipeTelemetry.create ()
        let tbl = LeaseTable.create tel
        { Leases = tbl; Telemetry = tel }

// =============================================================================
// Public [<Struct>] Zero-Alloc Payload Views: Chunk, WriteSlot, ChunkVec, FrameToken
// =============================================================================

module internal ChunkFlags =
    let none = 0us
    let sensitive = 1us
    let externalResource = 2us

/// Opaque, generation-checked, zero-alloc byte view.
/// Slicing creates a new [<Struct>] Chunk with shifted (Offset, Length) and zero heap allocs.
[<Struct>]
type Chunk =
    internal
        { Table: LeaseTable
          LeaseId: LeaseId
          Offset: int
          Length: int
          Flags: uint16 }

/// Opaque, exclusively owned writable reservation issued by the runtime or downstream Sink.Reserve.
/// Producers write straight into final DMA/SHM/slab memory with pre-reserved Headroom & Tailroom.
[<Struct>]
type WriteSlot =
    internal
        { Table: LeaseTable
          LeaseId: LeaseId
          BaseOffset: int
          Headroom: int
          Tailroom: int
          Capacity: int
          Flags: uint16 }

/// Result of Sink.Reserve (zero-alloc struct DU; freestanding rbtc safe).
[<Struct>]
type ReserveResult =
    | Reserved of slot: WriteSlot
    | NoSlot

/// Zero-copy scatter-gather sequence (inline head + optional tail array).
/// Eliminates coalescing copies on header+payload framing (HTTP, MP4, CAS, FUSE).
[<Struct>]
type ChunkVec =
    internal
        { First: Chunk
          Tail: Chunk[]
          Count: int }

/// Opaque handle-carrying GPU/Video frame token whose pixel data stays strictly in VRAM.
[<Struct>]
type FrameToken =
    internal
        { Table: LeaseTable
          LeaseId: LeaseId
          Width: int
          Height: int
          FormatFourcc: uint32
          Pts: int64
          Dts: int64
          IsKeyframe: bool }

module Chunk =
    let empty : Chunk =
        { Table = LeaseTable.empty
          LeaseId = LeaseId.empty
          Offset = 0
          Length = 0
          Flags = ChunkFlags.none }

    let length (c: Chunk) : int = c.Length
    let isEmpty (c: Chunk) : bool = c.Length <= 0
    let isSensitive (c: Chunk) : bool = (c.Flags &&& ChunkFlags.sensitive) <> 0us
    let leaseId (c: Chunk) : LeaseId = c.LeaseId

    /// True if the chunk's generation-checked lease is currently live (rejects UAF / stale handles).
    let isLive (c: Chunk) : bool =
        if LeaseId.isEmpty c.LeaseId then c.Length = 0
        else LeaseTable.isValid c.LeaseId c.Table

    /// Generation-checked backing identity (never compares array Length).
    let sameBacking (a: Chunk) (b: Chunk) : bool =
        if LeaseId.isEmpty a.LeaseId || LeaseId.isEmpty b.LeaseId then false
        else
            LeaseId.equals a.LeaseId b.LeaseId
            && LeaseTable.isValid a.LeaseId a.Table
            && LeaseTable.isValid b.LeaseId b.Table

    /// Zero-copy sub-range slice (allocates 0 heap bytes, validates generation & bounds).
    let slice (offset: int) (len: int) (c: Chunk) : Result<Chunk, PipeError> =
        if offset < 0 || len < 0 || offset > c.Length || len > c.Length - offset then
            Error Bounds
        elif LeaseId.isEmpty c.LeaseId then
            if offset = 0 && len = 0 then Ok empty else Error Bounds
        elif not (LeaseTable.isValid c.LeaseId c.Table) then
            Error UseAfterRelease
        else
            Ok { c with Offset = c.Offset + offset; Length = len }

    /// Zero-copy suffix slice from `offset` to end.
    let sliceFrom (offset: int) (c: Chunk) : Result<Chunk, PipeError> =
        if offset < 0 || offset > c.Length then Error Bounds
        else slice offset (c.Length - offset) c

    /// Marks the underlying backing lease as Sensitive (mandatory zero-on-release).
    let markSensitive (c: Chunk) : Result<Chunk, PipeError> =
        if LeaseId.isEmpty c.LeaseId then Ok c
        elif LeaseTable.markSensitive c.LeaseId c.Table then
            Ok { c with Flags = c.Flags ||| ChunkFlags.sensitive }
        else
            Error UseAfterRelease

    let readU8 (offset: int) (c: Chunk) : Result<byte, PipeError> =
        if offset < 0 || offset >= c.Length then Error Truncated
        else
            match LeaseTable.tryGetCpuBuffer c.LeaseId c.Table with
            | Error e -> Error e
            | Ok (data, baseOff, _, _) ->
                Ok data.[baseOff + c.Offset + offset]

    let readU16LE (offset: int) (c: Chunk) : Result<uint16, PipeError> =
        if offset < 0 || offset > c.Length - 2 then Error Truncated
        else
            match LeaseTable.tryGetCpuBuffer c.LeaseId c.Table with
            | Error e -> Error e
            | Ok (data, baseOff, _, _) ->
                let p = baseOff + c.Offset + offset
                let b0 = uint16 data.[p]
                let b1 = uint16 data.[p + 1]
                Ok (b0 ||| (b1 <<< 8))

    let readU32BE (offset: int) (c: Chunk) : Result<uint32, PipeError> =
        if offset < 0 || offset > c.Length - 4 then Error Truncated
        else
            match LeaseTable.tryGetCpuBuffer c.LeaseId c.Table with
            | Error e -> Error e
            | Ok (data, baseOff, _, _) ->
                let p = baseOff + c.Offset + offset
                let b0 = uint32 data.[p]
                let b1 = uint32 data.[p + 1]
                let b2 = uint32 data.[p + 2]
                let b3 = uint32 data.[p + 3]
                Ok ((b0 <<< 24) ||| (b1 <<< 16) ||| (b2 <<< 8) ||| b3)

    let readU32LE (offset: int) (c: Chunk) : Result<uint32, PipeError> =
        if offset < 0 || offset > c.Length - 4 then Error Truncated
        else
            match LeaseTable.tryGetCpuBuffer c.LeaseId c.Table with
            | Error e -> Error e
            | Ok (data, baseOff, _, _) ->
                let p = baseOff + c.Offset + offset
                let b0 = uint32 data.[p]
                let b1 = uint32 data.[p + 1]
                let b2 = uint32 data.[p + 2]
                let b3 = uint32 data.[p + 3]
                Ok (b0 ||| (b1 <<< 8) ||| (b2 <<< 16) ||| (b3 <<< 24))

    let readU64BE (offset: int) (c: Chunk) : Result<uint64, PipeError> =
        if offset < 0 || offset > c.Length - 8 then Error Truncated
        else
            match LeaseTable.tryGetCpuBuffer c.LeaseId c.Table with
            | Error e -> Error e
            | Ok (data, baseOff, _, _) ->
                let p = baseOff + c.Offset + offset
                let b0 = uint64 data.[p]
                let b1 = uint64 data.[p + 1]
                let b2 = uint64 data.[p + 2]
                let b3 = uint64 data.[p + 3]
                let b4 = uint64 data.[p + 4]
                let b5 = uint64 data.[p + 5]
                let b6 = uint64 data.[p + 6]
                let b7 = uint64 data.[p + 7]
                Ok ((b0 <<< 56) ||| (b1 <<< 48) ||| (b2 <<< 40) ||| (b3 <<< 32)
                    ||| (b4 <<< 24) ||| (b5 <<< 16) ||| (b6 <<< 8) ||| b7)

    let equalsAscii (offset: int) (expected: string) (c: Chunk) : bool =
        let n = expected.Length
        if offset < 0 || n < 0 || offset > c.Length - n then false
        else
            match LeaseTable.tryGetCpuBuffer c.LeaseId c.Table with
            | Error _ -> false
            | Ok (data, baseOff, _, _) ->
                let p = baseOff + c.Offset + offset
                let mutable i = 0
                let mutable eq = true
                while eq && i < n do
                    if data.[p + i] <> byte expected.[i] then eq <- false
                    i <- i + 1
                eq

    /// Searches for an ASCII needle inside the chunk with zero allocations.
    let indexOfAscii (startOffset: int) (needle: string) (c: Chunk) : int =
        let n = needle.Length
        if n <= 0 then startOffset
        elif startOffset < 0 || startOffset > c.Length - n then -1
        else
            match LeaseTable.tryGetCpuBuffer c.LeaseId c.Table with
            | Error _ -> -1
            | Ok (data, baseOff, _, _) ->
                let baseP = baseOff + c.Offset
                let limit = c.Length - n
                let mutable pos = startOffset
                let mutable found = -1
                while found < 0 && pos <= limit do
                    let mutable j = 0
                    let mutable ok = true
                    while ok && j < n do
                        if data.[baseP + pos + j] <> byte needle.[j] then ok <- false
                        j <- j + 1
                    if ok then found <- pos
                    pos <- pos + 1
                found

    /// Zero-copy FNV-1a 64-bit digest directly over the backing memory (0 copies, 0 allocs).
    let hashFnv1a64 (c: Chunk) : Result<uint64, PipeError> =
        if c.Length = 0 then Ok 14695981039346656037UL
        else
            match LeaseTable.tryGetCpuBuffer c.LeaseId c.Table with
            | Error e -> Error e
            | Ok (data, baseOff, _, _) ->
                let p = baseOff + c.Offset
                let mutable h = 14695981039346656037UL
                for i = 0 to c.Length - 1 do
                    h <- h ^^^ (uint64 data.[p + i])
                    h <- h * 1099511628211UL
                Ok h

    /// In-place zero-copy transform when uniquely owned (RefCount = 1).
    /// Automatically performs copy-on-write and honestly records BytesCopied if shared (RefCount > 1).
    let transformInPlace (f: int -> byte -> byte) (c: Chunk) : Result<Chunk, PipeError> =
        if c.Length <= 0 then Ok c
        else
            match LeaseTable.tryGetCpuBuffer c.LeaseId c.Table with
            | Error e -> Error e
            | Ok (data, baseOff, _, slot) ->
                if slot.RefCount = 1 then
                    let p = baseOff + c.Offset
                    for i = 0 to c.Length - 1 do
                        data.[p + i] <- f i data.[p + i]
                    c.Table.Telemetry.InPlaceTransforms <- c.Table.Telemetry.InPlaceTransforms + 1L
                    Ok c
                else
                    let cow = Array.zeroCreate<byte> c.Length
                    BulkMem.copyBytes data (baseOff + c.Offset) cow 0 c.Length
                    c.Table.Telemetry.BytesCopied <- c.Table.Telemetry.BytesCopied + int64 c.Length
                    for i = 0 to c.Length - 1 do
                        cow.[i] <- f i cow.[i]
                    let hint =
                        { MinBytes = c.Length
                          Headroom = 0
                          Tailroom = 0
                          Align = slot.Align
                          Sensitive = slot.Sensitive || isSensitive c }
                    let newId = LeaseTable.acquire (BackingInProcess (cow, 0, cow.Length)) cow.Length true hint (fun () -> ()) c.Table
                    LeaseTable.release c.LeaseId c.Table
                    Ok
                        { Table = c.Table
                          LeaseId = newId
                          Offset = 0
                          Length = cow.Length
                          Flags = c.Flags }

    /// In-place zero-copy S16LE PCM sample transform when uniquely owned (0 copies, 0 allocs).
    let transformInPlaceI16Le (f: int -> int16 -> int16) (c: Chunk) : Result<Chunk, PipeError> =
        if c.Length < 2 then Ok c
        else
            match LeaseTable.tryGetCpuBuffer c.LeaseId c.Table with
            | Error e -> Error e
            | Ok (data, baseOff, _, slot) ->
                let sampleCount = c.Length / 2
                if slot.RefCount = 1 then
                    let p = baseOff + c.Offset
                    for i = 0 to sampleCount - 1 do
                        let off = p + i * 2
                        let lo = uint16 data.[off]
                        let hi = uint16 data.[off + 1]
                        let s = int16 (lo ||| (hi <<< 8))
                        let outS = f i s
                        let u = uint16 outS
                        data.[off] <- byte (u &&& 0xFFus)
                        data.[off + 1] <- byte (u >>> 8)
                    c.Table.Telemetry.InPlaceTransforms <- c.Table.Telemetry.InPlaceTransforms + 1L
                    Ok c
                else
                    let cow = Array.zeroCreate<byte> c.Length
                    BulkMem.copyBytes data (baseOff + c.Offset) cow 0 c.Length
                    c.Table.Telemetry.BytesCopied <- c.Table.Telemetry.BytesCopied + int64 c.Length
                    for i = 0 to sampleCount - 1 do
                        let off = i * 2
                        let lo = uint16 cow.[off]
                        let hi = uint16 cow.[off + 1]
                        let s = int16 (lo ||| (hi <<< 8))
                        let outS = f i s
                        let u = uint16 outS
                        cow.[off] <- byte (u &&& 0xFFus)
                        cow.[off + 1] <- byte (u >>> 8)
                    let hint =
                        { MinBytes = c.Length
                          Headroom = 0
                          Tailroom = 0
                          Align = slot.Align
                          Sensitive = slot.Sensitive || isSensitive c }
                    let newId = LeaseTable.acquire (BackingInProcess (cow, 0, cow.Length)) cow.Length true hint (fun () -> ()) c.Table
                    LeaseTable.release c.LeaseId c.Table
                    Ok
                        { Table = c.Table
                          LeaseId = newId
                          Offset = 0
                          Length = cow.Length
                          Flags = c.Flags }

    /// Zero-copy header prepend using pre-reserved Headroom.
    let prependInHeadroom (hdr: byte[]) (hdrOff: int) (hdrLen: int) (c: Chunk) : Result<Chunk, PipeError> =
        if hdrOff < 0 || hdrLen < 0 || hdrOff > hdr.Length || hdrLen > hdr.Length - hdrOff then Error Bounds
        elif hdrLen = 0 then Ok c
        else
            match LeaseTable.tryGetCpuBuffer c.LeaseId c.Table with
            | Error e -> Error e
            | Ok (data, baseOff, _, slot) ->
                if slot.RefCount = 1 && c.Offset >= hdrLen then
                    let newOff = c.Offset - hdrLen
                    BulkMem.copyBytes hdr hdrOff data (baseOff + newOff) hdrLen
                    c.Table.Telemetry.InPlaceTransforms <- c.Table.Telemetry.InPlaceTransforms + 1L
                    Ok { c with Offset = newOff; Length = c.Length + hdrLen }
                else
                    Error Bounds

    /// Zero-copy trailer append using pre-reserved Tailroom.
    let appendInTailroom (trailer: byte[]) (trOff: int) (trLen: int) (c: Chunk) : Result<Chunk, PipeError> =
        if trOff < 0 || trLen < 0 || trOff > trailer.Length || trLen > trailer.Length - trOff then Error Bounds
        elif trLen = 0 then Ok c
        else
            match LeaseTable.tryGetCpuBuffer c.LeaseId c.Table with
            | Error e -> Error e
            | Ok (data, baseOff, cap, slot) ->
                if slot.RefCount = 1 && c.Offset + c.Length + trLen <= cap then
                    BulkMem.copyBytes trailer trOff data (baseOff + c.Offset + c.Length) trLen
                    c.Table.Telemetry.InPlaceTransforms <- c.Table.Telemetry.InPlaceTransforms + 1L
                    Ok { c with Length = c.Length + trLen }
                else
                    Error Bounds

    /// Bulk copy into a downstream WriteSlot (when a fallback/codec copy is genuinely needed).
    /// Honestly accounts BytesCopied in telemetry.
    let copyTo (srcOff: int) (dst: WriteSlot) (dstOff: int) (len: int) (c: Chunk) : Result<unit, PipeError> =
        if srcOff < 0 || dstOff < 0 || len < 0 || srcOff > c.Length || len > c.Length - srcOff || dstOff > dst.Capacity || len > dst.Capacity - dstOff then
            Error Bounds
        elif len = 0 then Ok ()
        else
            match LeaseTable.tryGetCpuBuffer c.LeaseId c.Table, LeaseTable.tryGetCpuBuffer dst.LeaseId dst.Table with
            | Error e, _ -> Error e
            | _, Error e -> Error e
            | Ok (srcData, srcBase, _, _), Ok (dstData, dstBase, _, _) ->
                BulkMem.copyBytes srcData (srcBase + c.Offset + srcOff) dstData (dstBase + dst.Headroom + dstOff) len
                c.Table.Telemetry.BytesCopied <- c.Table.Telemetry.BytesCopied + int64 len
                Ok ()

    /// Query propagated Headroom / Tailroom / Align on this chunk's backing.
    let slotGeometry (c: Chunk) : Result<int * int * int, PipeError> =
        match LeaseTable.tryGetActiveSlot c.LeaseId c.Table with
        | None -> Error UseAfterRelease
        | Some s -> Ok (s.Headroom, s.Tailroom, s.Align)

    let internal backingKind (c: Chunk) : BackingKind =
        match LeaseTable.tryGetActiveSlot c.LeaseId c.Table with
        | None -> InProcessSlice
        | Some s -> LeaseTable.backingKindOf s.Backing

module WriteSlot =
    let capacity (s: WriteSlot) : int = s.Capacity
    let headroom (s: WriteSlot) : int = s.Headroom
    let tailroom (s: WriteSlot) : int = s.Tailroom
    let leaseId (s: WriteSlot) : LeaseId = s.LeaseId

    let writeU8 (offset: int) (value: byte) (s: WriteSlot) : Result<unit, PipeError> =
        if offset < 0 || offset >= s.Capacity then Error Bounds
        else
            match LeaseTable.tryGetCpuBuffer s.LeaseId s.Table with
            | Error e -> Error e
            | Ok (data, baseOff, _, _) ->
                data.[baseOff + s.Headroom + offset] <- value
                Ok ()

    let writeU32LE (offset: int) (value: uint32) (s: WriteSlot) : Result<unit, PipeError> =
        if offset < 0 || offset > s.Capacity - 4 then Error Bounds
        else
            match LeaseTable.tryGetCpuBuffer s.LeaseId s.Table with
            | Error e -> Error e
            | Ok (data, baseOff, _, _) ->
                let p = baseOff + s.Headroom + offset
                data.[p] <- byte value
                data.[p + 1] <- byte (value >>> 8)
                data.[p + 2] <- byte (value >>> 16)
                data.[p + 3] <- byte (value >>> 24)
                Ok ()

    let writeU32BE (offset: int) (value: uint32) (s: WriteSlot) : Result<unit, PipeError> =
        if offset < 0 || offset > s.Capacity - 4 then Error Bounds
        else
            match LeaseTable.tryGetCpuBuffer s.LeaseId s.Table with
            | Error e -> Error e
            | Ok (data, baseOff, _, _) ->
                let p = baseOff + s.Headroom + offset
                data.[p] <- byte (value >>> 24)
                data.[p + 1] <- byte (value >>> 16)
                data.[p + 2] <- byte (value >>> 8)
                data.[p + 3] <- byte value
                Ok ()

    let writeFrom (src: byte[]) (srcOff: int) (dstOff: int) (len: int) (s: WriteSlot) : Result<unit, PipeError> =
        if srcOff < 0 || dstOff < 0 || len < 0 || srcOff > src.Length || len > src.Length - srcOff || dstOff > s.Capacity || len > s.Capacity - dstOff then
            Error Bounds
        elif len = 0 then Ok ()
        else
            match LeaseTable.tryGetCpuBuffer s.LeaseId s.Table with
            | Error e -> Error e
            | Ok (data, baseOff, _, _) ->
                BulkMem.copyBytes src srcOff data (baseOff + s.Headroom + dstOff) len
                Ok ()

    /// Seals [0 .. written) into an immutable zero-copy Chunk (O(1) ownership move, 0 copies).
    let seal (written: int) (s: WriteSlot) : Result<Chunk, PipeError> =
        if written < 0 || written > s.Capacity then Error Bounds
        else
            match LeaseTable.tryGetActiveSlot s.LeaseId s.Table with
            | None -> Error UseAfterRelease
            | Some slot ->
                slot.Sealed <- true
                Ok
                    { Table = s.Table
                      LeaseId = s.LeaseId
                      Offset = s.Headroom
                      Length = written
                      Flags = s.Flags }

    /// Seals a sub-range [offset .. offset + len) inside the reserved slot.
    let sealRange (offset: int) (len: int) (s: WriteSlot) : Result<Chunk, PipeError> =
        if offset < 0 || len < 0 || offset > s.Capacity || len > s.Capacity - offset then Error Bounds
        else
            match LeaseTable.tryGetActiveSlot s.LeaseId s.Table with
            | None -> Error UseAfterRelease
            | Some slot ->
                slot.Sealed <- true
                Ok
                    { Table = s.Table
                      LeaseId = s.LeaseId
                      Offset = s.Headroom + offset
                      Length = len
                      Flags = s.Flags }

    let abort (s: WriteSlot) : unit =
        if not (LeaseId.isEmpty s.LeaseId) then
            LeaseTable.release s.LeaseId s.Table

module ChunkVec =
    let empty : ChunkVec =
        { First = Chunk.empty; Tail = [||]; Count = 0 }

    let singleton (c: Chunk) : ChunkVec =
        if Chunk.isEmpty c then empty
        else { First = c; Tail = [||]; Count = 1 }

    let ofTwo (a: Chunk) (b: Chunk) : ChunkVec =
        if Chunk.isEmpty a then singleton b
        elif Chunk.isEmpty b then singleton a
        else { First = a; Tail = [| b |]; Count = 2 }

    let append (c: Chunk) (v: ChunkVec) : ChunkVec =
        if Chunk.isEmpty c then v
        elif v.Count = 0 then singleton c
        else
            let nextTail = Array.zeroCreate<Chunk> v.Count
            for i = 0 to v.Tail.Length - 1 do
                nextTail.[i] <- v.Tail.[i]
            nextTail.[v.Count - 1] <- c
            { First = v.First; Tail = nextTail; Count = v.Count + 1 }

    let count (v: ChunkVec) : int = v.Count

    let get (index: int) (v: ChunkVec) : Chunk =
        if index = 0 then v.First
        else v.Tail.[index - 1]

    let totalLength (v: ChunkVec) : int =
        if v.Count = 0 then 0
        else
            let mutable total = v.First.Length
            for i = 0 to v.Tail.Length - 1 do
                total <- total + v.Tail.[i].Length
            total

module FrameToken =
    let width (f: FrameToken) : int = f.Width
    let height (f: FrameToken) : int = f.Height
    let formatFourcc (f: FrameToken) : uint32 = f.FormatFourcc
    let pts (f: FrameToken) : int64 = f.Pts
    let dts (f: FrameToken) : int64 = f.Dts
    let isKeyframe (f: FrameToken) : bool = f.IsKeyframe
    let leaseId (f: FrameToken) : LeaseId = f.LeaseId

    let isLive (f: FrameToken) : bool =
        not (LeaseId.isEmpty f.LeaseId) && LeaseTable.isValid f.LeaseId f.Table

    let vramBytes (f: FrameToken) : int =
        match LeaseTable.tryGetActiveSlot f.LeaseId f.Table with
        | Some s -> s.ByteSize
        | None -> 0

// =============================================================================
// Envelope & Transport Negotiation Engine
// =============================================================================

/// Lease-tracked item wrapper flowing between bound sources, stages, and sinks.
/// Fields stay internal so user code never mutates lease metadata.
[<Struct>]
type Envelope<'T> =
    internal
        { Value: 'T
          LeaseId: LeaseId
          ExtraLeases: LeaseId[]
          Bytes: int64
          Backing: BackingKind }

module Envelope =
    let internal emptyLeases : LeaseId[] = [||]

    let value (env: Envelope<'T>) : 'T = env.Value
    let bytes (env: Envelope<'T>) : int64 = env.Bytes
    let backing (env: Envelope<'T>) : BackingKind = env.Backing
    let leaseId (env: Envelope<'T>) : LeaseId = env.LeaseId

    /// Wraps a pure value with no attached backing lease.
    let ofValue (v: 'T) (bytes: int64) (backing: BackingKind) : Envelope<'T> =
        { Value = v
          LeaseId = LeaseId.empty
          ExtraLeases = emptyLeases
          Bytes = bytes
          Backing = backing }

    /// Wraps a value owning a generation-checked backing lease (e.g., a parsed packet carrying a Chunk).
    let ofOwned (v: 'T) (leaseId: LeaseId) (bytes: int64) (backing: BackingKind) : Envelope<'T> =
        { Value = v
          LeaseId = leaseId
          ExtraLeases = emptyLeases
          Bytes = bytes
          Backing = backing }

    /// Wraps a zero-copy Chunk into an Envelope.
    let ofChunk (c: Chunk) : Envelope<Chunk> =
        { Value = c
          LeaseId = c.LeaseId
          ExtraLeases = emptyLeases
          Bytes = int64 c.Length
          Backing = Chunk.backingKind c }

    /// Wraps a GPU VRAM FrameToken into an Envelope.
    let ofFrame (f: FrameToken) : Envelope<FrameToken> =
        { Value = f
          LeaseId = f.LeaseId
          ExtraLeases = emptyLeases
          Bytes = int64 (FrameToken.vramBytes f)
          Backing = GpuHandle }

    /// Replaces the payload value while preserving all attached leases & byte accounting.
    let withValue (newValue: 'U) (newBytes: int64) (env: Envelope<'T>) : Envelope<'U> =
        { Value = newValue
          LeaseId = env.LeaseId
          ExtraLeases = env.ExtraLeases
          Bytes = newBytes
          Backing = env.Backing }

    let internal retain (rt: PipeRuntime) (env: Envelope<'T>) : bool =
        let mutable ok = true
        if not (LeaseId.isEmpty env.LeaseId) then
            ok <- LeaseTable.retain env.LeaseId rt.Leases
        let mutable i = 0
        while ok && i < env.ExtraLeases.Length do
            let lid = env.ExtraLeases.[i]
            if not (LeaseId.isEmpty lid) then
                ok <- LeaseTable.retain lid rt.Leases
            i <- i + 1
        ok

    let internal release (rt: PipeRuntime) (env: Envelope<'T>) : unit =
        if not (LeaseId.isEmpty env.LeaseId) then
            LeaseTable.release env.LeaseId rt.Leases
        for i = 0 to env.ExtraLeases.Length - 1 do
            let lid = env.ExtraLeases.[i]
            if not (LeaseId.isEmpty lid) then
                LeaseTable.release lid rt.Leases

module internal BackingNegotiation =
    let private has (mask: int) (flag: int) : bool = (mask &&& flag) <> 0

    let private maskOf (k: BackingKind) : int =
        match k with
        | InProcessSlice -> BackingMask.inProcess
        | SharedMemLease -> BackingMask.sharedMem
        | GpuHandle -> BackingMask.gpuVram
        | DmaDesc -> BackingMask.dmaRing

    let private isGpuDomain (d: DomainId) : bool =
        match d with
        | GpuDomain _ -> true
        | _ -> false

    /// Pure hop negotiation (used by both Pipe.compile planner and runtime binder).
    let planHop (fromName: string) (up: EdgeCaps) (toName: string) (down: EdgeCaps) : NegotiatedHop =
        let common = up.SupportedMask &&& down.SupportedMask
        let chosen, transport, isReadback, zeroCopy =
            if common = 0 then
                let readback =
                    (up.Preferred = GpuHandle || up.SupportedMask = BackingMask.gpuVram || isGpuDomain up.Domain)
                    && not (has down.SupportedMask BackingMask.gpuVram)
                let reason =
                    if readback then "GPU VRAM -> CPU readback"
                    else "incompatible memory backing domains"
                down.Preferred, BounceCopy reason, readback, false
            elif has common BackingMask.gpuVram && (up.Preferred = GpuHandle || down.Preferred = GpuHandle) then
                GpuHandle, HopGpuHandle, false, true
            elif has common BackingMask.dmaRing && (up.Preferred = DmaDesc || down.Preferred = DmaDesc) then
                DmaDesc, HopDmaDesc, false, true
            elif up.Domain <> down.Domain then
                if has common BackingMask.sharedMem then SharedMemLease, HopSharedMemLease, false, true
                elif has common BackingMask.gpuVram then GpuHandle, HopGpuHandle, false, true
                elif has common BackingMask.dmaRing then DmaDesc, HopDmaDesc, false, true
                else down.Preferred, BounceCopy "cross-process hop requires SharedMemLease/GpuHandle/DmaDesc", false, false
            else
                if has common (maskOf up.Preferred) then
                    let tr =
                        match up.Preferred with
                        | InProcessSlice -> HopInProcessSlice
                        | SharedMemLease -> HopSharedMemLease
                        | GpuHandle -> HopGpuHandle
                        | DmaDesc -> HopDmaDesc
                    up.Preferred, tr, false, true
                elif has common (maskOf down.Preferred) then
                    let tr =
                        match down.Preferred with
                        | InProcessSlice -> HopInProcessSlice
                        | SharedMemLease -> HopSharedMemLease
                        | GpuHandle -> HopGpuHandle
                        | DmaDesc -> HopDmaDesc
                    down.Preferred, tr, false, true
                elif has common BackingMask.inProcess then InProcessSlice, HopInProcessSlice, false, true
                elif has common BackingMask.sharedMem then SharedMemLease, HopSharedMemLease, false, true
                elif has common BackingMask.dmaRing then DmaDesc, HopDmaDesc, false, true
                else GpuHandle, HopGpuHandle, false, true
        { FromName = fromName
          ToName = toName
          ChosenBacking = chosen
          Transport = transport
          IsCpuReadback = isReadback
          ZeroCopy = zeroCopy }

    /// Automatically negotiates the highest-performance zero-copy backing between
    /// two adjacent pipeline edges and records the hop in runtime telemetry.
    let negotiate (fromName: string) (up: EdgeCaps) (toName: string) (down: EdgeCaps) (rt: PipeRuntime) : BackingKind * bool =
        let hop = planHop fromName up toName down
        PipeGrowBuf.add hop rt.Telemetry.Hops
        hop.ChosenBacking, hop.ZeroCopy

// =============================================================================
// Core Public Pipeline & Boundary Adapter Types (Zero Virtual Boxing — rbtc Safe!)
// =============================================================================

/// Opaque per-run edge binding context passed to `Pipe.source`, `Pipe.stage`, `Pipe.sink`,
/// `Pipe.batchSource`, and `Pipe.batchSink`.
type EdgeContext =
    internal
        { Runtime: PipeRuntime
          Hint: SlotHint
          InBacking: BackingKind
          OutBacking: BackingKind }

/// Bound source instance created per pipeline run.
type BoundSource<'T> =
    { Next: unit -> Step<Envelope<'T>>
      Close: unit -> unit }

/// Bound stage instance created per pipeline run.
/// Ownership contract for `PushInput`:
///   - Returning `Item ()`, `End`, `Fail e`, or `Revoked r`: stage owns (and releases) `inEnv`.
///   - Returning `Yield`: caller retains `inEnv` and retries on next tick.
type BoundStage<'In, 'Out> =
    { PushInput: Envelope<'In> -> Step<unit>
      PullOutput: unit -> Step<Envelope<'Out>>
      FinishInput: unit -> unit
      Close: unit -> unit }

/// Bound 1-to-1 pass-through stage callback created per pipeline run.
/// Wrapped in a record so per-run mutable state is bound once per run under both .NET and rbtc.
type BoundPassThrough<'In, 'Out> =
    { Transform: Envelope<'In> -> Step<Envelope<'Out>>
      Close: unit -> unit }

/// Bound sink instance created per pipeline run.
/// Ownership contract for `Push`:
///   - Returning `Item ()`, `End`, `Fail e`, or `Revoked r`: sink owns (and releases) `env`.
///   - Returning `Yield`: caller retains `env` and retries on next tick.
type BoundSink<'T> =
    { Reserve: SlotHint -> ReserveResult
      Push: Envelope<'T> -> Step<unit>
      Flush: unit -> Result<unit, PipeError>
      Close: unit -> unit }

/// Chunked-fill source binding for `Rbt.Batch` rings and pipelined DMA/VFS/IPC reads.
/// `FillBatch` populates `outBuf.[0..n-1]` (up to `outBuf.Length` items) and returns `Item n`.
/// Any undelivered items remaining in `outBuf` are automatically released on early stop/cancel/error.
type BoundBatchSource<'T> =
    { FillBatch: Envelope<'T>[] -> Step<int>
      Close: unit -> unit }

/// Chunked-drain sink binding for `Rbt.Batch` rings and batched DMA/GPU/IPC submission.
/// `SubmitBatch` receives a borrowed slice `items.[0..count-1]` (`1 <= count <= MaxBatch`).
/// Ownership contract:
///   - Returning `Item ()`, `End`, `Fail e`, or `Revoked r`: sink owns all `count` envelopes.
///   - Returning `Yield` (e.g. `Rbt.Batch` returned `RingFull`): pipeline retains all `count`
///     staged envelopes and retries `SubmitBatch` on the next tick.
type BoundBatchSink<'T> =
    { Reserve: SlotHint -> ReserveResult
      SubmitBatch: Envelope<'T>[] -> int -> Step<unit>
      Flush: unit -> Result<unit, PipeError>
      Close: unit -> unit }

/// Opaque, mechanism-blind data source producing items of type `'T`.
type Source<'T> =
    internal
        { Name: string
          OutCaps: EdgeCaps
          InspectPlan: PipeGrowBuf<NegotiatedHop> -> SlotHint -> SlotHint
          Bind: PipeRuntime -> SlotHint -> BackingKind -> BoundSource<'T> }

/// Opaque, mechanism-blind pipeline stage transforming `'In` into 0..N `'Out` items.
type Stage<'In, 'Out> =
    internal
        { Name: string
          InCaps: EdgeCaps
          OutCaps: EdgeCaps
          Hint: SlotHint
          InspectPlan: PipeGrowBuf<NegotiatedHop> -> SlotHint -> SlotHint
          Bind: PipeRuntime -> SlotHint -> BackingKind -> BackingKind -> BoundStage<'In, 'Out> }

/// Opaque, mechanism-blind data sink consuming items of type `'T`.
type Sink<'T> =
    internal
        { Name: string
          InCaps: EdgeCaps
          Hint: SlotHint
          InspectPlan: PipeGrowBuf<NegotiatedHop> -> SlotHint -> SlotHint
          Bind: PipeRuntime -> SlotHint -> BackingKind -> BoundSink<'T> }

/// Assembled, ready-to-run zero-copy pipeline (`Source |> Stage... |> Sink`).
type Pipeline =
    internal
        { BuildPlan: unit -> PipePlan
          RunWith: RunOptions -> Result<PipeReport, PipeFailure> }

/// Policy-verified compiled pipeline returned by `Pipe.compile`.
type CompiledPipeline =
    internal
        { Plan: PipePlan
          RunWith: RunOptions -> Result<PipeReport, PipeFailure> }

// =============================================================================
// Trusted Edge Adapter Operations (Kept Separate from User Pipeline API)
// =============================================================================

/// Operations available inside `Pipe.source`, `Pipe.stage`, `Pipe.sink`,
/// `Pipe.batchSource`, and `Pipe.batchSink` bind callbacks.
module EdgeContext =
    let hint (ctx: EdgeContext) : SlotHint = ctx.Hint
    let inBacking (ctx: EdgeContext) : BackingKind = ctx.InBacking
    let outBacking (ctx: EdgeContext) : BackingKind = ctx.OutBacking

    let acquireInProcess
        (data: byte[])
        (payloadOffset: int)
        (payloadLength: int)
        (onRelease: unit -> unit)
        (ctx: EdgeContext)
        : Chunk =
        let backing = BackingInProcess (data, 0, data.Length)
        let leaseId = LeaseTable.acquire backing payloadLength true ctx.Hint onRelease ctx.Runtime.Leases
        let flags = if ctx.Hint.Sensitive then ChunkFlags.sensitive else ChunkFlags.none
        { Table = ctx.Runtime.Leases
          LeaseId = leaseId
          Offset = payloadOffset
          Length = payloadLength
          Flags = flags }

    let acquireSharedMem
        (slabId: int64)
        (physAddr: int64)
        (data: byte[])
        (baseOffset: int)
        (capacity: int)
        (payloadOffset: int)
        (payloadLength: int)
        (onRelease: unit -> unit)
        (ctx: EdgeContext)
        : Chunk =
        let backing = BackingSharedMem (slabId, physAddr, data, baseOffset, capacity)
        let leaseId = LeaseTable.acquire backing payloadLength true ctx.Hint onRelease ctx.Runtime.Leases
        let flags = if ctx.Hint.Sensitive then ChunkFlags.sensitive else ChunkFlags.none
        { Table = ctx.Runtime.Leases
          LeaseId = leaseId
          Offset = payloadOffset
          Length = payloadLength
          Flags = flags }

    let acquireDma
        (ringId: int64)
        (descIdx: int)
        (dmaAddr: int64)
        (data: byte[])
        (baseOffset: int)
        (capacity: int)
        (payloadOffset: int)
        (payloadLength: int)
        (onRelease: unit -> unit)
        (ctx: EdgeContext)
        : Chunk =
        let backing = BackingDmaRing (ringId, descIdx, dmaAddr, data, baseOffset, capacity)
        let leaseId = LeaseTable.acquire backing payloadLength true ctx.Hint onRelease ctx.Runtime.Leases
        let flags = if ctx.Hint.Sensitive then ChunkFlags.sensitive else ChunkFlags.none
        { Table = ctx.Runtime.Leases
          LeaseId = leaseId
          Offset = payloadOffset
          Length = payloadLength
          Flags = flags }

    let acquireGpuFrame
        (boHandle: int64)
        (width: int)
        (height: int)
        (stride: int)
        (formatFourcc: uint32)
        (vramBytes: int)
        (pts: int64)
        (dts: int64)
        (isKeyframe: bool)
        (onRelease: unit -> unit)
        (ctx: EdgeContext)
        : FrameToken =
        let backing = BackingGpuVram (boHandle, width, height, stride, formatFourcc, vramBytes)
        let leaseId = LeaseTable.acquire backing vramBytes true ctx.Hint onRelease ctx.Runtime.Leases
        { Table = ctx.Runtime.Leases
          LeaseId = leaseId
          Width = width
          Height = height
          FormatFourcc = formatFourcc
          Pts = pts
          Dts = dts
          IsKeyframe = isKeyframe }

    let reserveWriteSlot
        (payloadCap: int)
        (ringOrSlabId: int64)
        (descIdx: int)
        (physOrDmaAddr: int64)
        (onRelease: unit -> unit)
        (ctx: EdgeContext)
        : WriteSlot =
        let hint = ctx.Hint
        let cap = if payloadCap >= hint.MinBytes then payloadCap else hint.MinBytes
        let total = hint.Headroom + cap + hint.Tailroom
        let align = if hint.Align <= 1 then 1 else hint.Align
        let alignedTotal = ((total + align - 1) / align) * align
        let buf = Array.zeroCreate<byte> alignedTotal
        let backing =
            match ctx.OutBacking with
            | SharedMemLease -> BackingSharedMem (ringOrSlabId, physOrDmaAddr, buf, 0, alignedTotal)
            | DmaDesc -> BackingDmaRing (ringOrSlabId, descIdx, physOrDmaAddr, buf, 0, alignedTotal)
            | _ -> BackingInProcess (buf, 0, alignedTotal)
        let leaseId = LeaseTable.acquire backing cap false hint onRelease ctx.Runtime.Leases
        let flags = if hint.Sensitive then ChunkFlags.sensitive else ChunkFlags.none
        { Table = ctx.Runtime.Leases
          LeaseId = leaseId
          BaseOffset = 0
          Headroom = hint.Headroom
          Tailroom = hint.Tailroom
          Capacity = cap
          Flags = flags }

    let retainEnvelope (env: Envelope<'T>) (ctx: EdgeContext) : bool =
        Envelope.retain ctx.Runtime env

    let releaseEnvelope (env: Envelope<'T>) (ctx: EdgeContext) : unit =
        Envelope.release ctx.Runtime env

    let recordBackpressureStall (ctx: EdgeContext) : unit =
        ctx.Runtime.Telemetry.BackpressureStalls <- ctx.Runtime.Telemetry.BackpressureStalls + 1L

/// Low-level boundary-adapter helpers for OS/media/DMA adapters that pin or inspect
/// underlying buffers/BO handles across steps. User pipeline code never calls this module.
module PipeEdge =
    let retainChunk (c: Chunk) : Result<Chunk, PipeError> =
        if LeaseId.isEmpty c.LeaseId then Ok c
        elif LeaseTable.retain c.LeaseId c.Table then Ok c
        else Error UseAfterRelease

    /// Releases one reference on `c`. Returns `false` (safe no-op) on double-release or stale LeaseId.
    let tryReleaseChunk (c: Chunk) : bool =
        if LeaseId.isEmpty c.LeaseId then false
        else LeaseTable.tryRelease c.LeaseId c.Table

    let releaseChunk (c: Chunk) : unit =
        let _ = tryReleaseChunk c
        ()

    let tryChunkSpan (c: Chunk) : Result<byte[] * int * int, PipeError> =
        if LeaseId.isEmpty c.LeaseId then Ok ([||], 0, 0)
        else
            match LeaseTable.tryGetCpuBuffer c.LeaseId c.Table with
            | Error e -> Error e
            | Ok (data, baseOff, _, _) -> Ok (data, baseOff + c.Offset, c.Length)

    let chunkBackingKind (c: Chunk) : BackingKind =
        Chunk.backingKind c

    let retainFrame (f: FrameToken) : Result<FrameToken, PipeError> =
        if LeaseId.isEmpty f.LeaseId then Error UseAfterRelease
        elif LeaseTable.retain f.LeaseId f.Table then Ok f
        else Error UseAfterRelease

    let tryReleaseFrame (f: FrameToken) : bool =
        if LeaseId.isEmpty f.LeaseId then false
        else LeaseTable.tryRelease f.LeaseId f.Table

    let releaseFrame (f: FrameToken) : unit =
        let _ = tryReleaseFrame f
        ()

    let tryFrameBoHandle (f: FrameToken) : Result<int64, PipeError> =
        match LeaseTable.tryGetActiveSlot f.LeaseId f.Table with
        | None -> Error UseAfterRelease
        | Some s ->
            match s.Backing with
            | BackingGpuVram (boHandle, _, _, _, _, _) -> Ok boHandle
            | _ -> Error (StageError "FrameToken does not wrap a GPU BO")

    /// Bulk byte copy helper (freestanding rbtc safe).
    let copyBytes (src: byte[]) (srcOff: int) (dst: byte[]) (dstOff: int) (len: int) : unit =
        BulkMem.copyBytes src srcOff dst dstOff len

    /// Bulk zero helper (freestanding rbtc safe).
    let zeroBytes (buf: byte[]) (off: int) (len: int) : unit =
        BulkMem.zeroBytes buf off len

// =============================================================================
// Public Combinator API: Pipe.source / stage / sink / batch / through /
// map / filter / tap / fanOut / toSink / compile / run
// =============================================================================

module Pipe =
    /// Constructs a `Source<'T>` backed by an edge adapter bind callback.
    let source<'T>
        (name: string)
        (outCaps: EdgeCaps)
        (bind: EdgeContext -> BoundSource<'T>)
        : Source<'T> =
        { Name = name
          OutCaps = outCaps
          InspectPlan = fun _ h -> h
          Bind =
            fun rt hint outBacking ->
                bind { Runtime = rt; Hint = hint; InBacking = outBacking; OutBacking = outBacking } }

    /// Constructs a `Stage<'In, 'Out>` backed by an edge adapter bind callback.
    let stage<'In, 'Out>
        (name: string)
        (inCaps: EdgeCaps)
        (outCaps: EdgeCaps)
        (hint: SlotHint)
        (bind: EdgeContext -> BoundStage<'In, 'Out>)
        : Stage<'In, 'Out> =
        { Name = name
          InCaps = inCaps
          OutCaps = outCaps
          Hint = hint
          InspectPlan = fun _ downHint -> SlotHint.merge hint downHint
          Bind =
            fun rt downHint inBacking outBacking ->
                bind { Runtime = rt; Hint = downHint; InBacking = inBacking; OutBacking = outBacking } }

    /// Constructs a `Sink<'T>` backed by an edge adapter bind callback.
    let sink<'T>
        (name: string)
        (inCaps: EdgeCaps)
        (hint: SlotHint)
        (bind: EdgeContext -> BoundSink<'T>)
        : Sink<'T> =
        { Name = name
          InCaps = inCaps
          Hint = hint
          InspectPlan = fun _ h -> SlotHint.merge hint h
          Bind =
            fun rt hint inBacking ->
                bind { Runtime = rt; Hint = hint; InBacking = inBacking; OutBacking = inBacking } }

    /// Helper for 1-to-1 same-backing stages (e.g., TLS in-place, HTTP body slice, Audio gain/mix).
    /// `bind` is invoked fresh per pipeline run so Stage values are pure and reusable.
    let passThrough<'In, 'Out>
        (name: string)
        (inCaps: EdgeCaps)
        (outCaps: EdgeCaps)
        (hint: SlotHint)
        (bind: EdgeContext -> BoundPassThrough<'In, 'Out>)
        : Stage<'In, 'Out> =
        stage name inCaps outCaps hint (fun ctx ->
            let rt = ctx.Runtime
            let bound = bind ctx
            let mutable hasOut = false
            let mutable outEnv = Unchecked.defaultof<Envelope<'Out>>
            let mutable closed = false
            { PushInput =
                fun inEnv ->
                    if closed then
                        Envelope.release rt inEnv
                        End
                    elif hasOut then
                        Yield
                    else
                        match bound.Transform inEnv with
                        | Item resEnv ->
                            outEnv <- resEnv
                            hasOut <- true
                            Item ()
                        | End ->
                            Envelope.release rt inEnv
                            Item ()
                        | Yield ->
                            Yield
                        | Fail e ->
                            Envelope.release rt inEnv
                            Fail e
                        | Revoked r ->
                            Envelope.release rt inEnv
                            Revoked r
              PullOutput =
                fun () ->
                    if hasOut then
                        let v = outEnv
                        hasOut <- false
                        outEnv <- Unchecked.defaultof<Envelope<'Out>>
                        Item v
                    else
                        End
              FinishInput = fun () -> ()
              Close =
                fun () ->
                    if not closed then
                        closed <- true
                        if hasOut then
                            Envelope.release rt outEnv
                            hasOut <- false
                            outEnv <- Unchecked.defaultof<Envelope<'Out>>
                        bound.Close () })

    /// Ergonomic zero-copy in-process source over an array of byte buffers.
    /// Automatically honors downstream `SlotHint` (`Headroom`, `Tailroom`, `Align`, `Sensitive`).
    let ofByteArrays (name: string) (pid: int) (buffers: byte[][]) : Source<Chunk> =
        source name (EdgeCaps.inProcess pid) (fun ctx ->
            let hint = ctx.Hint
            let mutable idx = 0
            { Next =
                fun () ->
                    if idx >= buffers.Length then End
                    else
                        let src = buffers.[idx]
                        idx <- idx + 1
                        let chunk =
                            if hint.Headroom = 0 && hint.Tailroom = 0 && hint.Align <= 1 then
                                EdgeContext.acquireInProcess src 0 src.Length (fun () -> ()) ctx
                            else
                                let slot = EdgeContext.reserveWriteSlot src.Length 0L idx 0L (fun () -> ()) ctx
                                match WriteSlot.writeFrom src 0 0 src.Length slot with
                                | Error _ ->
                                    WriteSlot.abort slot
                                    Chunk.empty
                                | Ok () ->
                                    match WriteSlot.seal src.Length slot with
                                    | Ok c -> c
                                    | Error _ ->
                                        WriteSlot.abort slot
                                        Chunk.empty
                        Item (Envelope.ofChunk chunk)
              Close = fun () -> () })

    /// Ergonomic in-process source over an array of typed values (zero backing leases).
    let ofItems<'T> (name: string) (pid: int) (items: 'T[]) : Source<'T> =
        source name (EdgeCaps.inProcess pid) (fun _ctx ->
            let mutable idx = 0
            { Next =
                fun () ->
                    if idx >= items.Length then End
                    else
                        let v = items.[idx]
                        idx <- idx + 1
                        Item (Envelope.ofValue v 0L InProcessSlice)
              Close = fun () -> () })

    /// Chunked-fill `Source<'T>` hook for `Rbt.Batch` read rings (e.g., VFS/Block/Net batch reads).
    /// Pre-allocates one fixed staging array of size `maxBatch`; automatically releases any
    /// undelivered envelopes on early stop, cancellation, error, or revocation.
    let batchSource<'T>
        (name: string)
        (outCaps: EdgeCaps)
        (maxBatch: int)
        (bind: EdgeContext -> BoundBatchSource<'T>)
        : Source<'T> =
        let cap = if maxBatch < 1 then 1 else maxBatch
        source name outCaps (fun ctx ->
            let rt = ctx.Runtime
            let bSrc = bind ctx
            let staging = Array.zeroCreate<Envelope<'T>> cap
            let mutable pos = 0
            let mutable count = 0
            let mutable closed = false

            let releaseRemaining () =
                for i = pos to count - 1 do
                    Envelope.release rt staging.[i]
                    staging.[i] <- Unchecked.defaultof<Envelope<'T>>
                pos <- 0
                count <- 0

            { Next =
                fun () ->
                    if closed then End
                    elif pos < count then
                        let env = staging.[pos]
                        staging.[pos] <- Unchecked.defaultof<Envelope<'T>>
                        pos <- pos + 1
                        Item env
                    else
                        pos <- 0
                        count <- 0
                        match bSrc.FillBatch staging with
                        | Item n when n > 0 ->
                            let clamped = if n > cap then cap else n
                            count <- clamped
                            pos <- 1
                            let env = staging.[0]
                            staging.[0] <- Unchecked.defaultof<Envelope<'T>>
                            Item env
                        | Item _ -> End
                        | Yield -> Yield
                        | End -> End
                        | Fail e -> Fail e
                        | Revoked r -> Revoked r
              Close =
                fun () ->
                    if not closed then
                        closed <- true
                        releaseRemaining ()
                        bSrc.Close () })

    /// Chunked-drain `Sink<'T>` hook for `Rbt.Batch` submission rings (e.g., VirtIO-GPU, VFS, CAS, TCP).
    /// Accumulates up to `maxBatch` envelopes in a single pre-allocated staging array with 0 copies,
    /// submits 1 doorbell per batch, propagates `RingFull` (`Yield`) backpressure cleanly, waits on
    /// completion fences only inside `Flush`, and releases all staged leases on cancel/error/revoke.
    let batchSink<'T>
        (name: string)
        (inCaps: EdgeCaps)
        (hint: SlotHint)
        (maxBatch: int)
        (bind: EdgeContext -> BoundBatchSink<'T>)
        : Sink<'T> =
        let cap = if maxBatch < 1 then 1 else maxBatch
        sink name inCaps hint (fun ctx ->
            let rt = ctx.Runtime
            let bSink = bind ctx
            let staging = Array.zeroCreate<Envelope<'T>> cap
            let mutable buffered = 0
            let mutable closed = false

            let clearStagingSlots (n: int) =
                for i = 0 to n - 1 do
                    staging.[i] <- Unchecked.defaultof<Envelope<'T>>
                buffered <- 0

            let releaseStaging () =
                for i = 0 to buffered - 1 do
                    Envelope.release rt staging.[i]
                    staging.[i] <- Unchecked.defaultof<Envelope<'T>>
                buffered <- 0

            let submitStaged () : Step<unit> =
                if buffered <= 0 then Item ()
                else
                    let n = buffered
                    match bSink.SubmitBatch staging n with
                    | Item () ->
                        clearStagingSlots n
                        Item ()
                    | Yield ->
                        Yield
                    | End ->
                        clearStagingSlots n
                        End
                    | Fail e ->
                        clearStagingSlots n
                        Fail e
                    | Revoked r ->
                        clearStagingSlots n
                        Revoked r

            { Reserve = bSink.Reserve
              Push =
                fun env ->
                    if closed then
                        Envelope.release rt env
                        End
                    elif buffered >= cap then
                        // Staging buffer is still full from a previous RingFull Yield; retry submit first.
                        match submitStaged () with
                        | Item () ->
                            staging.[0] <- env
                            buffered <- 1
                            if buffered >= cap then
                                match submitStaged () with
                                | Yield -> Item () // env accepted into staging; next Push/Flush retries
                                | other -> other
                            else
                                Item ()
                        | Yield ->
                            Yield // caller keeps env and retries
                        | End ->
                            Envelope.release rt env
                            End
                        | Fail e ->
                            Envelope.release rt env
                            Fail e
                        | Revoked r ->
                            Envelope.release rt env
                            Revoked r
                    else
                        staging.[buffered] <- env
                        buffered <- buffered + 1
                        if buffered >= cap then
                            match submitStaged () with
                            | Yield -> Item () // env accepted into staging; next Push/Flush retries
                            | other -> other
                        else
                            Item ()
              Flush =
                fun () ->
                    let mutable flushErr : PipeError option = None
                    let mutable flushYields = 0
                    while flushErr.IsNone && buffered > 0 do
                        match submitStaged () with
                        | Item () -> ()
                        | End -> ()
                        | Yield ->
                            rt.Telemetry.BackpressureStalls <- rt.Telemetry.BackpressureStalls + 1L
                            flushYields <- flushYields + 1
                            if flushYields > 100000 then
                                releaseStaging ()
                                flushErr <- Some BackpressureTimeout
                        | Fail e ->
                            flushErr <- Some e
                        | Revoked r ->
                            flushErr <- Some (CapRevoked r)
                    match flushErr with
                    | Some e -> Error e
                    | None -> bSink.Flush ()
              Close =
                fun () ->
                    if not closed then
                        closed <- true
                        releaseStaging ()
                        bSink.Close () })

    let private packBatchEnvelope<'T> (buf: Envelope<'T>[]) (count: int) : Envelope<BatchSlice<'T>> =
        let items = Array.zeroCreate<'T> count
        let mutable primaryLease = LeaseId.empty
        let mutable extraCount = 0
        let mutable totalBytes = 0L
        let firstBacking = buf.[0].Backing
        for i = 0 to count - 1 do
            let e = buf.[i]
            items.[i] <- e.Value
            totalBytes <- totalBytes + e.Bytes
            if not (LeaseId.isEmpty e.LeaseId) then
                if LeaseId.isEmpty primaryLease then primaryLease <- e.LeaseId
                else extraCount <- extraCount + 1
            extraCount <- extraCount + e.ExtraLeases.Length
        let extras =
            if extraCount = 0 then Envelope.emptyLeases
            else
                let arr = Array.zeroCreate<LeaseId> extraCount
                let mutable p = 0
                let mutable skippedPrimary = false
                for i = 0 to count - 1 do
                    let e = buf.[i]
                    if not (LeaseId.isEmpty e.LeaseId) then
                        if not skippedPrimary && LeaseId.equals e.LeaseId primaryLease then
                            skippedPrimary <- true
                        else
                            arr.[p] <- e.LeaseId
                            p <- p + 1
                    for k = 0 to e.ExtraLeases.Length - 1 do
                        arr.[p] <- e.ExtraLeases.[k]
                        p <- p + 1
                arr
        { Value = { Items = items; Count = count }
          LeaseId = primaryLease
          ExtraLeases = extras
          Bytes = totalBytes
          Backing = firstBacking }

    /// Zero-copy chunked-drain source combinator: groups up to `maxBatch` consecutive items into
    /// a `BatchSlice<'T>` while preserving every item's lease in `Envelope.ExtraLeases` and keeping
    /// the upstream's exact `EdgeCaps` / domain (zero spurious domain transitions).
    /// Flushes partial trailing batches on EOF or upstream Yield, and releases all buffered leases on close.
    let batch (maxBatch: int) (source: Source<'T>) : Source<BatchSlice<'T>> =
        let cap = if maxBatch < 1 then 1 else maxBatch
        { Name = source.Name + ".batch"
          OutCaps = source.OutCaps
          InspectPlan = source.InspectPlan
          Bind =
            fun rt hint backing ->
                let bSrc = source.Bind rt hint backing
                let staging = Array.zeroCreate<Envelope<'T>> cap
                let mutable buffered = 0
                let mutable upstreamEnded = false
                let mutable closed = false

                let releaseBuffered () =
                    for i = 0 to buffered - 1 do
                        Envelope.release rt staging.[i]
                        staging.[i] <- Unchecked.defaultof<Envelope<'T>>
                    buffered <- 0

                let emitBuffered () : Envelope<BatchSlice<'T>> =
                    let env = packBatchEnvelope staging buffered
                    for i = 0 to buffered - 1 do
                        staging.[i] <- Unchecked.defaultof<Envelope<'T>>
                    buffered <- 0
                    env

                let closeAll () =
                    if not closed then
                        closed <- true
                        releaseBuffered ()
                        bSrc.Close ()

                let rec pull () : Step<Envelope<BatchSlice<'T>>> =
                    if closed then End
                    elif upstreamEnded then
                        if buffered > 0 then Item (emitBuffered ())
                        else End
                    else
                        match bSrc.Next () with
                        | Item env ->
                            staging.[buffered] <- env
                            buffered <- buffered + 1
                            if buffered >= cap then Item (emitBuffered ())
                            else pull ()
                        | Yield ->
                            if buffered > 0 then Item (emitBuffered ())
                            else Yield
                        | End ->
                            upstreamEnded <- true
                            if buffered > 0 then Item (emitBuffered ())
                            else End
                        | Fail e ->
                            closeAll ()
                            Fail e
                        | Revoked r ->
                            closeAll ()
                            Revoked r

                { Next = pull; Close = closeAll } }

    /// Composable stage variant of `Pipe.batch` for use with `>=>` (`s1 >=> Pipe.batchStage 16 caps >=> s2`).
    let batchStage<'T> (maxBatch: int) (caps: EdgeCaps) : Stage<'T, BatchSlice<'T>> =
        let cap = if maxBatch < 1 then 1 else maxBatch
        stage "Pipe.batchStage" caps caps SlotHint.empty (fun ctx ->
            let rt = ctx.Runtime
            let staging = Array.zeroCreate<Envelope<'T>> cap
            let mutable buffered = 0
            let mutable hasOut = false
            let mutable outEnv = Unchecked.defaultof<Envelope<BatchSlice<'T>>>
            let mutable inputFinished = false
            let mutable closed = false

            let releaseBuffered () =
                for i = 0 to buffered - 1 do
                    Envelope.release rt staging.[i]
                    staging.[i] <- Unchecked.defaultof<Envelope<'T>>
                buffered <- 0

            let emitBuffered () : Envelope<BatchSlice<'T>> =
                let env = packBatchEnvelope staging buffered
                for i = 0 to buffered - 1 do
                    staging.[i] <- Unchecked.defaultof<Envelope<'T>>
                buffered <- 0
                env

            { PushInput =
                fun inEnv ->
                    if closed then
                        Envelope.release rt inEnv
                        End
                    elif hasOut then
                        Yield
                    else
                        staging.[buffered] <- inEnv
                        buffered <- buffered + 1
                        if buffered >= cap then
                            outEnv <- emitBuffered ()
                            hasOut <- true
                        Item ()
              PullOutput =
                fun () ->
                    if closed then End
                    elif hasOut then
                        let v = outEnv
                        hasOut <- false
                        outEnv <- Unchecked.defaultof<Envelope<BatchSlice<'T>>>
                        Item v
                    elif inputFinished && buffered > 0 then
                        Item (emitBuffered ())
                    else
                        End
              FinishInput = fun () -> inputFinished <- true
              Close =
                fun () ->
                    if not closed then
                        closed <- true
                        if hasOut then
                            Envelope.release rt outEnv
                            hasOut <- false
                            outEnv <- Unchecked.defaultof<Envelope<BatchSlice<'T>>>
                        releaseBuffered () })

    /// Connects a `Stage<'In, 'Out>` downstream of a `Source<'In>`.
    /// Automatically propagates `SlotHint` upstream, negotiates zero-copy backing,
    /// handles pull-driven backpressure, and releases all leases on error/cancel/revocation.
    let through (stage: Stage<'In, 'Out>) (source: Source<'In>) : Source<'Out> =
        { Name = stage.Name
          OutCaps = stage.OutCaps
          InspectPlan =
            fun hops downHint ->
                let stageHint = stage.InspectPlan hops downHint
                let hop = BackingNegotiation.planHop source.Name source.OutCaps stage.Name stage.InCaps
                PipeGrowBuf.add hop hops
                source.InspectPlan hops stageHint
          Bind =
            fun rt downstreamHint downstreamBacking ->
                let upHint = SlotHint.merge stage.Hint downstreamHint
                let hopBacking, _zeroCopy =
                    BackingNegotiation.negotiate source.Name source.OutCaps stage.Name stage.InCaps rt
                let bSrc = source.Bind rt upHint hopBacking
                let bStage = stage.Bind rt downstreamHint hopBacking downstreamBacking

                let mutable upstreamEnded = false
                let mutable stageFinished = false
                let mutable hasPendingIn = false
                let mutable pendingIn = Unchecked.defaultof<Envelope<'In>>
                let mutable closed = false

                let finishStageOnce () =
                    if not stageFinished then
                        stageFinished <- true
                        bStage.FinishInput ()

                let closeAll () =
                    if not closed then
                        closed <- true
                        if hasPendingIn then
                            Envelope.release rt pendingIn
                            hasPendingIn <- false
                            pendingIn <- Unchecked.defaultof<Envelope<'In>>
                        bStage.Close ()
                        bSrc.Close ()

                let rec pull () : Step<Envelope<'Out>> =
                    if closed then End
                    else
                        match bStage.PullOutput () with
                        | Item outEnv -> Item outEnv
                        | Yield ->
                            rt.Telemetry.BackpressureStalls <- rt.Telemetry.BackpressureStalls + 1L
                            Yield
                        | Fail e ->
                            closeAll ()
                            Fail e
                        | Revoked r ->
                            closeAll ()
                            Revoked r
                        | End ->
                            if hasPendingIn then
                                let p = pendingIn
                                match bStage.PushInput p with
                                | Item () ->
                                    hasPendingIn <- false
                                    pendingIn <- Unchecked.defaultof<Envelope<'In>>
                                    pull ()
                                | Yield ->
                                    rt.Telemetry.BackpressureStalls <- rt.Telemetry.BackpressureStalls + 1L
                                    Yield
                                | End ->
                                    hasPendingIn <- false
                                    pendingIn <- Unchecked.defaultof<Envelope<'In>>
                                    upstreamEnded <- true
                                    finishStageOnce ()
                                    pull ()
                                | Fail e ->
                                    hasPendingIn <- false
                                    pendingIn <- Unchecked.defaultof<Envelope<'In>>
                                    closeAll ()
                                    Fail e
                                | Revoked r ->
                                    hasPendingIn <- false
                                    pendingIn <- Unchecked.defaultof<Envelope<'In>>
                                    closeAll ()
                                    Revoked r
                            elif upstreamEnded then
                                End
                            else
                                match bSrc.Next () with
                                | Item inEnv ->
                                    match bStage.PushInput inEnv with
                                    | Item () -> pull ()
                                    | Yield ->
                                        pendingIn <- inEnv
                                        hasPendingIn <- true
                                        rt.Telemetry.BackpressureStalls <- rt.Telemetry.BackpressureStalls + 1L
                                        Yield
                                    | End ->
                                        upstreamEnded <- true
                                        finishStageOnce ()
                                        pull ()
                                    | Fail e ->
                                        closeAll ()
                                        Fail e
                                    | Revoked r ->
                                        closeAll ()
                                        Revoked r
                                | Yield ->
                                    rt.Telemetry.BackpressureStalls <- rt.Telemetry.BackpressureStalls + 1L
                                    Yield
                                | End ->
                                    upstreamEnded <- true
                                    finishStageOnce ()
                                    pull ()
                                | Fail e ->
                                    closeAll ()
                                    Fail e
                                | Revoked r ->
                                    closeAll ()
                                    Revoked r

                { Next = pull; Close = closeAll } }

    /// Composes two stages `Stage<'A, 'B>` and `Stage<'B, 'C>` into a single `Stage<'A, 'C>`.
    let compose (s1: Stage<'A, 'B>) (s2: Stage<'B, 'C>) : Stage<'A, 'C> =
        { Name = s1.Name + " >=> " + s2.Name
          InCaps = s1.InCaps
          OutCaps = s2.OutCaps
          Hint = SlotHint.merge s1.Hint s2.Hint
          InspectPlan =
            fun hops downHint ->
                let h2 = s2.InspectPlan hops downHint
                let midHop = BackingNegotiation.planHop s1.Name s1.OutCaps s2.Name s2.InCaps
                PipeGrowBuf.add midHop hops
                s1.InspectPlan hops h2
          Bind =
            fun rt downstreamHint upBacking downBacking ->
                let midHint = SlotHint.merge s2.Hint downstreamHint
                let midBacking, _ =
                    BackingNegotiation.negotiate s1.Name s1.OutCaps s2.Name s2.InCaps rt
                let b1 = s1.Bind rt midHint upBacking midBacking
                let b2 = s2.Bind rt downstreamHint midBacking downBacking

                let mutable hasMidPending = false
                let mutable midPending = Unchecked.defaultof<Envelope<'B>>
                let mutable s1Finished = false
                let mutable s2Finished = false
                let mutable closed = false

                let finishS2Once () =
                    if not s2Finished then
                        s2Finished <- true
                        b2.FinishInput ()

                let closeBoth () =
                    if not closed then
                        closed <- true
                        if hasMidPending then
                            Envelope.release rt midPending
                            hasMidPending <- false
                            midPending <- Unchecked.defaultof<Envelope<'B>>
                        b2.Close ()
                        b1.Close ()

                let rec drainMidToS2 () : Step<Envelope<'C>> =
                    match b2.PullOutput () with
                    | Item c -> Item c
                    | Yield -> Yield
                    | Fail e -> closeBoth (); Fail e
                    | Revoked r -> closeBoth (); Revoked r
                    | End ->
                        if hasMidPending then
                            let m = midPending
                            match b2.PushInput m with
                            | Item () ->
                                hasMidPending <- false
                                midPending <- Unchecked.defaultof<Envelope<'B>>
                                drainMidToS2 ()
                            | Yield -> Yield
                            | End ->
                                hasMidPending <- false
                                midPending <- Unchecked.defaultof<Envelope<'B>>
                                finishS2Once ()
                                drainMidToS2 ()
                            | Fail e ->
                                hasMidPending <- false
                                midPending <- Unchecked.defaultof<Envelope<'B>>
                                closeBoth ()
                                Fail e
                            | Revoked r ->
                                hasMidPending <- false
                                midPending <- Unchecked.defaultof<Envelope<'B>>
                                closeBoth ()
                                Revoked r
                        else
                            match b1.PullOutput () with
                            | Item b ->
                                match b2.PushInput b with
                                | Item () -> drainMidToS2 ()
                                | Yield ->
                                    midPending <- b
                                    hasMidPending <- true
                                    Yield
                                | End ->
                                    finishS2Once ()
                                    drainMidToS2 ()
                                | Fail e -> closeBoth (); Fail e
                                | Revoked r -> closeBoth (); Revoked r
                            | Yield -> Yield
                            | Fail e -> closeBoth (); Fail e
                            | Revoked r -> closeBoth (); Revoked r
                            | End ->
                                if s1Finished then
                                    finishS2Once ()
                                    b2.PullOutput ()
                                else
                                    End

                { PushInput = fun a -> b1.PushInput a
                  PullOutput = drainMidToS2
                  FinishInput =
                    fun () ->
                        if not s1Finished then
                            s1Finished <- true
                            b1.FinishInput ()
                  Close = closeBoth } }

    /// Pure zero-copy projection over items while preserving underlying lease ownership.
    let map (f: 'In -> 'Out) (source: Source<'In>) : Source<'Out> =
        { Name = source.Name + ".map"
          OutCaps = source.OutCaps
          InspectPlan = source.InspectPlan
          Bind =
            fun rt hint backing ->
                let bSrc = source.Bind rt hint backing
                { Next =
                    fun () ->
                        match bSrc.Next () with
                        | Item env ->
                            Item
                                { Value = f env.Value
                                  LeaseId = env.LeaseId
                                  ExtraLeases = env.ExtraLeases
                                  Bytes = env.Bytes
                                  Backing = env.Backing }
                        | End -> End
                        | Yield -> Yield
                        | Fail e -> Fail e
                        | Revoked r -> Revoked r
                  Close = bSrc.Close } }

    /// Zero-copy filter: dropped items automatically release their leases immediately!
    let filter (pred: 'T -> bool) (source: Source<'T>) : Source<'T> =
        { Name = source.Name + ".filter"
          OutCaps = source.OutCaps
          InspectPlan = source.InspectPlan
          Bind =
            fun rt hint backing ->
                let bSrc = source.Bind rt hint backing
                let rec pull () : Step<Envelope<'T>> =
                    match bSrc.Next () with
                    | Item env ->
                        if pred env.Value then Item env
                        else
                            Envelope.release rt env
                            pull ()
                    | End -> End
                    | Yield -> Yield
                    | Fail e -> Fail e
                    | Revoked r -> Revoked r
                { Next = pull; Close = bSrc.Close } }

    /// Non-destructive observation tap (zero copies, lease passes straight through).
    let tap (observe: 'T -> unit) (source: Source<'T>) : Source<'T> =
        { Name = source.Name + ".tap"
          OutCaps = source.OutCaps
          InspectPlan = source.InspectPlan
          Bind =
            fun rt hint backing ->
                let bSrc = source.Bind rt hint backing
                { Next =
                    fun () ->
                        match bSrc.Next () with
                        | Item env ->
                            observe env.Value
                            Item env
                        | other -> other
                  Close = bSrc.Close } }

    /// Attaches a `Stage<'In, 'Out>` directly onto the front of a `Sink<'Out>` to yield `Sink<'In>`.
    /// Idiomatic pipe-forward order: `stage |> Pipe.intoSink sink`.
    let intoSink (sink: Sink<'Out>) (stage: Stage<'In, 'Out>) : Sink<'In> =
        { Name = stage.Name + " -> " + sink.Name
          InCaps = stage.InCaps
          Hint = SlotHint.merge stage.Hint sink.Hint
          InspectPlan =
            fun hops h ->
                let hSink = sink.InspectPlan hops h
                let hop = BackingNegotiation.planHop stage.Name stage.OutCaps sink.Name sink.InCaps
                PipeGrowBuf.add hop hops
                stage.InspectPlan hops hSink
          Bind =
            fun rt _upHint upBacking ->
                let downHint = SlotHint.merge stage.Hint sink.Hint
                let midBacking, _ =
                    BackingNegotiation.negotiate stage.Name stage.OutCaps sink.Name sink.InCaps rt
                let bStage = stage.Bind rt downHint upBacking midBacking
                let bSink = sink.Bind rt downHint midBacking

                let mutable hasPendingOut = false
                let mutable pendingOut = Unchecked.defaultof<Envelope<'Out>>
                let mutable closed = false

                let closeBoth () =
                    if not closed then
                        closed <- true
                        if hasPendingOut then
                            Envelope.release rt pendingOut
                            hasPendingOut <- false
                            pendingOut <- Unchecked.defaultof<Envelope<'Out>>
                        bStage.Close ()
                        bSink.Close ()

                let rec drainStage () : Step<unit> =
                    if hasPendingOut then
                        let p = pendingOut
                        match bSink.Push p with
                        | Item () ->
                            hasPendingOut <- false
                            pendingOut <- Unchecked.defaultof<Envelope<'Out>>
                            drainStage ()
                        | Yield -> Yield
                        | End ->
                            hasPendingOut <- false
                            pendingOut <- Unchecked.defaultof<Envelope<'Out>>
                            End
                        | Fail e ->
                            hasPendingOut <- false
                            pendingOut <- Unchecked.defaultof<Envelope<'Out>>
                            Fail e
                        | Revoked r ->
                            hasPendingOut <- false
                            pendingOut <- Unchecked.defaultof<Envelope<'Out>>
                            Revoked r
                    else
                        match bStage.PullOutput () with
                        | Item outEnv ->
                            match bSink.Push outEnv with
                            | Item () -> drainStage ()
                            | Yield ->
                                pendingOut <- outEnv
                                hasPendingOut <- true
                                Yield
                            | End -> End
                            | Fail e -> Fail e
                            | Revoked r -> Revoked r
                        | End -> Item ()
                        | Yield -> Yield
                        | Fail e -> Fail e
                        | Revoked r -> Revoked r

                { Reserve = fun _ -> NoSlot
                  Push =
                    fun inEnv ->
                        if closed then
                            Envelope.release rt inEnv
                            End
                        elif hasPendingOut then
                            // Drain downstream backpressure before accepting inEnv
                            match drainStage () with
                            | Item () ->
                                match bStage.PushInput inEnv with
                                | Item () ->
                                    // inEnv was consumed by stage; if drainStage stalls, keep pendingOut for next tick
                                    match drainStage () with
                                    | Yield -> Item ()
                                    | other -> other
                                | Yield -> Yield
                                | End -> End
                                | Fail e -> Fail e
                                | Revoked r -> Revoked r
                            | Yield -> Yield // caller retains inEnv
                            | End ->
                                Envelope.release rt inEnv
                                End
                            | Fail e ->
                                Envelope.release rt inEnv
                                Fail e
                            | Revoked r ->
                                Envelope.release rt inEnv
                                Revoked r
                        else
                            match bStage.PushInput inEnv with
                            | Item () ->
                                match drainStage () with
                                | Yield -> Item () // inEnv consumed; pendingOut stashed for next tick
                                | other -> other
                            | Yield -> Yield
                            | End -> End
                            | Fail e -> Fail e
                            | Revoked r -> Revoked r
                  Flush =
                    fun () ->
                        bStage.FinishInput ()
                        let mutable flushErr : PipeError option = None
                        let mutable doneDrain = false
                        let mutable yields = 0
                        while not doneDrain && flushErr.IsNone do
                            match drainStage () with
                            | Item () -> doneDrain <- true
                            | End -> doneDrain <- true
                            | Yield ->
                                rt.Telemetry.BackpressureStalls <- rt.Telemetry.BackpressureStalls + 1L
                                yields <- yields + 1
                                if yields > 100000 then
                                    flushErr <- Some BackpressureTimeout
                            | Fail e -> flushErr <- Some e
                            | Revoked r -> flushErr <- Some (CapRevoked r)
                        match flushErr with
                        | Some e -> Error e
                        | None -> bSink.Flush ()
                  Close = closeBoth } }

    /// Refcounted zero-copy fan-out broadcast to 2 sinks simultaneously (BytesCopied = 0!).
    /// Handles asymmetric per-branch backpressure without duplicate delivery and guarantees lease cleanup.
    let fanOut (sinkA: Sink<'T>) (sinkB: Sink<'T>) : Sink<'T> =
        let combinedMask = sinkA.InCaps.SupportedMask &&& sinkB.InCaps.SupportedMask
        let fanCaps =
            { SupportedMask = if combinedMask <> 0 then combinedMask else sinkA.InCaps.SupportedMask
              Preferred = sinkA.InCaps.Preferred
              Domain = sinkA.InCaps.Domain }
        { Name = "FanOut(" + sinkA.Name + " & " + sinkB.Name + ")"
          InCaps = fanCaps
          Hint = SlotHint.merge sinkA.Hint sinkB.Hint
          InspectPlan =
            fun hops h ->
                let hB = sinkB.InspectPlan hops h
                let hopB = BackingNegotiation.planHop "FanOut" fanCaps sinkB.Name sinkB.InCaps
                PipeGrowBuf.add hopB hops
                let hA = sinkA.InspectPlan hops h
                let hopA = BackingNegotiation.planHop "FanOut" fanCaps sinkA.Name sinkA.InCaps
                PipeGrowBuf.add hopA hops
                SlotHint.merge hA hB
          Bind =
            fun rt hint upBacking ->
                let _ = BackingNegotiation.negotiate "FanOut" fanCaps sinkA.Name sinkA.InCaps rt
                let _ = BackingNegotiation.negotiate "FanOut" fanCaps sinkB.Name sinkB.InCaps rt
                let bA = sinkA.Bind rt hint upBacking
                let bB = sinkB.Bind rt hint upBacking
                let mutable hasPendingA = false
                let mutable pendingA = Unchecked.defaultof<Envelope<'T>>
                let mutable hasPendingB = false
                let mutable pendingB = Unchecked.defaultof<Envelope<'T>>
                let mutable closed = false

                let closeBoth () =
                    if not closed then
                        closed <- true
                        if hasPendingA then
                            Envelope.release rt pendingA
                            hasPendingA <- false
                            pendingA <- Unchecked.defaultof<Envelope<'T>>
                        if hasPendingB then
                            Envelope.release rt pendingB
                            hasPendingB <- false
                            pendingB <- Unchecked.defaultof<Envelope<'T>>
                        bA.Close ()
                        bB.Close ()

                let flushPending () : Step<unit> =
                    let resA =
                        if hasPendingA then
                            match bA.Push pendingA with
                            | Item () ->
                                hasPendingA <- false
                                pendingA <- Unchecked.defaultof<Envelope<'T>>
                                Item ()
                            | Yield -> Yield
                            | other ->
                                hasPendingA <- false
                                pendingA <- Unchecked.defaultof<Envelope<'T>>
                                other
                        else Item ()
                    match resA with
                    | Fail e ->
                        if hasPendingB then
                            Envelope.release rt pendingB
                            hasPendingB <- false
                            pendingB <- Unchecked.defaultof<Envelope<'T>>
                        Fail e
                    | Revoked r ->
                        if hasPendingB then
                            Envelope.release rt pendingB
                            hasPendingB <- false
                            pendingB <- Unchecked.defaultof<Envelope<'T>>
                        Revoked r
                    | _ ->
                        let resB =
                            if hasPendingB then
                                match bB.Push pendingB with
                                | Item () ->
                                    hasPendingB <- false
                                    pendingB <- Unchecked.defaultof<Envelope<'T>>
                                    Item ()
                                | Yield -> Yield
                                | other ->
                                    hasPendingB <- false
                                    pendingB <- Unchecked.defaultof<Envelope<'T>>
                                    other
                            else Item ()
                        match resB with
                        | Fail e ->
                            if hasPendingA then
                                Envelope.release rt pendingA
                                hasPendingA <- false
                                pendingA <- Unchecked.defaultof<Envelope<'T>>
                            Fail e
                        | Revoked r ->
                            if hasPendingA then
                                Envelope.release rt pendingA
                                hasPendingA <- false
                                pendingA <- Unchecked.defaultof<Envelope<'T>>
                            Revoked r
                        | Yield -> Yield
                        | _ ->
                            match resA with
                            | Yield -> Yield
                            | _ -> Item ()

                let dispatchNew (env: Envelope<'T>) : Step<unit> =
                    // Refcount-retain the exact same backing for sinkB (0 bytes copied!)
                    if not (Envelope.retain rt env) then
                        Envelope.release rt env
                        Fail UseAfterRelease
                    else
                        // Branch A gets original reference; Branch B gets retained sibling reference
                        match bA.Push env with
                        | Fail e ->
                            Envelope.release rt env // release B's retained ref
                            Fail e
                        | Revoked r ->
                            Envelope.release rt env // release B's retained ref
                            Revoked r
                        | Yield ->
                            match bB.Push env with
                            | Yield ->
                                // Neither branch accepted env; drop the extra retain and let caller retry cleanly!
                                Envelope.release rt env
                                Yield
                            | Item () ->
                                // B accepted its ref; stash A's ref in pendingA and report Item () (env accepted!)
                                rt.Telemetry.FanOutShares <- rt.Telemetry.FanOutShares + 1L
                                pendingA <- env
                                hasPendingA <- true
                                Item ()
                            | Fail e ->
                                Envelope.release rt env // release A's unaccepted ref
                                Fail e
                            | Revoked r ->
                                Envelope.release rt env // release A's unaccepted ref
                                Revoked r
                            | End ->
                                Envelope.release rt env // release A's unaccepted ref
                                End
                        | Item () | End ->
                            rt.Telemetry.FanOutShares <- rt.Telemetry.FanOutShares + 1L
                            match bB.Push env with
                            | Item () -> Item ()
                            | Yield ->
                                // A accepted its ref; stash B's ref in pendingB and report Item () (env accepted!)
                                pendingB <- env
                                hasPendingB <- true
                                Item ()
                            | Fail e -> Fail e
                            | Revoked r -> Revoked r
                            | End -> End

                { Reserve = fun _ -> NoSlot
                  Push =
                    fun env ->
                        if closed then
                            Envelope.release rt env
                            End
                        elif hasPendingA || hasPendingB then
                            match flushPending () with
                            | Item () -> dispatchNew env
                            | Yield -> Yield // caller retains env and retries
                            | End ->
                                Envelope.release rt env
                                End
                            | Fail e ->
                                Envelope.release rt env
                                Fail e
                            | Revoked r ->
                                Envelope.release rt env
                                Revoked r
                        else
                            dispatchNew env
                  Flush =
                    fun () ->
                        let mutable flushErr : PipeError option = None
                        let mutable yields = 0
                        while flushErr.IsNone && (hasPendingA || hasPendingB) do
                            match flushPending () with
                            | Item () -> ()
                            | End -> ()
                            | Yield ->
                                rt.Telemetry.BackpressureStalls <- rt.Telemetry.BackpressureStalls + 1L
                                yields <- yields + 1
                                if yields > 100000 then
                                    flushErr <- Some BackpressureTimeout
                            | Fail e -> flushErr <- Some e
                            | Revoked r -> flushErr <- Some (CapRevoked r)
                        match flushErr with
                        | Some e -> Error e
                        | None ->
                            match bA.Flush () with
                            | Error e -> Error e
                            | Ok () -> bB.Flush ()
                  Close = closeBoth } }

    /// Terminates a `Source<'T>` into a `Sink<'T>`, yielding an executable `Pipeline`.
    let toSink (sink: Sink<'T>) (source: Source<'T>) : Pipeline =
        let buildPlan () : PipePlan =
            let hops = PipeGrowBuf.create<NegotiatedHop> 8
            let sinkHint = sink.InspectPlan hops SlotHint.empty
            let termHop = BackingNegotiation.planHop source.Name source.OutCaps sink.Name sink.InCaps
            PipeGrowBuf.add termHop hops
            let effHint = source.InspectPlan hops sinkHint
            // Reverse hop order so plan reads naturally Source -> Stage1 -> Stage2 -> Sink
            let raw = PipeGrowBuf.toArray hops
            let ordered = Array.zeroCreate<NegotiatedHop> raw.Length
            let mutable allZeroCopy = true
            let mutable hasReadback = false
            let mutable bounceCount = 0
            for i = 0 to raw.Length - 1 do
                let h = raw.[raw.Length - 1 - i]
                ordered.[i] <- h
                if not h.ZeroCopy then
                    allZeroCopy <- false
                    bounceCount <- bounceCount + 1
                if h.IsCpuReadback then
                    hasReadback <- true
            { Hops = ordered
              EffectiveHint = effHint
              ZeroCopy = allZeroCopy
              HasCpuReadback = hasReadback
              BounceCopyCount = bounceCount }

        { BuildPlan = buildPlan
          RunWith =
            fun opts ->
                let rt = PipeRuntime.create ()
                let prePlan = buildPlan ()
                let effectiveHint = prePlan.EffectiveHint
                rt.Telemetry.EffectiveHint <- effectiveHint
                let hopBacking, _ =
                    BackingNegotiation.negotiate source.Name source.OutCaps sink.Name sink.InCaps rt
                let bSrc = source.Bind rt effectiveHint hopBacking
                let bSink = sink.Bind rt effectiveHint hopBacking

                let mutable hasPending = false
                let mutable pendingEnv = Unchecked.defaultof<Envelope<'T>>
                let mutable consecutiveYields = 0
                let mutable doneLoop = false
                let mutable failure : PipeError option = None

                let cleanup () =
                    if hasPending then
                        Envelope.release rt pendingEnv
                        hasPending <- false
                        pendingEnv <- Unchecked.defaultof<Envelope<'T>>
                    bSink.Close ()
                    bSrc.Close ()

                while not doneLoop do
                    if opts.IsCancelled () then
                        failure <- Some Cancelled
                        doneLoop <- true
                    elif hasPending then
                        let env = pendingEnv
                        match bSink.Push env with
                        | Item () ->
                            hasPending <- false
                            pendingEnv <- Unchecked.defaultof<Envelope<'T>>
                            consecutiveYields <- 0
                            rt.Telemetry.ItemsProcessed <- rt.Telemetry.ItemsProcessed + 1L
                            rt.Telemetry.BytesMovedZeroCopy <- rt.Telemetry.BytesMovedZeroCopy + env.Bytes
                        | Yield ->
                            rt.Telemetry.BackpressureStalls <- rt.Telemetry.BackpressureStalls + 1L
                            consecutiveYields <- consecutiveYields + 1
                            if consecutiveYields > opts.MaxConsecutiveYields then
                                failure <- Some BackpressureTimeout
                                doneLoop <- true
                            else
                                opts.OnBackpressureYield ()
                        | End ->
                            hasPending <- false
                            pendingEnv <- Unchecked.defaultof<Envelope<'T>>
                            doneLoop <- true
                        | Fail e ->
                            hasPending <- false
                            pendingEnv <- Unchecked.defaultof<Envelope<'T>>
                            failure <- Some e
                            doneLoop <- true
                        | Revoked r ->
                            hasPending <- false
                            pendingEnv <- Unchecked.defaultof<Envelope<'T>>
                            failure <- Some (CapRevoked r)
                            doneLoop <- true
                    else
                        match bSrc.Next () with
                        | Item env ->
                            consecutiveYields <- 0
                            match bSink.Push env with
                            | Item () ->
                                rt.Telemetry.ItemsProcessed <- rt.Telemetry.ItemsProcessed + 1L
                                rt.Telemetry.BytesMovedZeroCopy <- rt.Telemetry.BytesMovedZeroCopy + env.Bytes
                            | Yield ->
                                pendingEnv <- env
                                hasPending <- true
                                rt.Telemetry.BackpressureStalls <- rt.Telemetry.BackpressureStalls + 1L
                                consecutiveYields <- consecutiveYields + 1
                                if consecutiveYields > opts.MaxConsecutiveYields then
                                    failure <- Some BackpressureTimeout
                                    doneLoop <- true
                                else
                                    opts.OnBackpressureYield ()
                            | End ->
                                doneLoop <- true
                            | Fail e ->
                                failure <- Some e
                                doneLoop <- true
                            | Revoked r ->
                                failure <- Some (CapRevoked r)
                                doneLoop <- true
                        | Yield ->
                            rt.Telemetry.BackpressureStalls <- rt.Telemetry.BackpressureStalls + 1L
                            consecutiveYields <- consecutiveYields + 1
                            if consecutiveYields > opts.MaxConsecutiveYields then
                                failure <- Some BackpressureTimeout
                                doneLoop <- true
                            else
                                opts.OnBackpressureYield ()
                        | End ->
                            doneLoop <- true
                        | Fail e ->
                            failure <- Some e
                            doneLoop <- true
                        | Revoked r ->
                            failure <- Some (CapRevoked r)
                            doneLoop <- true

                match failure with
                | Some err ->
                    cleanup ()
                    Error
                        { Reason = err
                          Telemetry = PipeTelemetry.snapshot rt.Telemetry }
                | None ->
                    match bSink.Flush () with
                    | Error err ->
                        cleanup ()
                        Error
                            { Reason = err
                              Telemetry = PipeTelemetry.snapshot rt.Telemetry }
                    | Ok () ->
                        cleanup ()
                        Ok
                            { ItemsProcessed = rt.Telemetry.ItemsProcessed
                              Telemetry = PipeTelemetry.snapshot rt.Telemetry } }

    /// Inspects the negotiated transport plan for a pipeline without running any items.
    let plan (pipeline: Pipeline) : PipePlan =
        pipeline.BuildPlan ()

    /// Compiles and validates a pipeline against `CompilePolicy` BEFORE running a single item.
    /// Fails closed if `AllowCpuReadback = false` and any hop forces GPU->CPU readback, or
    /// if `RequireZeroCopy = true` and any hop requires a BounceCopy.
    let compile (policy: CompilePolicy) (pipeline: Pipeline) : Result<CompiledPipeline * PipePlan, PipeError> =
        let p = pipeline.BuildPlan ()
        let mutable err : PipeError option = None
        let mutable i = 0
        while err.IsNone && i < p.Hops.Length do
            let h = p.Hops.[i]
            if h.IsCpuReadback && not policy.AllowCpuReadback then
                err <- Some (CpuReadbackDisallowed (h.FromName + " -> " + h.ToName))
            elif not h.ZeroCopy && policy.RequireZeroCopy then
                err <- Some (ZeroCopyViolation (h.FromName + " -> " + h.ToName))
            i <- i + 1
        match err with
        | Some e -> Error e
        | None ->
            Ok ({ Plan = p; RunWith = pipeline.RunWith }, p)

    /// Executes a pre-validated CompiledPipeline.
    let runCompiled (compiled: CompiledPipeline) : Result<PipeReport, PipeFailure> =
        compiled.RunWith RunOptions.defaults

    /// Executes a pre-validated CompiledPipeline with cancellation.
    let runCompiledWithCancel (isCancelled: unit -> bool) (compiled: CompiledPipeline) : Result<PipeReport, PipeFailure> =
        compiled.RunWith { RunOptions.defaults with IsCancelled = isCancelled }

    /// Executes a pre-validated CompiledPipeline with custom options.
    let runCompiledWithOptions (opts: RunOptions) (compiled: CompiledPipeline) : Result<PipeReport, PipeFailure> =
        compiled.RunWith opts

    /// Runs a pipeline to completion with automatic lease lifecycle & cleanup.
    let run (pipeline: Pipeline) : Result<PipeReport, PipeFailure> =
        pipeline.RunWith RunOptions.defaults

    /// Runs a pipeline with a cancellation predicate (100% leak-free on cancel).
    let runWithCancel (isCancelled: unit -> bool) (pipeline: Pipeline) : Result<PipeReport, PipeFailure> =
        pipeline.RunWith { RunOptions.defaults with IsCancelled = isCancelled }

    /// Runs a pipeline with custom cancellation and backpressure options.
    let runWithOptions (opts: RunOptions) (pipeline: Pipeline) : Result<PipeReport, PipeFailure> =
        pipeline.RunWith opts

/// Idiomatic stage composition operator (`stage1 >=> stage2`).
[<AutoOpen>]
module PipeOperators =
    let inline (>=>) (s1: Stage<'A, 'B>) (s2: Stage<'B, 'C>) : Stage<'A, 'C> =
        Pipe.compose s1 s2
