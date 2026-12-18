/// Inline-cache data slot arena.
///
/// IC data slots are allocated in one contiguous native reservation whose base is
/// baked into compiled code, so the arena must live for the whole process and never
/// move. Front-ends and back-ends (HlIcSeed, BaselineV4) allocate slots from here.
module Js.Compile.IcSlots

open System.Runtime.InteropServices
open Js.Runtime.Context

/// Allocates polymorphic IC data slots in a chunked bump arena.
/// Absolute addresses are baked into compiled code, so the arena base must never move.
/// Keep IC data in one contiguous native reservation so runtime bounds checks and GC
/// invalidation can treat it as a single region.
type ICDataAllocator() =
    let slotSize = ICDataSlotSize  // 72 bytes IC data + B4 per-name metadata
    let arenaReservationSize = 1024L * 1024L * 1024L  // 1GB virtual reservation
    let arenaSlots = int (arenaReservationSize / int64 slotSize)

    let arenaBase =
        let flags =
            Js.Asm.Memory.Unix.MAP_PRIVATE ||| Js.Asm.Memory.Unix.MAP_ANON_FLAG
        let p = Js.Asm.Memory.Unix.mmap(nativeint 0, unativeint arenaReservationSize, 1 ||| 2, flags, -1, 0L)
        if p = nativeint -1 then
            failwithf "IC arena mmap failed: %d" (Marshal.GetLastWin32Error())
        // Touch only the currently-used slot pages; the rest stays virtual.
        writeCtx64 (int ContextOffsets.ICDataBase) (int64 p)
        writeCtx64 (int ContextOffsets.ICSlotCount) 0L
        p
    let allocLock = obj()
    let mutable nextSlot = 0

    /// Allocate an IC data slot, pre-initialized as monomorphic.
    member _.Allocate() : nativeint =
        lock allocLock (fun () ->
            if nextSlot >= arenaSlots then
                failwithf "IC arena exhausted: %d slots (slot size %d)" arenaSlots slotSize
            let addr = arenaBase + nativeint (nextSlot * slotSize)
            nextSlot <- nextSlot + 1
            // Pre-initialize: entryCount=1, state=1 (monomorphic), shapeId=sentinel, byteOffset=8
            // ShapeId sentinel 0xDEADBEEF: lower byte 0xEF != 2 (object heap tag), so it
            // can never match a real shape ID.  This prevents false IC hits on arrays/strings
            // whose offset-4 bytes happen to be 0 (empty array padding, etc).
            Marshal.WriteInt32(addr, 1)
            Marshal.WriteInt32(addr + 4n, 1)
            Marshal.WriteInt64(addr + 8n, 0xDEADBEEFL)
            Marshal.WriteInt32(addr + 16n, 8)
            System.Threading.Thread.MemoryBarrier()
            writeCtx64 (int ContextOffsets.ICSlotCount) (int64 nextSlot)
            addr)

    /// Clear every allocated IC slot's payload while preserving arena-tail metadata.
    member _.InvalidateAll() =
        lock allocLock (fun () ->
            for i = 0 to nextSlot - 1 do
                let addr = arenaBase + nativeint (i * slotSize)
                Marshal.WriteInt32(addr + 0n, 0)
                Marshal.WriteInt32(addr + 4n, 0)
                for entryOffset in [ 8n; 24n; 40n; 56n ] do
                    Marshal.WriteInt64(addr + entryOffset, 0xDEADBEEFL)
                    Marshal.WriteInt32(addr + entryOffset + 8n, 0)
                    Marshal.WriteInt32(addr + entryOffset + 12n, 0))

    member _.ArenaBase = int64 arenaBase
    member _.SlotCount = lock allocLock (fun () -> int64 nextSlot)

    interface System.IDisposable with
        member _.Dispose() = ()

/// Module-level IC data allocator (lives for the process lifetime)
let private icDataAllocator = ICDataAllocator()

/// Allocate an IC data slot (used by the IC seeder and the baseline JIT)
let allocICSlot () : nativeint = icDataAllocator.Allocate()
let invalidateAllICSlots () = icDataAllocator.InvalidateAll()
let getICDataBase () : int64 = icDataAllocator.ArenaBase
let getICSlotCount () : int64 = icDataAllocator.SlotCount
