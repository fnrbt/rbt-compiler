module Js.Runtime.NameSymbols

open System
open System.Collections.Generic
open System.Runtime.InteropServices
open System.Threading

[<Literal>]
let EntrySize = 16

[<Literal>]
let MapEntrySize = 16

[<Literal>]
let Invalid = 0

[<Literal>]
let StringBitsOffset = 0

[<Literal>]
let FlagsOffset = 4

[<Literal>]
let HashOffset = 8

[<Literal>]
let MapHashOffset = 0

[<Literal>]
let MapSymbolOffset = 8

[<Literal>]
let private maxTableEntries = 4194304

[<Literal>]
let private maxMapEntries = 4194304

[<Literal>]
let private initialMapCapacity = 16384

let private nameSymbolsLock = obj()
let mutable private tableBase = 0n
let mutable private capacity = 0
let mutable private count = 1
let mutable private mapBase = 0n
let mutable private mapCapacity = 0
let mutable private mapUsed = 0
let mutable private heapBaseForTable = 0n
let mutable private generation = 0L
let private retiredMapBases = ResizeArray<nativeint>()
let private internCache = Dictionary<string, struct(int32 * int32 * int64)>(StringComparer.Ordinal)

type Snapshot = {
    Capacity: int
    Count: int
    MapCapacity: int
    MapUsed: int
    TableBytes: byte[]
    MapBytes: byte[]
}

let private mapReservationBytes = unativeint (int64 maxMapEntries * int64 MapEntrySize)
let private tableReservationBytes = unativeint (int64 maxTableEntries * int64 EntrySize)

let private allocMmapSlab (bytes: unativeint) =
    let flags =
        Js.Asm.Memory.Unix.MAP_PRIVATE
        ||| Js.Asm.Memory.Unix.MAP_ANON_FLAG
        ||| Js.Asm.Memory.Unix.MAP_NORESERVE_FLAG
    let prot = Js.Asm.Memory.Unix.PROT_READ ||| Js.Asm.Memory.Unix.PROT_WRITE
    let ptr = Js.Asm.Memory.Unix.mmap(0n, bytes, prot, flags, -1, 0L)
    if ptr = nativeint -1 then
        failwithf "NameSymbols mmap failed: %d" (Marshal.GetLastWin32Error())
    ptr

let private freeRetiredMapsUnsafe () =
    for ptr in retiredMapBases do
        if ptr <> 0n then
            Js.Asm.Memory.Unix.munmap(ptr, mapReservationBytes) |> ignore
    retiredMapBases.Clear()

let private writeContextUnsafe () =
    Thread.MemoryBarrier()
    Js.Runtime.Context.writeCtx64 (int Js.Runtime.Context.ContextOffsets.NameTableBase) (int64 tableBase)
    Js.Runtime.Context.writeCtx64 (int Js.Runtime.Context.ContextOffsets.NameTableCount) (int64 count)
    Js.Runtime.Context.writeCtx64 (int Js.Runtime.Context.ContextOffsets.NameTableCapacity) (int64 capacity)
    Js.Runtime.Context.writeCtx64 (int Js.Runtime.Context.ContextOffsets.NameMapBase) (int64 mapBase)
    Js.Runtime.Context.writeCtx64 (int Js.Runtime.Context.ContextOffsets.NameMapCapacity) (int64 mapCapacity)

let private ensureTableAllocatedUnsafe () =
    if tableBase = 0n then
        tableBase <- allocMmapSlab tableReservationBytes

let private zeroTablePrefixUnsafe (entriesToClear: int) =
    if tableBase <> 0n && entriesToClear > 0 then
        let byteCount = min maxTableEntries entriesToClear * EntrySize
        System.Span<byte>(tableBase.ToPointer(), byteCount).Clear()

let private resetForHeapUnsafe () =
    generation <- generation + 1L
    internCache.Clear()
    ensureTableAllocatedUnsafe ()
    zeroTablePrefixUnsafe (max count capacity)
    if mapBase <> 0n then
        Js.Asm.Memory.Unix.munmap(mapBase, mapReservationBytes) |> ignore
        mapBase <- 0n
    freeRetiredMapsUnsafe ()
    capacity <- 1024
    mapCapacity <- initialMapCapacity
    mapBase <- allocMmapSlab mapReservationBytes
    mapUsed <- 0
    count <- 1
    heapBaseForTable <- Js.Runtime.Heap.get().HeapBase
    writeContextUnsafe ()

let private ensureInitializedUnsafe () =
    let currentHeapBase = Js.Runtime.Heap.get().HeapBase
    if tableBase = 0n || mapBase = 0n || heapBaseForTable <> currentHeapBase then
        resetForHeapUnsafe ()

let ensureInitialized () =
    lock nameSymbolsLock (fun () -> ensureInitializedUnsafe ())

let resetForCurrentWorld () =
    lock nameSymbolsLock (fun () -> resetForHeapUnsafe ())

let installInContext () =
    lock nameSymbolsLock (fun () ->
        ensureInitializedUnsafe ()
        writeContextUnsafe ())

let snapshot () =
    lock nameSymbolsLock (fun () ->
        ensureInitializedUnsafe ()
        let tableBytes = Array.zeroCreate<byte> (capacity * EntrySize)
        let mapBytes = Array.zeroCreate<byte> (mapCapacity * MapEntrySize)
        if tableBytes.Length > 0 then
            Marshal.Copy(tableBase, tableBytes, 0, tableBytes.Length)
        if mapBytes.Length > 0 then
            Marshal.Copy(mapBase, mapBytes, 0, mapBytes.Length)
        { Capacity = capacity
          Count = count
          MapCapacity = mapCapacity
          MapUsed = mapUsed
          TableBytes = tableBytes
          MapBytes = mapBytes })

let private ensureCapacityUnsafe needed =
    ensureInitializedUnsafe ()
    if needed > capacity then
        if needed > maxTableEntries then
            failwithf "NameSymbols capacity exceeded: %d > %d" needed maxTableEntries
        let mutable nextCap = capacity
        while needed > nextCap do
            nextCap <- min maxTableEntries (nextCap * 2)
        capacity <- nextCap

let private entryPtr symbol =
    tableBase + nativeint (int symbol * EntrySize)

let private mapEntryPtr slot =
    mapBase + nativeint (slot * MapEntrySize)

let private positiveHashBits (hash: int64) =
    uint64 hash &&& 0x7FFF_FFFF_FFFF_FFFFUL

let private hashText (text: string) : int64 =
    let mutable hash = 0xcbf29ce484222325UL
    for c in text do
        hash <- hash ^^^ uint64 c
        hash <- hash * 0x100000001b3UL
    int64 hash

let private stringBitsEqualText stringBits (text: string) =
    if stringBits = 0 then
        false
    else
        let abs = heapBaseForTable + nativeint stringBits
        let header = Marshal.ReadInt32 abs
        let length = header >>> 8
        if length <> text.Length then
            false
        else
            let mutable i = 0
            let mutable equal = true
            while i < length && equal do
                let ch = char (uint16 (Marshal.ReadInt16(abs + nativeint (4 + i * 2))))
                if ch <> text.[i] then equal <- false
                i <- i + 1
            equal

let private mapFindSlot (hash: int64) (text: string) =
    let mask = mapCapacity - 1
    let mutable slot = int (positiveHashBits hash &&& uint64 mask)
    let mutable result = -1
    let mutable keepGoing = true
    while keepGoing do
        let entry = mapEntryPtr slot
        let symbol = Marshal.ReadInt32(entry + nativeint MapSymbolOffset)
        if symbol = Invalid then
            result <- slot
            keepGoing <- false
        else
            let entryHash = Marshal.ReadInt64(entry + nativeint MapHashOffset)
            if entryHash = hash then
                let stringBits = Marshal.ReadInt32(entryPtr symbol + nativeint StringBitsOffset)
                if stringBitsEqualText stringBits text then
                    result <- slot
                    keepGoing <- false
        if keepGoing then
            slot <- (slot + 1) &&& mask
    result

let private mapInsertKnownSymbolInto (targetBase: nativeint) (targetCapacity: int) (hash: int64) (symbol: int32) =
    let mask = targetCapacity - 1
    let mutable slot = int (positiveHashBits hash &&& uint64 mask)
    let mutable inserted = false
    while not inserted do
        let entry = targetBase + nativeint (slot * MapEntrySize)
        if Marshal.ReadInt32(entry + nativeint MapSymbolOffset) = Invalid then
            Marshal.WriteInt64(entry + nativeint MapHashOffset, hash)
            Marshal.WriteInt32(entry + nativeint MapSymbolOffset, symbol)
            inserted <- true
        else
            slot <- (slot + 1) &&& mask

let private rehashMapUnsafe (newCapacity: int) (unmapOldImmediately: bool) =
    if newCapacity > maxMapEntries then
        failwithf "NameSymbols map capacity exceeded: %d > %d" newCapacity maxMapEntries
    let oldBase = mapBase
    let oldCapacity = mapCapacity
    let newBase = allocMmapSlab mapReservationBytes
    for slot = 0 to oldCapacity - 1 do
        let oldEntry = oldBase + nativeint (slot * MapEntrySize)
        let symbol = Marshal.ReadInt32(oldEntry + nativeint MapSymbolOffset)
        if symbol <> Invalid then
            let hash = Marshal.ReadInt64(oldEntry + nativeint MapHashOffset)
            mapInsertKnownSymbolInto newBase newCapacity hash symbol
    Thread.MemoryBarrier()
    mapBase <- newBase
    mapCapacity <- newCapacity
    writeContextUnsafe ()
    if oldBase <> 0n then
        if unmapOldImmediately then
            Js.Asm.Memory.Unix.munmap(oldBase, mapReservationBytes) |> ignore
        else
            retiredMapBases.Add(oldBase)

let private ensureMapCapacityForInsertUnsafe () =
    ensureInitializedUnsafe ()
    if (mapUsed + 1) * 4 >= mapCapacity * 3 then
        rehashMapUnsafe (mapCapacity * 2) false

/// A runtime-image restore can reuse the same addresses and counts for different
/// names and shapes. External compilers must discard their previous world's seed.
let worldGeneration () = lock nameSymbolsLock (fun () -> generation)

/// Make room before an external installer writes entries into the live tables.
let reserveForInstall (nextSymbol: int) =
    lock nameSymbolsLock (fun () ->
        ensureCapacityUnsafe nextSymbol
        let mutable needed = mapCapacity
        while (mapUsed + nextSymbol - count) * 4 >= needed * 3 do
            needed <- needed * 2
        if needed > mapCapacity then rehashMapUnsafe needed false
        else writeContextUnsafe ())

/// The installer has already filled both tables and published the new count.
let adoptInstalled () =
    lock nameSymbolsLock (fun () ->
        let next = int (Js.Runtime.Context.readCtx64 (int Js.Runtime.Context.ContextOffsets.NameTableCount))
        mapUsed <- mapUsed + next - count
        count <- next)

let restore (image: Snapshot) =
    lock nameSymbolsLock (fun () ->
        generation <- generation + 1L
        internCache.Clear()
        let oldTableClearBytes = min maxTableEntries (max count capacity) * EntrySize
        let wasFreshTable = tableBase = 0n
        ensureTableAllocatedUnsafe ()
        let oldMapBase = mapBase
        let oldMapCapacity = mapCapacity
        freeRetiredMapsUnsafe ()
        capacity <- max 1 image.Capacity
        count <- max 1 image.Count
        mapCapacity <- max 1 image.MapCapacity
        mapUsed <- image.MapUsed
        let tableBytes = image.TableBytes
        let mapBytes = image.MapBytes
        let copiedTableBytes = min tableBytes.Length (capacity * EntrySize)
        let copiedMapBytes = min mapBytes.Length (mapCapacity * MapEntrySize)
        if not wasFreshTable && copiedTableBytes < oldTableClearBytes then
            System.Span<byte>((tableBase + nativeint copiedTableBytes).ToPointer(), oldTableClearBytes - copiedTableBytes).Clear()
        if oldMapBase <> 0n && mapCapacity = oldMapCapacity then
            let oldMapBytes = min maxMapEntries oldMapCapacity * MapEntrySize
            if copiedMapBytes < oldMapBytes then
                System.Span<byte>((oldMapBase + nativeint copiedMapBytes).ToPointer(), oldMapBytes - copiedMapBytes).Clear()
        else
            if oldMapBase <> 0n then
                Js.Asm.Memory.Unix.munmap(oldMapBase, mapReservationBytes) |> ignore
            mapBase <- allocMmapSlab mapReservationBytes
        if copiedTableBytes > 0 then
            Marshal.Copy(tableBytes, 0, tableBase, copiedTableBytes)
        if copiedMapBytes > 0 then
            Marshal.Copy(mapBytes, 0, mapBase, copiedMapBytes)
        heapBaseForTable <- Js.Runtime.Heap.get().HeapBase
        if mapCapacity < initialMapCapacity then
            rehashMapUnsafe initialMapCapacity true
        else
            writeContextUnsafe ())

let internNameInfo (text: string) : struct(int32 * int32 * int64) =
    lock nameSymbolsLock (fun () ->
        ensureInitializedUnsafe ()
        match internCache.TryGetValue text with
        | true, info -> info
        | false, _ ->
            let hash = hashText text
            let slot = mapFindSlot hash text
            let existing = Marshal.ReadInt32(mapEntryPtr slot + nativeint MapSymbolOffset)
            let info =
                if existing <> Invalid then
                    let entry = entryPtr existing
                    struct(existing, Marshal.ReadInt32(entry + nativeint StringBitsOffset), Marshal.ReadInt64(entry + nativeint HashOffset))
                else
                    ensureMapCapacityForInsertUnsafe ()
                    let slot = mapFindSlot hash text
                    let symbol = int32 count
                    ensureCapacityUnsafe (count + 1)
                    let stringBits = Js.Runtime.Heap.get().AllocPermanentStringValue(text).Bits
                    let entry = entryPtr symbol
                    Marshal.WriteInt32(entry + nativeint StringBitsOffset, stringBits)
                    Marshal.WriteInt32(entry + nativeint FlagsOffset, 0)
                    Marshal.WriteInt64(entry + nativeint HashOffset, hash)
                    Thread.MemoryBarrier()
                    let mapEntry = mapEntryPtr slot
                    Marshal.WriteInt64(mapEntry + nativeint MapHashOffset, hash)
                    Thread.MemoryBarrier()
                    Marshal.WriteInt32(mapEntry + nativeint MapSymbolOffset, symbol)
                    mapUsed <- mapUsed + 1
                    count <- count + 1
                    writeContextUnsafe ()
                    struct(symbol, stringBits, hash)
            internCache.[text] <- info
            info)

let internName (text: string) : int32 =
    let struct(sym, _, _) = internNameInfo text
    sym

let stringBits symbol =
    lock nameSymbolsLock (fun () ->
        ensureInitializedUnsafe ()
        if symbol <= 0 || int symbol >= count then
            int32 Js.Value.Tagged.jsUndefined
        else
            Marshal.ReadInt32(entryPtr symbol + nativeint StringBitsOffset))

let hash symbol =
    lock nameSymbolsLock (fun () ->
        ensureInitializedUnsafe ()
        if symbol <= 0 || int symbol >= count then
            0L
        else
            Marshal.ReadInt64(entryPtr symbol + nativeint HashOffset))
