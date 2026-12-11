module Js.Runtime.NameSymbols

open System
open System.Collections.Generic
open System.Runtime.InteropServices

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

let mutable private tableBase = 0n
let mutable private capacity = 0
let mutable private count = 1
let mutable private mapBase = 0n
let mutable private mapCapacity = 0
let mutable private mapUsed = 0
let mutable private heapBaseForTable = 0n
let private internCache = Dictionary<string, struct(int32 * int32 * int64)>(StringComparer.Ordinal)

type Snapshot = {
    Capacity: int
    Count: int
    MapCapacity: int
    MapUsed: int
    TableBytes: byte[]
    MapBytes: byte[]
}

let private writeContext () =
    Js.Runtime.Context.writeCtx64 (int Js.Runtime.Context.ContextOffsets.NameTableBase) (int64 tableBase)
    Js.Runtime.Context.writeCtx64 (int Js.Runtime.Context.ContextOffsets.NameTableCount) (int64 count)
    Js.Runtime.Context.writeCtx64 (int Js.Runtime.Context.ContextOffsets.NameTableCapacity) (int64 capacity)
    Js.Runtime.Context.writeCtx64 (int Js.Runtime.Context.ContextOffsets.NameMapBase) (int64 mapBase)
    Js.Runtime.Context.writeCtx64 (int Js.Runtime.Context.ContextOffsets.NameMapCapacity) (int64 mapCapacity)

let private clearTableMemory (basePtr: nativeint) (entryCapacity: int) =
    for i = 0 to entryCapacity * EntrySize - 1 do
        Marshal.WriteByte(basePtr + nativeint i, 0uy)

let private allocateTable entryCapacity =
    let ptr = Marshal.AllocHGlobal(nativeint (entryCapacity * EntrySize))
    clearTableMemory ptr entryCapacity
    ptr

let private clearMapMemory (basePtr: nativeint) (entryCapacity: int) =
    for i = 0 to entryCapacity * MapEntrySize - 1 do
        Marshal.WriteByte(basePtr + nativeint i, 0uy)

let private allocateMap entryCapacity =
    let ptr = Marshal.AllocHGlobal(nativeint (entryCapacity * MapEntrySize))
    clearMapMemory ptr entryCapacity
    ptr

let private resetForHeap () =
    internCache.Clear()
    if tableBase <> 0n then
        Marshal.FreeHGlobal(tableBase)
    if mapBase <> 0n then
        Marshal.FreeHGlobal(mapBase)
    capacity <- 1024
    tableBase <- allocateTable capacity
    mapCapacity <- 2048
    mapBase <- allocateMap mapCapacity
    mapUsed <- 0
    count <- 1
    heapBaseForTable <- Js.Runtime.Heap.get().HeapBase
    writeContext()

let ensureInitialized () =
    let currentHeapBase = Js.Runtime.Heap.get().HeapBase
    if tableBase = 0n || heapBaseForTable <> currentHeapBase then
        resetForHeap()

let resetForCurrentWorld () =
    resetForHeap()

let installInContext () =
    ensureInitialized()
    writeContext()

let snapshot () =
    ensureInitialized()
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
      MapBytes = mapBytes }

let restore (image: Snapshot) =
    internCache.Clear()
    if tableBase <> 0n then
        Marshal.FreeHGlobal(tableBase)
    if mapBase <> 0n then
        Marshal.FreeHGlobal(mapBase)
    capacity <- max 1 image.Capacity
    count <- max 1 image.Count
    mapCapacity <- max 1 image.MapCapacity
    mapUsed <- image.MapUsed
    tableBase <- allocateTable capacity
    mapBase <- allocateMap mapCapacity
    let tableBytes = image.TableBytes
    let mapBytes = image.MapBytes
    if tableBytes.Length > 0 then
        Marshal.Copy(tableBytes, 0, tableBase, min tableBytes.Length (capacity * EntrySize))
    if mapBytes.Length > 0 then
        Marshal.Copy(mapBytes, 0, mapBase, min mapBytes.Length (mapCapacity * MapEntrySize))
    heapBaseForTable <- Js.Runtime.Heap.get().HeapBase
    writeContext()

let private ensureCapacity needed =
    ensureInitialized()
    if needed > capacity then
        let oldBase = tableBase
        let oldCapacity = capacity
        while needed > capacity do
            capacity <- capacity * 2
        tableBase <- allocateTable capacity
        Buffer.MemoryCopy(
            oldBase.ToPointer(),
            tableBase.ToPointer(),
            int64 (capacity * EntrySize),
            int64 (oldCapacity * EntrySize))
        Marshal.FreeHGlobal(oldBase)
        writeContext()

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

let private mapInsertKnownSymbol (hash: int64) (symbol: int32) =
    let mask = mapCapacity - 1
    let mutable slot = int (positiveHashBits hash &&& uint64 mask)
    let mutable inserted = false
    while not inserted do
        let entry = mapEntryPtr slot
        if Marshal.ReadInt32(entry + nativeint MapSymbolOffset) = Invalid then
            Marshal.WriteInt64(entry + nativeint MapHashOffset, hash)
            Marshal.WriteInt32(entry + nativeint MapSymbolOffset, symbol)
            inserted <- true
        else
            slot <- (slot + 1) &&& mask

let private rehashMap newCapacity =
    let oldBase = mapBase
    let oldCapacity = mapCapacity
    mapCapacity <- newCapacity
    mapBase <- allocateMap mapCapacity
    for slot = 0 to oldCapacity - 1 do
        let oldEntry = oldBase + nativeint (slot * MapEntrySize)
        let symbol = Marshal.ReadInt32(oldEntry + nativeint MapSymbolOffset)
        if symbol <> Invalid then
            let hash = Marshal.ReadInt64(oldEntry + nativeint MapHashOffset)
            mapInsertKnownSymbol hash symbol
    Marshal.FreeHGlobal(oldBase)
    writeContext()

let private ensureMapCapacityForInsert () =
    ensureInitialized()
    if (mapUsed + 1) * 4 >= mapCapacity * 3 then
        rehashMap (mapCapacity * 2)

let internNameInfo (text: string) : struct(int32 * int32 * int64) =
    if tableBase <> 0n && heapBaseForTable = Js.Runtime.Heap.get().HeapBase then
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
                    ensureMapCapacityForInsert()
                    let slot = mapFindSlot hash text
                    let symbol = int32 count
                    ensureCapacity (count + 1)
                    let stringBits = Js.Runtime.Heap.get().AllocPermanentStringValue(text).Bits
                    let entry = entryPtr symbol
                    Marshal.WriteInt32(entry + nativeint StringBitsOffset, stringBits)
                    Marshal.WriteInt32(entry + nativeint FlagsOffset, 0)
                    Marshal.WriteInt64(entry + nativeint HashOffset, hash)
                    let mapEntry = mapEntryPtr slot
                    Marshal.WriteInt64(mapEntry + nativeint MapHashOffset, hash)
                    Marshal.WriteInt32(mapEntry + nativeint MapSymbolOffset, symbol)
                    mapUsed <- mapUsed + 1
                    count <- count + 1
                    writeContext()
                    struct(symbol, stringBits, hash)
            internCache.[text] <- info
            info
    else
        ensureInitialized()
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
                    ensureMapCapacityForInsert()
                    let slot = mapFindSlot hash text
                    let symbol = int32 count
                    ensureCapacity (count + 1)
                    let stringBits = Js.Runtime.Heap.get().AllocPermanentStringValue(text).Bits
                    let entry = entryPtr symbol
                    Marshal.WriteInt32(entry + nativeint StringBitsOffset, stringBits)
                    Marshal.WriteInt32(entry + nativeint FlagsOffset, 0)
                    Marshal.WriteInt64(entry + nativeint HashOffset, hash)
                    let mapEntry = mapEntryPtr slot
                    Marshal.WriteInt64(mapEntry + nativeint MapHashOffset, hash)
                    Marshal.WriteInt32(mapEntry + nativeint MapSymbolOffset, symbol)
                    mapUsed <- mapUsed + 1
                    count <- count + 1
                    writeContext()
                    struct(symbol, stringBits, hash)
            internCache.[text] <- info
            info

let internName (text: string) : int32 =
    let struct(sym, _, _) = internNameInfo text
    sym

let stringBits symbol =
    ensureInitialized()
    if symbol <= 0 || int symbol >= count then
        int32 Js.Value.Tagged.jsUndefined
    else
        Marshal.ReadInt32(entryPtr symbol + nativeint StringBitsOffset)

let hash symbol =
    ensureInitialized()
    if symbol <= 0 || int symbol >= count then
        0L
    else
        Marshal.ReadInt64(entryPtr symbol + nativeint HashOffset)
