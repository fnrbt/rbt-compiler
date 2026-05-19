module Js.Runtime.Roots

open System.Runtime.InteropServices
open System.Collections.Generic
open Js.Runtime.Context
open Js.Value.Tagged

let private nativeScratchRootCount = 4
let mutable private globalRootCapacity = 4096
let mutable private globalRootTable =
    let bytes = globalRootCapacity * 8
    let p = Marshal.AllocHGlobal(bytes)
    for i in 0 .. bytes - 1 do Marshal.WriteByte(p + nativeint i, 0uy)
    p

let mutable private globalRootCount = nativeScratchRootCount
let mutable private pinnedRootFloor = nativeScratchRootCount
let mutable private persistentRootActiveCount = 0
let private persistentRootFreeSlots = Stack<int>()
let private persistentRootFreeSet = HashSet<int>()
let private globalRootTableLock = obj()

let private writeGlobalRootContext () =
    writeCtx64 (int ContextOffsets.NativeRootTableBase) (int64 globalRootTable)
    writeCtx64 (int ContextOffsets.NativeRootCount) (int64 globalRootCount)

let readGlobalRootValueByIndex (index: int) =
    Marshal.ReadInt64(globalRootTable + nativeint (index * 8))

let writeGlobalRootValueByIndex (index: int) (value: int64) =
    Marshal.WriteInt64(globalRootTable + nativeint (index * 8), value)

let private clearNativeScratchRootsUnsafe () =
    for i = 0 to nativeScratchRootCount - 1 do
        writeGlobalRootValueByIndex i 0L

let private isPersistentRootSlot (slot: int) =
    slot >= nativeScratchRootCount && slot < globalRootCount

let private ensureGlobalRootCapacity (neededCount: int) =
    if neededCount > globalRootCapacity then
        let oldCap = globalRootCapacity
        while neededCount > globalRootCapacity do
            globalRootCapacity <- globalRootCapacity * 2
        let newBytes = globalRootCapacity * 8
        let newPtr = Marshal.AllocHGlobal(newBytes)
        for i in 0 .. newBytes - 1 do Marshal.WriteByte(newPtr + nativeint i, 0uy)
        for i in 0 .. (oldCap * 8) - 1 do
            Marshal.WriteByte(newPtr + nativeint i, Marshal.ReadByte(globalRootTable + nativeint i))
        globalRootTable <- newPtr
        writeGlobalRootContext ()

let allocGlobalRootSlot (value: int64) =
    lock globalRootTableLock (fun () ->
        ensureGlobalRootCapacity (globalRootCount + 1)
        let slot = globalRootCount
        writeGlobalRootValueByIndex slot value
        globalRootCount <- globalRootCount + 1
        pinnedRootFloor <- max pinnedRootFloor globalRootCount
        writeGlobalRootContext ()
        slot)

let resetGlobalRootsFromStore (store: Map<string, int64>) =
    lock globalRootTableLock (fun () ->
        let count = nativeScratchRootCount + store.Count
        ensureGlobalRootCapacity count
        globalRootCount <- nativeScratchRootCount
        pinnedRootFloor <- nativeScratchRootCount
        persistentRootActiveCount <- 0
        persistentRootFreeSlots.Clear()
        persistentRootFreeSet.Clear()
        clearNativeScratchRootsUnsafe ()
        let mutable slots = Map.empty
        for KeyValue(name, value) in store do
            ensureGlobalRootCapacity (globalRootCount + 1)
            let slot = globalRootCount
            writeGlobalRootValueByIndex slot value
            globalRootCount <- globalRootCount + 1
            pinnedRootFloor <- max pinnedRootFloor globalRootCount
            slots <- Map.add name slot slots
        pinnedRootFloor <- globalRootCount
        writeGlobalRootContext ()
        slots)

let pushTemporaryRoots (values: int64 array) =
    lock globalRootTableLock (fun () ->
        let start = globalRootCount
        ensureGlobalRootCapacity (start + values.Length)
        for i = 0 to values.Length - 1 do
            writeGlobalRootValueByIndex (start + i) values.[i]
        globalRootCount <- start + values.Length
        writeGlobalRootContext ()
        start)

let readTemporaryRoots (start: int) (count: int) =
    lock globalRootTableLock (fun () ->
        Array.init count (fun i -> readGlobalRootValueByIndex (start + i)))

let writeTemporaryRoot (index: int) (value: int64) =
    lock globalRootTableLock (fun () ->
        writeGlobalRootValueByIndex index value)

let pinTemporaryRoots (start: int) (count: int) =
    lock globalRootTableLock (fun () ->
        pinnedRootFloor <- max pinnedRootFloor (start + count)
        if globalRootCount < pinnedRootFloor then
            globalRootCount <- pinnedRootFloor
        writeGlobalRootContext ())

let popTemporaryRoots (start: int) =
    lock globalRootTableLock (fun () ->
        globalRootCount <- max start pinnedRootFloor
        writeGlobalRootContext ())

let allocPersistentRoot (value: int64) =
    lock globalRootTableLock (fun () ->
        if persistentRootFreeSlots.Count > 0 then
            let slot = persistentRootFreeSlots.Pop()
            persistentRootFreeSet.Remove(slot) |> ignore
            writeGlobalRootValueByIndex slot value
            persistentRootActiveCount <- persistentRootActiveCount + 1
            slot
        else
            let slot = allocGlobalRootSlot value
            persistentRootActiveCount <- persistentRootActiveCount + 1
            slot)

let readPersistentRoot (slot: int) =
    lock globalRootTableLock (fun () ->
        if not (isPersistentRootSlot slot) then int64 jsUndefined
        else readGlobalRootValueByIndex slot)

let writePersistentRoot (slot: int) (value: int64) =
    lock globalRootTableLock (fun () ->
        if isPersistentRootSlot slot then
            writeGlobalRootValueByIndex slot value)

let releasePersistentRoot (slot: int) =
    lock globalRootTableLock (fun () ->
        if slot >= nativeScratchRootCount && slot < pinnedRootFloor && persistentRootFreeSet.Add(slot) then
            writeGlobalRootValueByIndex slot (int64 jsUndefined)
            persistentRootActiveCount <- max 0 (persistentRootActiveCount - 1)
            persistentRootFreeSlots.Push(slot))

let getPersistentRootActiveCount () =
    lock globalRootTableLock (fun () -> persistentRootActiveCount)

let registerGlobalStoreAsGcRoots () =
    writeGlobalRootContext ()
