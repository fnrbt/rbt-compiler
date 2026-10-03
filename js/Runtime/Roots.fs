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

let clearNativeRootTableForNewWorld () =
    lock globalRootTableLock (fun () ->
        ensureGlobalRootCapacity nativeScratchRootCount
        globalRootCount <- nativeScratchRootCount
        pinnedRootFloor <- nativeScratchRootCount
        persistentRootActiveCount <- 0
        persistentRootFreeSlots.Clear()
        persistentRootFreeSet.Clear()
        clearNativeScratchRootsUnsafe ()
        pinnedRootFloor <- globalRootCount
        writeGlobalRootContext ())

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

let popTemporaryRoots (start: int) =
    lock globalRootTableLock (fun () ->
        globalRootCount <- max start pinnedRootFloor
        writeGlobalRootContext ())

let getPersistentRootActiveCount () =
    lock globalRootTableLock (fun () -> persistentRootActiveCount)

let publishNativeRootTableToContext () =
    writeGlobalRootContext ()
