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
    System.Span<byte>(p.ToPointer(), bytes).Clear()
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
        let oldBytes = oldCap * 8
        let newBytes = globalRootCapacity * 8
        let newPtr = Marshal.AllocHGlobal(newBytes)
        System.Buffer.MemoryCopy(globalRootTable.ToPointer(), newPtr.ToPointer(), int64 newBytes, int64 oldBytes)
        if newBytes > oldBytes then
            System.Span<byte>((newPtr + nativeint oldBytes).ToPointer(), newBytes - oldBytes).Clear()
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

/// JS values held by managed code for the length of `body`: `body` gets a reader, and
/// each read returns the value as it is NOW (the collector updates the table). This is
/// the way to hold a JS value across anything that can reach JIT code or the compiler:
/// a value copied out of the scope is a plain number again, and the collector does not
/// see it. The roots are popped when `body` returns or throws.
let withRoots (values: int64 array) (body: (int -> int64) -> 'a) : 'a =
    let start = pushTemporaryRoots values
    try
        body (fun index ->
            if index < 0 || index >= values.Length then invalidArg (nameof index) "no such root"
            lock globalRootTableLock (fun () -> readGlobalRootValueByIndex (start + index)))
    finally
        popTemporaryRoots start

let getPersistentRootActiveCount () =
    lock globalRootTableLock (fun () -> persistentRootActiveCount)

let publishNativeRootTableToContext () =
    writeGlobalRootContext ()

/// Preserve values and their managed owners' indices across a world switch.
type WorldRoots =
    private
        { Values: int64 array
          PinnedFloor: int
          ActiveCount: int
          FreeSlots: int array }

let requireQuiescentWorld () =
    lock globalRootTableLock (fun () ->
        if globalRootCount <> pinnedRootFloor then
            invalidOp "Cannot switch worlds inside a temporary native-root scope")

let captureWorldRoots () : WorldRoots =
    lock globalRootTableLock (fun () ->
        requireQuiescentWorld ()
        { Values = Array.init globalRootCount readGlobalRootValueByIndex
          PinnedFloor = pinnedRootFloor
          ActiveCount = persistentRootActiveCount
          FreeSlots = persistentRootFreeSlots.ToArray() })

let restoreWorldRoots (roots: WorldRoots) =
    lock globalRootTableLock (fun () ->
        requireQuiescentWorld ()
        ensureGlobalRootCapacity roots.Values.Length
        for i = 0 to roots.Values.Length - 1 do
            writeGlobalRootValueByIndex i roots.Values.[i]
        globalRootCount <- roots.Values.Length
        pinnedRootFloor <- roots.PinnedFloor
        persistentRootActiveCount <- roots.ActiveCount
        persistentRootFreeSlots.Clear()
        persistentRootFreeSet.Clear()
        for i = roots.FreeSlots.Length - 1 downto 0 do
            persistentRootFreeSlots.Push roots.FreeSlots.[i]
            persistentRootFreeSet.Add roots.FreeSlots.[i] |> ignore
        writeGlobalRootContext ())
