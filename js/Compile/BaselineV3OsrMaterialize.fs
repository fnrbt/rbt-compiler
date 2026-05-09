module Js.Compile.BaselineV3OsrMaterialize

open System
open System.Runtime.InteropServices

let private syncHeapWithJitAllocPtr () =
    let heap = Js.Runtime.Heap.get()
    let jitAllocPtr = Marshal.ReadInt64(Js.Runtime.Context.contextPtr)
    if jitAllocPtr > 0L then
        heap.SyncWithJitAllocPtr(nativeint jitAllocPtr)
    heap

let private heapOffset (_heap: Js.Runtime.Heap.Heap) (ptr: nativeint) =
    int64 (int32 (int64 ptr - int64 Js.Value.Tagged.heapBase))

let createFunctionValueFromIndex (funcTableIdx: int) : int64 =
    let heap = syncHeapWithJitAllocPtr ()
    let ptr = heap.AllocRaw(16)
    let gcSlotCount = 3
    let header = 3 ||| (0x42 <<< 8) ||| (gcSlotCount <<< 16)
    Marshal.WriteInt32(ptr, header)
    Marshal.WriteInt32(ptr + 4n, (funcTableIdx <<< 3) ||| 1)
    Marshal.WriteInt32(ptr + 8n, int32 Js.Value.Tagged.jsUndefined)
    Marshal.WriteInt32(ptr + 12n, 0)
    Marshal.WriteInt64(Js.Runtime.Context.contextPtr, int64 (heap.FreePtr()))
    heapOffset heap ptr

let createFunctionValueWithCompanion (funcTableIdx: int) (companionBits: int64) : int64 =
    let rootStart = Js.Runtime.NetRuntime.pushTemporaryRoots [| companionBits |]
    try
        let heap = syncHeapWithJitAllocPtr ()
        let rootedCompanion = Js.Runtime.NetRuntime.readTemporaryRoots rootStart 1 |> fun xs -> xs.[0]
        let rawCompanion = int32 rootedCompanion
        if rawCompanion <> 0 && Js.Value.Tagged.isHeap rawCompanion then
            let objPtr = nativeint (int64 Js.Value.Tagged.heapBase + int64 rawCompanion)
            let header = Marshal.ReadInt32(objPtr)
            let tag = header &&& 0xFF
            let slots = header >>> 16
            let size =
                if tag = 4 then
                    let lenRaw = Marshal.ReadInt32(objPtr + 4n)
                    let len = if (lenRaw &&& 7) = 1 then lenRaw >>> 3 else slots
                    (8 + len * 4 + 7) &&& ~~~7
                else
                    (4 + slots * 4 + 7) &&& ~~~7
            heap.SyncWithJitAllocPtr(objPtr + nativeint size)
        let ptr = heap.AllocRaw(16)
        let gcSlotCount = 3
        let header = 3 ||| (0x42 <<< 8) ||| (gcSlotCount <<< 16)
        Marshal.WriteInt32(ptr, header)
        Marshal.WriteInt32(ptr + 4n, (funcTableIdx <<< 3) ||| 1)
        Marshal.WriteInt32(ptr + 8n, int32 rootedCompanion)
        Marshal.WriteInt32(ptr + 12n, 0)
        Marshal.WriteInt64(Js.Runtime.Context.contextPtr, int64 (heap.FreePtr()))
        heapOffset heap ptr
    finally
        Js.Runtime.NetRuntime.popTemporaryRoots rootStart

let createClosureWithCaptures (funcTableIdx: int) (captures: int64 array) : int64 =
    let rootStart = Js.Runtime.NetRuntime.pushTemporaryRoots captures
    try
        let heap = syncHeapWithJitAllocPtr ()
        let rootedCaptures = Js.Runtime.NetRuntime.readTemporaryRoots rootStart captures.Length
        let rawSize = 16 + rootedCaptures.Length * 4
        let size = (rawSize + 7) &&& ~~~7
        let ptr = heap.AllocRaw(size)
        let header = 3 ||| (0x42 <<< 8) ||| ((3 + rootedCaptures.Length) <<< 16)
        Marshal.WriteInt32(ptr, header)
        Marshal.WriteInt32(ptr + 4n, Js.Value.Tagged.mkSmi funcTableIdx)
        Marshal.WriteInt32(ptr + 8n, int32 Js.Value.Tagged.jsUndefined)
        Marshal.WriteInt32(ptr + 12n, int32 Js.Value.Tagged.jsUndefined)
        for i = 0 to rootedCaptures.Length - 1 do
            Marshal.WriteInt32(ptr + nativeint (16 + i * 4), int32 rootedCaptures.[i])
        if Environment.GetEnvironmentVariable("JS_BASELINE_V3_TRACE_OSR") = "1" then
            let vals =
                [0 .. rootedCaptures.Length - 1]
                |> List.map (fun i -> sprintf "%d=0x%X" i (uint64 (int64 (Marshal.ReadInt32(ptr + nativeint (16 + i * 4))))))
                |> String.concat ","
            eprintfn "[blv3-osr-closure-captures] closure=0x%X ft=%d %s" (uint64 (heapOffset heap ptr)) funcTableIdx vals
        Marshal.WriteInt64(Js.Runtime.Context.contextPtr, int64 (heap.FreePtr()))
        heapOffset heap ptr
    finally
        Js.Runtime.NetRuntime.popTemporaryRoots rootStart

let createBoxWithValue (value: int64) : int64 =
    let roots = [| value |]
    let rootStart = Js.Runtime.NetRuntime.pushTemporaryRoots roots
    try
        let heap = syncHeapWithJitAllocPtr ()
        let rooted = Js.Runtime.NetRuntime.readTemporaryRoots rootStart 1
        let ptr = heap.AllocRaw(8)
        Marshal.WriteInt32(ptr, int32 (5L ||| (0x42L <<< 8) ||| (1L <<< 16)))
        Marshal.WriteInt32(ptr + 4n, int32 rooted.[0])
        Marshal.WriteInt64(Js.Runtime.Context.contextPtr, int64 (heap.FreePtr()))
        heapOffset heap ptr
    finally
        Js.Runtime.NetRuntime.popTemporaryRoots rootStart

let createArgsArray (items: int64 array) : int64 =
    let rootStart = Js.Runtime.NetRuntime.pushTemporaryRoots items
    try
        let heap = syncHeapWithJitAllocPtr ()
        let rootedItems = Js.Runtime.NetRuntime.readTemporaryRoots rootStart items.Length
        let ptr = heap.AllocRaw(8 + rootedItems.Length * 4)
        Marshal.WriteInt32(ptr, int32 (4L ||| (0x42L <<< 8) ||| (int64 rootedItems.Length <<< 16)))
        Marshal.WriteInt32(ptr + 4n, Js.Value.Tagged.mkSmi rootedItems.Length)
        for i = 0 to rootedItems.Length - 1 do
            Marshal.WriteInt32(ptr + nativeint (8 + i * 4), int32 rootedItems.[i])
        Marshal.WriteInt64(Js.Runtime.Context.contextPtr, int64 (heap.FreePtr()))
        heapOffset heap ptr
    finally
        Js.Runtime.NetRuntime.popTemporaryRoots rootStart
