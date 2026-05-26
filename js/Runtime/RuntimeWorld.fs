/// Runtime world lifecycle helpers that do not inspect JS heap semantics.
module Js.Runtime.RuntimeWorld

open Js.Object.JsObject

let private globalThisPublicSlotCapacity = 8192

/// Initialize the global object after heap/context initialization.
let initGlobalThis () : int64 =
    let existing = Context.readCtx32 (int Context.ContextOffsets.GlobalThis)
    if existing <> 0 then
        int64 existing
    else
        let heap = Heap.get()
        let size = objectSize globalThisPublicSlotCapacity
        let objPtr = heap.AllocRaw(size)
        initObject objPtr ((size - 4) / 4)
        initSlots objPtr globalThisPublicSlotCapacity
        let offset = Js.Value.Tagged.heapOffsetOfAbsolute objPtr
        Context.writeCtx32 (int Context.ContextOffsets.GlobalThis) offset
        Context.writeCtx (int Context.ContextOffsets.AllocPtr) (heap.FreePtr())
        printfn "  globalThis allocated at offset 0x%X (%d slots)" offset globalThisPublicSlotCapacity
        int64 offset

let clearNativeRootTableForNewWorld () =
    Roots.resetGlobalRootsFromStore Map.empty |> ignore
