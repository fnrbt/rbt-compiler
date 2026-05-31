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
        let objPtr = heap.AllocRaw(OBJECT_FIXED_SIZE)
        initObject objPtr 0
        let propsPtr = heap.AllocRaw(alignedPropsArrayBytes globalThisPublicSlotCapacity)
        initPropsArray propsPtr globalThisPublicSlotCapacity
        writePropsRef objPtr (Js.Value.Tagged.heapOffsetOfAbsolute propsPtr)
        let offset = Js.Value.Tagged.heapOffsetOfAbsolute objPtr
        Context.writeCtx32 (int Context.ContextOffsets.GlobalThis) offset
        Context.writeCtx (int Context.ContextOffsets.AllocPtr) (heap.FreePtr())
        printfn "  globalThis allocated at offset 0x%X (%d slots)" offset globalThisPublicSlotCapacity
        int64 offset

let clearNativeRootTableForNewWorld () =
    Roots.clearNativeRootTableForNewWorld ()
