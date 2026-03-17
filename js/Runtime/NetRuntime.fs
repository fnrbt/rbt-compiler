/// .NET F# runtime: globalThis management, global store, value display
module Js.Runtime.NetRuntime

open System
open System.Runtime.InteropServices
open Js.Value.Tagged
open Js.Object.JsObject
open Js.Runtime.Heap

// ============================================================================
// Global Object (globalThis)
// ============================================================================

/// Initialize the global object (must be called after heap is initialized)
/// Allocates a large object (8192 slots) since globalThis accumulates many properties:
/// prelude globals + user top-level var declarations written via __obj_set_prop
let initGlobalThis () : int64 =
    if Js.Runtime.Context.readCtx32 (int Js.Runtime.Context.ContextOffsets.GlobalThis) = 0 then
        let heap = Js.Runtime.Heap.get()
        let numSlots = 8192
        let size = objectSize numSlots
        let objPtr = heap.AllocRaw(size)
        // Write uniform header: tag=2 (Object), magic=0x42, slotCount in upper bits
        let header = 2 ||| 0x4200 ||| (numSlots <<< 16)
        Marshal.WriteInt32(objPtr, header)
        // Use the empty managed shape (0x02) which is synced to native table entry 0
        // by syncShapeTable. This ensures JIT IC can read this object's shape.
        Marshal.WriteInt32(objPtr + 4n, 0x02) // empty shape: (0 << 8) | 2
        initSlots objPtr numSlots
        // Convert absolute pointer to heap offset (Val)
        let offset = int32 (int64 objPtr - int64 Js.Value.Tagged.heapBase)
        Js.Runtime.Context.writeCtx32 (int Js.Runtime.Context.ContextOffsets.GlobalThis) offset
        printfn "  globalThis allocated at offset 0x%X (%d slots)" offset numSlots
    int64 (Js.Runtime.Context.readCtx32 (int Js.Runtime.Context.ContextOffsets.GlobalThis))

/// Get the global object as heap offset (Val, ready for use in IR constants)
let getGlobalThis () : int64 =
    int64 (Js.Runtime.Context.readCtx32 (int Js.Runtime.Context.ContextOffsets.GlobalThis))

/// Set a property on a heap object using the NATIVE shape table.
/// This mimics the JIT obj_set_prop builtin but runs from managed code.
/// Must be used instead of JsObject.setProperty for objects accessed by JIT IC.
let setPropertyNative (objPtr: nativeint) (propertyName: string) (value: int32) : unit =
    let ctx = Js.Runtime.Context.contextPtr
    let heap = Js.Runtime.Heap.get()
    let hash = Js.Runtime.Builtins.hashPropertyName propertyName
    let nameStr = int32 (heap.AllocPermanentString(propertyName))
    let shapeTableBase = Marshal.ReadInt64(ctx + nativeint (int Js.Runtime.Context.ContextOffsets.ShapeTableBase))
    let shapeDescSize = int64 Js.Runtime.Context.ShapeDescriptorSize
    let headerSize = 16
    let propDescSize = 16
    let maxPB = Js.Runtime.Context.MaxPropsPerBlock
    // Read current shape
    let curShapeId = int64 (Marshal.ReadInt32(objPtr + 4n))
    let curTableIdx = curShapeId >>> 8
    let curDescAddr = nativeint (shapeTableBase + curTableIdx * shapeDescSize)
    let curPropCount = Marshal.ReadInt32(curDescAddr)
    // Scan existing properties
    let mutable found = false
    let mutable blk = curDescAddr
    let mutable bj = 0
    let mutable i = 0
    while i < curPropCount && not found do
        if bj >= maxPB then
            blk <- nativeint (Marshal.ReadInt64(blk + nativeint (headerSize + maxPB * propDescSize)))
            bj <- 0
        let pd = blk + nativeint (headerSize + bj * propDescSize)
        let h = Marshal.ReadInt64(pd)
        if h = hash then
            let si = int (Marshal.ReadInt32(pd + 8n)) &&& 0xFFFF
            Marshal.WriteInt32(objPtr + nativeint (8 + si * 4), value)
            found <- true
        bj <- bj + 1
        i <- i + 1
    if not found then
        // Create new native shape
        let shapeCount = Marshal.ReadInt64(ctx + nativeint (int Js.Runtime.Context.ContextOffsets.ShapeCount))
        Marshal.WriteInt64(ctx + nativeint (int Js.Runtime.Context.ContextOffsets.ShapeCount), shapeCount + 1L)
        let newShapeId = (shapeCount <<< 8) ||| 2L  // heapTagObject = 2
        let newDescAddr = nativeint (shapeTableBase + shapeCount * shapeDescSize)
        let newPropCount = curPropCount + 1
        Marshal.WriteInt32(newDescAddr, newPropCount) // PropCount
        let oldFlags = Marshal.ReadInt32(curDescAddr + 8n)
        let hasProtoSlot = oldFlags &&& 1
        let rawSize = 8 + (newPropCount + hasProtoSlot) * 4
        Marshal.WriteInt32(newDescAddr + 4n, (rawSize + 7) &&& ~~~7) // ObjectSize
        Marshal.WriteInt32(newDescAddr + 8n, oldFlags) // Flags
        Marshal.WriteInt32(newDescAddr + 12n, 0) // ValidityCellIdx
        // Copy existing descriptors
        let mutable srcBlk = curDescAddr
        let mutable srcJ = 0
        let mutable dstBlk = newDescAddr
        let mutable dstJ = 0
        let mutable ci = 0
        while ci < curPropCount do
            if srcJ >= maxPB then
                srcBlk <- nativeint (Marshal.ReadInt64(srcBlk + nativeint (headerSize + maxPB * propDescSize)))
                srcJ <- 0
            if dstJ >= maxPB then
                let ovIdx = Marshal.ReadInt64(ctx + nativeint (int Js.Runtime.Context.ContextOffsets.ShapeCount))
                Marshal.WriteInt64(ctx + nativeint (int Js.Runtime.Context.ContextOffsets.ShapeCount), ovIdx + 1L)
                let ovAddr = nativeint (shapeTableBase + ovIdx * shapeDescSize)
                Marshal.WriteInt64(dstBlk + nativeint (headerSize + maxPB * propDescSize), int64 ovAddr)
                dstBlk <- ovAddr
                dstJ <- 0
            let srcPd = srcBlk + nativeint (headerSize + srcJ * propDescSize)
            let dstPd = dstBlk + nativeint (headerSize + dstJ * propDescSize)
            Marshal.WriteInt64(dstPd, Marshal.ReadInt64(srcPd))           // NameHash
            Marshal.WriteInt32(dstPd + 8n, Marshal.ReadInt32(srcPd + 8n)) // SlotIndex
            Marshal.WriteInt32(dstPd + 12n, Marshal.ReadInt32(srcPd + 12n)) // NameStr
            srcJ <- srcJ + 1
            dstJ <- dstJ + 1
            ci <- ci + 1
        // Add new property descriptor
        if dstJ >= maxPB then
            let ovIdx = Marshal.ReadInt64(ctx + nativeint (int Js.Runtime.Context.ContextOffsets.ShapeCount))
            Marshal.WriteInt64(ctx + nativeint (int Js.Runtime.Context.ContextOffsets.ShapeCount), ovIdx + 1L)
            let ovAddr = nativeint (shapeTableBase + ovIdx * shapeDescSize)
            Marshal.WriteInt64(dstBlk + nativeint (headerSize + maxPB * propDescSize), int64 ovAddr)
            dstBlk <- ovAddr
            dstJ <- 0
        let newPd = dstBlk + nativeint (headerSize + dstJ * propDescSize)
        let newSlotIdx = curPropCount + hasProtoSlot
        Marshal.WriteInt64(newPd, hash) // NameHash
        Marshal.WriteInt32(newPd + 8n, newSlotIdx) // SlotIndex
        Marshal.WriteInt32(newPd + 12n, nameStr) // NameStr
        // Update object's shapeId
        Marshal.WriteInt32(objPtr + 4n, int32 newShapeId)
        // Write value to new slot
        Marshal.WriteInt32(objPtr + nativeint (8 + newSlotIdx * 4), value)

/// Set a property on globalThis (called from F# during prelude setup)
/// Uses native shape table directly so JIT IC can find the properties.
let setGlobalProperty (name: string) (value: int64) : unit =
    let globalThisOffset = Js.Runtime.Context.readCtx32 (int Js.Runtime.Context.ContextOffsets.GlobalThis)
    if globalThisOffset <> 0 then
        let objPtr = nativeint (Js.Value.Tagged.heapAbsolute globalThisOffset)
        setPropertyNative objPtr name (int32 value)

/// Get a property from globalThis (called from F# for global lookup)
let getGlobalProperty (name: string) : int64 =
    let globalThisOffset = Js.Runtime.Context.readCtx32 (int Js.Runtime.Context.ContextOffsets.GlobalThis)
    if globalThisOffset <> 0 then
        let objPtr = nativeint (Js.Value.Tagged.heapAbsolute globalThisOffset)
        int64 (getProperty objPtr name).Bits
    else
        Tag.Undefined

// ============================================================================
// Global Store (for compiler access to prelude globals)
// ============================================================================

/// Fast map-based global store for compiler
/// Maps global name -> native root slot index.
let mutable private globalStore : Map<string, int> = Map.empty
let mutable private globalRootCapacity = 4096
let mutable private globalRootTable =
    let bytes = globalRootCapacity * 8
    let p = Marshal.AllocHGlobal(bytes)
    for i in 0..bytes-1 do Marshal.WriteByte(p + nativeint i, 0uy)
    p
let mutable private globalRootCount = 0

let private writeGlobalRootContext () =
    Js.Runtime.Context.writeCtx64 (int Js.Runtime.Context.ContextOffsets.NativeRootTableBase) (int64 globalRootTable)
    Js.Runtime.Context.writeCtx64 (int Js.Runtime.Context.ContextOffsets.NativeRootCount) (int64 globalRootCount)

let private readGlobalRootValueByIndex (index: int) =
    Marshal.ReadInt64(globalRootTable + nativeint (index * 8))

let private writeGlobalRootValueByIndex (index: int) (value: int64) =
    Marshal.WriteInt64(globalRootTable + nativeint (index * 8), value)

let private ensureGlobalRootCapacity (neededCount: int) =
    if neededCount > globalRootCapacity then
        let oldCap = globalRootCapacity
        while neededCount > globalRootCapacity do
            globalRootCapacity <- globalRootCapacity * 2
        let newBytes = globalRootCapacity * 8
        let newPtr = Marshal.AllocHGlobal(newBytes)
        for i in 0..newBytes-1 do Marshal.WriteByte(newPtr + nativeint i, 0uy)
        for i in 0..(oldCap * 8) - 1 do
            Marshal.WriteByte(newPtr + nativeint i, Marshal.ReadByte(globalRootTable + nativeint i))
        let oldPtr = globalRootTable
        globalRootTable <- newPtr
        Marshal.FreeHGlobal(oldPtr)
        writeGlobalRootContext ()

let private allocGlobalRootSlot (value: int64) =
    ensureGlobalRootCapacity (globalRootCount + 1)
    let slot = globalRootCount
    writeGlobalRootValueByIndex slot value
    globalRootCount <- globalRootCount + 1
    writeGlobalRootContext ()
    slot

/// Get the entire global store (for per-tab save)
let getGlobalStore () =
    globalStore |> Map.map (fun _ idx -> readGlobalRootValueByIndex idx)

/// Set the entire global store (for per-tab restore)
let setGlobalStore (store: Map<string, int64>) =
    let count = store.Count
    ensureGlobalRootCapacity count
    globalStore <- Map.empty
    globalRootCount <- 0
    for KeyValue(name, value) in store do
        let slot = allocGlobalRootSlot value
        globalStore <- Map.add name slot globalStore
    writeGlobalRootContext ()

/// Store a global value (called during prelude loading)
let setGlobal (name: string) (value: int64) : unit =
    match Map.tryFind name globalStore with
    | Some slot -> writeGlobalRootValueByIndex slot value
    | None ->
        let slot = allocGlobalRootSlot value
        globalStore <- Map.add name slot globalStore

/// Get a global value (returns None if not found)
let tryGetGlobal (name: string) : int64 option =
    Map.tryFind name globalStore |> Option.map readGlobalRootValueByIndex

/// Check if a global exists
let hasGlobal (name: string) : bool =
    Map.containsKey name globalStore

/// Get all global names
let getGlobalNames () : string list =
    globalStore |> Map.toList |> List.map fst

/// Replay the managed global store onto the actual globalThis object.
/// Browser navigation reuses the tab heap/checkpoint, and some bridge paths
/// can leave the compiler's globalStore ahead of the live page global object.
/// Page scripts resolve globals from globalThis, so re-sync before browser code runs.
let syncGlobalStoreToGlobalThis () =
    for KeyValue(name, slot) in globalStore do
        setGlobalProperty name (readGlobalRootValueByIndex slot)

/// Initialize native root table context fields for the compiler-visible global store.
/// The collector now reads these roots directly from native memory.
let registerGlobalStoreAsGcRoots () =
    writeGlobalRootContext ()

// ============================================================================
// Value Display (used by Program.fs for test output)
// ============================================================================

/// Convert JsValue to display string
let rec valueToString (v: JsValue) : string =
    if v.IsDouble then
        let d = v.AsDouble
        if Double.IsNaN(d) then "NaN"
        elif Double.IsPositiveInfinity(d) then "Infinity"
        elif Double.IsNegativeInfinity(d) then "-Infinity"
        elif d = 0.0 then "0"
        elif d = Math.Floor(d) && Math.Abs(d) < 1e15 then
            sprintf "%.0f" d
        else
            // Use R format for round-trip precision (matches JS semantics for shortest unique representation)
            d.ToString("R")
    elif v.IsInt32 then
        sprintf "%d" (v.ToInt32())
    elif v.IsArray then
        // JsArray format: [tag:4][length:4][elem0:4]...
        let ptr = v.ToPointer()
        let length = Marshal.ReadInt32(ptr + 4n)
        let elems = [|
            for i in 0 .. length - 1 do
                let bits = Marshal.ReadInt32(ptr + 8n + nativeint (i * 4))
                let elemValue = JsValue.FromBits(bits)
                valueToString elemValue
        |]
        String.concat "," elems
    elif v.IsFunction then
        "function"
    elif v.IsObject then
        let objRef = JsObjectRef(v.ToPointer())
        objRef.ToString()
    elif v.IsString then
        readString (v.ToPointer())
    elif v.IsNull then
        "null"
    elif v.IsUndefined then
        "undefined"
    elif v.IsBool then
        if v.ToBool() then "true" else "false"
    else
        sprintf "[unknown %08X]" v.Bits

/// console.log implementation
let consoleLog (args: JsValue[]) : JsValue =
    let output =
        args
        |> Array.map valueToString
        |> String.concat " "
    printfn "%s" output
    Undefined()
