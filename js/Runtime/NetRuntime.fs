/// .NET F# runtime: globalThis management, global store, value display
module Js.Runtime.NetRuntime

open System
open System.Runtime.InteropServices
open Js.Value.Tagged
open Js.Object.JsObject
open Js.Runtime.Heap
open Js.Runtime.Context

let private propertyHashToName = Collections.Generic.Dictionary<int64, string>()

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
    propertyHashToName.[hash] <- propertyName
    let nameStr = int32 (heap.AllocPermanentString(propertyName))
    let shapeTableBase = Marshal.ReadInt64(ctx + nativeint (int Js.Runtime.Context.ContextOffsets.ShapeTableBase))
    let maxPB = MaxPropsPerBlock
    let shapeDescSize = int64 ShapeDescriptorSize
    let shapeHeaderSize = nativeint (Marshal.SizeOf<ShapeHeader>())
    let propDescSize = nativeint (Marshal.SizeOf<PropDescriptor>())
    let blockAddr (tableIndex: int64) = nativeint (shapeTableBase + tableIndex * shapeDescSize)
    let propCountOf (blkAddr: nativeint) = Marshal.ReadInt32(blkAddr)
    let flagsOf (blkAddr: nativeint) = Marshal.ReadInt32(blkAddr + 8n)
    let nextBlockAddrOf (blkAddr: nativeint) =
        Marshal.ReadInt64(blkAddr + shapeHeaderSize + nativeint (MaxPropsPerBlock * int propDescSize))
    let propDescAddr (blkAddr: nativeint) (slotIndex: int) =
        blkAddr + shapeHeaderSize + nativeint (slotIndex * int propDescSize)
    // Read current shape
    let curShapeId = int64 (Marshal.ReadInt32(objPtr + 4n))
    let curTableIdx = curShapeId >>> 8
    let curBlockAddr = blockAddr curTableIdx
    let curPropCount = propCountOf curBlockAddr
    // Scan existing properties
    let mutable found = false
    let mutable blkAddr = curBlockAddr
    let mutable bj = 0
    let mutable i = 0
    while i < curPropCount && not found do
        if bj >= maxPB then
            blkAddr <- nativeint (nextBlockAddrOf blkAddr)
            bj <- 0
        let pdAddr = propDescAddr blkAddr bj
        let h = Marshal.ReadInt64(pdAddr)
        if h = hash then
            let si = Marshal.ReadInt32(pdAddr + 8n) &&& 0xFFFF
            Marshal.WriteInt32(objPtr + nativeint (8 + si * 4), value)
            found <- true
        bj <- bj + 1
        i <- i + 1
    if not found then
        // Create new native shape
        let shapeCount = Marshal.ReadInt64(ctx + nativeint (int Js.Runtime.Context.ContextOffsets.ShapeCount))
        Marshal.WriteInt64(ctx + nativeint (int Js.Runtime.Context.ContextOffsets.ShapeCount), shapeCount + 1L)
        let newShapeId = (shapeCount <<< 8) ||| 2L  // heapTagObject = 2
        let newBlockAddr = blockAddr shapeCount
        let newPropCount = curPropCount + 1
        Marshal.WriteInt32(newBlockAddr, newPropCount)
        let oldFlags = flagsOf curBlockAddr
        let hasProtoSlot = oldFlags &&& 1
        let rawSize = 8 + (newPropCount + hasProtoSlot) * 4
        Marshal.WriteInt32(newBlockAddr + 4n, (rawSize + 7) &&& ~~~7)
        Marshal.WriteInt32(newBlockAddr + 8n, oldFlags)
        Marshal.WriteInt32(newBlockAddr + 12n, 0)
        // Copy existing descriptors
        let mutable srcBlkAddr = curBlockAddr
        let mutable srcJ = 0
        let mutable dstBlkAddr = newBlockAddr
        let mutable dstJ = 0
        let mutable ci = 0
        while ci < curPropCount do
            if srcJ >= maxPB then
                srcBlkAddr <- nativeint (nextBlockAddrOf srcBlkAddr)
                srcJ <- 0
            if dstJ >= maxPB then
                let ovIdx = Marshal.ReadInt64(ctx + nativeint (int Js.Runtime.Context.ContextOffsets.ShapeCount))
                Marshal.WriteInt64(ctx + nativeint (int Js.Runtime.Context.ContextOffsets.ShapeCount), ovIdx + 1L)
                let ovBlkAddr = blockAddr ovIdx
                Marshal.WriteInt64(dstBlkAddr + shapeHeaderSize + nativeint (MaxPropsPerBlock * int propDescSize), int64 ovBlkAddr)
                Marshal.WriteInt32(ovBlkAddr, 0)
                Marshal.WriteInt32(ovBlkAddr + 4n, 0)
                Marshal.WriteInt32(ovBlkAddr + 8n, 0)
                Marshal.WriteInt32(ovBlkAddr + 12n, 0)
                dstBlkAddr <- ovBlkAddr
                dstJ <- 0
            let srcPdAddr = propDescAddr srcBlkAddr srcJ
            let dstPdAddr = propDescAddr dstBlkAddr dstJ
            Marshal.WriteInt64(dstPdAddr, Marshal.ReadInt64(srcPdAddr))
            Marshal.WriteInt32(dstPdAddr + 8n, Marshal.ReadInt32(srcPdAddr + 8n))
            Marshal.WriteInt32(dstPdAddr + 12n, Marshal.ReadInt32(srcPdAddr + 12n))
            srcJ <- srcJ + 1
            dstJ <- dstJ + 1
            ci <- ci + 1
        // Add new property descriptor
        if dstJ >= maxPB then
            let ovIdx = Marshal.ReadInt64(ctx + nativeint (int Js.Runtime.Context.ContextOffsets.ShapeCount))
            Marshal.WriteInt64(ctx + nativeint (int Js.Runtime.Context.ContextOffsets.ShapeCount), ovIdx + 1L)
            let ovBlkAddr = blockAddr ovIdx
            Marshal.WriteInt64(dstBlkAddr + shapeHeaderSize + nativeint (MaxPropsPerBlock * int propDescSize), int64 ovBlkAddr)
            Marshal.WriteInt32(ovBlkAddr, 0)
            Marshal.WriteInt32(ovBlkAddr + 4n, 0)
            Marshal.WriteInt32(ovBlkAddr + 8n, 0)
            Marshal.WriteInt32(ovBlkAddr + 12n, 0)
            dstBlkAddr <- ovBlkAddr
            dstJ <- 0
        let newPdAddr = propDescAddr dstBlkAddr dstJ
        let newSlotIdx = curPropCount + hasProtoSlot
        Marshal.WriteInt64(newPdAddr, hash)
        Marshal.WriteInt32(newPdAddr + 8n, newSlotIdx)
        Marshal.WriteInt32(newPdAddr + 12n, nameStr)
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

let private getPropertyNative (objPtr: nativeint) (propertyName: string) : int64 =
    let ctx = Js.Runtime.Context.contextPtr
    let hash = Js.Runtime.Builtins.hashPropertyName propertyName
    let shapeTableBase = Marshal.ReadInt64(ctx + nativeint (int Js.Runtime.Context.ContextOffsets.ShapeTableBase))
    let shapeDescSize = int64 ShapeDescriptorSize
    let shapeHeaderSize = nativeint (Marshal.SizeOf<ShapeHeader>())
    let propDescSize = nativeint (Marshal.SizeOf<PropDescriptor>())
    let maxPB = MaxPropsPerBlock

    let curShapeId = int64 (Marshal.ReadInt32(objPtr + 4n))
    let curTableIdx = curShapeId >>> 8
    let mutable blkAddr = nativeint (shapeTableBase + curTableIdx * shapeDescSize)
    let curPropCount = Marshal.ReadInt32(blkAddr)

    let mutable found = false
    let mutable value = int64 jsUndefined
    let mutable bj = 0
    let mutable i = 0

    while i < curPropCount && not found do
        if bj >= maxPB then
            blkAddr <- nativeint (Marshal.ReadInt64(blkAddr + shapeHeaderSize + nativeint (MaxPropsPerBlock * int propDescSize)))
            bj <- 0
        let pdAddr = blkAddr + shapeHeaderSize + nativeint (bj * int propDescSize)
        let h = Marshal.ReadInt64(pdAddr)
        if h = hash then
            let si = Marshal.ReadInt32(pdAddr + 8n) &&& 0xFFFF
            value <- int64 (Marshal.ReadInt32(objPtr + nativeint (8 + si * 4)))
            found <- true
        bj <- bj + 1
        i <- i + 1

    value

let getNamedProperty (objBits: int64) (name: string) : int64 =
    let bits = int32 objBits
    if Js.Value.Tagged.isHeap bits then
        let objPtr = nativeint (Js.Value.Tagged.heapAbsolute bits)
        getPropertyNative objPtr name
    else
        int64 jsUndefined

let setNamedProperty (objBits: int64) (name: string) (value: int64) : unit =
    let bits = int32 objBits
    if Js.Value.Tagged.isHeap bits then
        let objPtr = nativeint (Js.Value.Tagged.heapAbsolute bits)
        setPropertyNative objPtr name (int32 value)

/// Get a property from globalThis (called from F# for global lookup)
let getGlobalProperty (name: string) : int64 =
    let globalThisOffset = Js.Runtime.Context.readCtx32 (int Js.Runtime.Context.ContextOffsets.GlobalThis)
    if globalThisOffset <> 0 then
        let objPtr = nativeint (Js.Value.Tagged.heapAbsolute globalThisOffset)
        getPropertyNative objPtr name
    else
        Tag.Undefined

let enumerateEnumerableKeys (obj: int64) : int64 array =
    let resolveOrdinaryObject (objBits: int64) =
        let tag = objBits &&& 7L
        if tag = 0L && objBits <> 0L then
            let mutable absPtr = nativeint (Js.Value.Tagged.heapAbsolute (int32 objBits))
            let mutable headerTag = int64 (Marshal.ReadInt32(absPtr)) &&& 0xFFL
            while headerTag = 7L do
                let forwarded = int64 (Marshal.ReadInt32(absPtr + 4n))
                absPtr <- nativeint (Js.Value.Tagged.heapAbsolute (int32 forwarded))
                headerTag <- int64 (Marshal.ReadInt32(absPtr)) &&& 0xFFL
            let heapTag = Marshal.ReadByte(absPtr) |> int64
            if heapTag = int64 HeapTag.Function then
                let companionRaw = int64 (Marshal.ReadInt32(absPtr + 8n))
                if (companionRaw &&& 7L) = 0L && companionRaw <> 0L then
                    let mutable actualAbsPtr = nativeint (Js.Value.Tagged.heapAbsolute (int32 companionRaw))
                    let mutable actualHeaderTag = int64 (Marshal.ReadInt32(actualAbsPtr)) &&& 0xFFL
                    while actualHeaderTag = 7L do
                        let forwarded = int64 (Marshal.ReadInt32(actualAbsPtr + 4n))
                        actualAbsPtr <- nativeint (Js.Value.Tagged.heapAbsolute (int32 forwarded))
                        actualHeaderTag <- int64 (Marshal.ReadInt32(actualAbsPtr)) &&& 0xFFL
                    if Marshal.ReadByte(actualAbsPtr) = byte HeapTag.Object then Some actualAbsPtr else None
                else None
            elif heapTag = int64 HeapTag.Object then
                Some absPtr
            else
                None
        else
            None

    let tag = obj &&& 7L
    if tag <> 0L || obj = 0L then
        [||]
    else
        let mutable absPtr = nativeint (Js.Value.Tagged.heapAbsolute (int32 obj))
        let mutable heapTag = Marshal.ReadByte(absPtr) |> int64
        while heapTag = 7L do
            let forwarded = int64 (Marshal.ReadInt32(absPtr + 4n))
            absPtr <- nativeint (Js.Value.Tagged.heapAbsolute (int32 forwarded))
            heapTag <- Marshal.ReadByte(absPtr) |> int64
        if heapTag = int64 HeapTag.Array then
            let arrLen = (int64 (Marshal.ReadInt32(absPtr))) >>> 16
            [| for idx in 0L .. arrLen - 1L do
                   let elemVal = int64 (Marshal.ReadInt32(absPtr + nativeint (8L + idx * 4L)))
                   if elemVal <> 3L && elemVal <> 7L then
                       yield int64 (allocStringValue (string idx)).Bits |]
        else
            match resolveOrdinaryObject obj with
            | None -> [||]
            | Some actualAbsPtr ->
                let shapeId = int64 (Marshal.ReadInt32(actualAbsPtr + 4n))
                let tableIdx = shapeId >>> 8
                let ctxBase = contextPtr
                let shapeTableBase = Marshal.ReadInt64(ctxBase + nativeint (int ContextOffsets.ShapeTableBase))
                if shapeTableBase = 0L || tableIdx < 0L then
                    [||]
                else
                    let shapeDescSize = int64 ShapeDescriptorSize
                    let shapeHeaderSize = nativeint (Marshal.SizeOf<ShapeHeader>())
                    let propDescSize = nativeint (Marshal.SizeOf<PropDescriptor>())
                    let maxPB = MaxPropsPerBlock
                    let descHdr = nativeint (shapeTableBase + tableIdx * shapeDescSize)
                    let propCount = Marshal.ReadInt32(descHdr)
                    let keys = ResizeArray<int64>()
                    let mutable blk = descHdr
                    let mutable bj = 0
                    let mutable i = 0
                    while i < propCount do
                        if bj >= maxPB then
                            blk <- nativeint (Marshal.ReadInt64(blk + shapeHeaderSize + nativeint (MaxPropsPerBlock * int propDescSize)))
                            bj <- 0
                        let pd = blk + shapeHeaderSize + nativeint (bj * int propDescSize)
                        let rawSI = int64 (Marshal.ReadInt32(pd + 8n))
                        let si = int (rawSI &&& 0xFFFFL)
                        let slotVal = int64 (Marshal.ReadInt32(actualAbsPtr + nativeint (8 + si * 4)))
                        if slotVal <> 7L then
                            let rawFlags = (rawSI >>> 16) &&& 0xFFL
                            let isEnum =
                                if (rawFlags &&& 0x80L) <> 0L then (rawFlags &&& 0x2L) <> 0L
                                else true
                            if isEnum then
                                let hash = Marshal.ReadInt64(pd)
                                match propertyHashToName.TryGetValue hash with
                                | true, name -> keys.Add (int64 (allocStringValue name).Bits)
                                | _ -> ()
                        bj <- bj + 1
                        i <- i + 1
                    keys.ToArray()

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

/// Replay only missing globals from the managed store onto globalThis.
/// This preserves bridge-installed host globals like document/window while
/// making prelude builtins visible to ordinary page scripts.
let syncMissingGlobalStoreToGlobalThis () =
    for KeyValue(name, slot) in globalStore do
        if getGlobalProperty name = int64 jsUndefined then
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
