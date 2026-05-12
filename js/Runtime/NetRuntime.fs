/// .NET F# runtime: globalThis management, global store, value display
module Js.Runtime.NetRuntime

open System
open System.Runtime.InteropServices
open Js.Value.Tagged
open Js.Object.JsObject
open Js.Runtime.Heap
open Js.Runtime.Context

let private propertyHashToName = Collections.Generic.Dictionary<int64, string>()

let private descriptorNameMatches (expectedName: string) (nameHash: int64) (rawNameBits: int32) : bool =
    let mutable nameBits = rawNameBits
    if nameBits <> 0 && Js.Value.Tagged.isHeap nameBits then
        try
            let mutable ptr = nativeint (Js.Value.Tagged.heapAbsolute nameBits)
            let mutable tag = int64 (Marshal.ReadInt32(ptr)) &&& 0xFFL
            let mutable hops = 0
            while tag = 7L && hops < 32 do
                nameBits <- Marshal.ReadInt32(ptr + 4n)
                ptr <- nativeint (Js.Value.Tagged.heapAbsolute nameBits)
                tag <- int64 (Marshal.ReadInt32(ptr)) &&& 0xFFL
                hops <- hops + 1
        with _ -> ()
    if nameBits <> 0
       && Js.Value.Tagged.isHeap nameBits
       && Js.Value.Tagged.readHeapTagVal nameBits = HeapTag.String then
        try
            let actualName = Js.Runtime.Heap.readString (nativeint (Js.Value.Tagged.heapAbsolute nameBits))
            actualName = expectedName
        with _ ->
            false
    else
        match propertyHashToName.TryGetValue nameHash with
        | true, knownName -> knownName = expectedName
        | _ -> false

let private hiddenCarrierByObjectBits = Collections.Generic.Dictionary<int64, int64>()
let private hiddenCarrierRootSlotByObjectBits = Collections.Generic.Dictionary<int64, int>()
let mutable private allocHiddenCarrierRootSlot : int64 -> int = fun _ -> -1
let mutable private readHiddenCarrierRootSlot : int -> int64 = fun _ -> int64 jsUndefined
let mutable private writeHiddenCarrierRootSlot : int -> int64 -> unit = fun _ _ -> ()
let mutable private activeBaselineScopeId = -1
let mutable private activeBaselineStmtIdx = -1
let mutable private activeBaselineStmtKind = ""
let protoPropertyName = "_" + "_proto__"

let setActiveBaselineExecPosition (scopeId: int) (stmtIdx: int) (stmtKind: string) =
    activeBaselineScopeId <- scopeId
    activeBaselineStmtIdx <- stmtIdx
    activeBaselineStmtKind <- stmtKind

let getActiveBaselineExecPosition () =
    activeBaselineScopeId, activeBaselineStmtIdx, activeBaselineStmtKind

type HiddenSlot =
    | ProtoShadow
    | HostHandle
    | ClosureId
    | HiddenObject
    | StyleTarget
    | ComputedStyleTarget
    | StyleObject
    | SymbolKey
    | ObjectNonExtensible
    | ObjectSealed
    | ObjectFrozen
    | MapKeys
    | MapValues
    | SetItems
    | WeakMapKeys
    | WeakMapValues
    | WeakMapNativeId
    | WeakSetItems
    | CustomElementsDefine
    | ClassListObject
    | IteratorSource
    | IteratorIndex
    | GeneratorState
    | GeneratorBody
    | GeneratorThis
    | DateTimestamp
    | DocumentCurrentScript
    | DocumentReadyState
    | DocumentActiveElement
    | DocumentElementNode
    | DocumentHeadNode
    | DocumentBodyNode
    | FunctionPrototypeProperty

let private hiddenSlotIndex = function
    | HiddenSlot.ProtoShadow -> 0
    | HiddenSlot.HostHandle -> 1
    | HiddenSlot.ClosureId -> 2
    | HiddenSlot.HiddenObject -> 3
    | HiddenSlot.StyleTarget -> 4
    | HiddenSlot.ComputedStyleTarget -> 5
    | HiddenSlot.StyleObject -> 6
    | HiddenSlot.SymbolKey -> 7
    | HiddenSlot.ObjectNonExtensible -> 8
    | HiddenSlot.ObjectSealed -> 9
    | HiddenSlot.ObjectFrozen -> 10
    | HiddenSlot.MapKeys -> 11
    | HiddenSlot.MapValues -> 12
    | HiddenSlot.SetItems -> 13
    | HiddenSlot.WeakMapKeys -> 14
    | HiddenSlot.WeakMapValues -> 15
    | HiddenSlot.WeakMapNativeId -> 16
    | HiddenSlot.WeakSetItems -> 17
    | HiddenSlot.CustomElementsDefine -> 18
    | HiddenSlot.ClassListObject -> 19
    | HiddenSlot.IteratorSource -> 20
    | HiddenSlot.IteratorIndex -> 21
    | HiddenSlot.GeneratorState -> 22
    | HiddenSlot.GeneratorBody -> 23
    | HiddenSlot.GeneratorThis -> 24
    | HiddenSlot.DateTimestamp -> 25
    | HiddenSlot.DocumentCurrentScript -> 26
    | HiddenSlot.DocumentReadyState -> 27
    | HiddenSlot.DocumentActiveElement -> 28
    | HiddenSlot.DocumentElementNode -> 29
    | HiddenSlot.DocumentHeadNode -> 30
    | HiddenSlot.DocumentBodyNode -> 31
    | HiddenSlot.FunctionPrototypeProperty -> 32

let private hiddenSlotCapacity = 40

let hiddenSlotCode (slot: HiddenSlot) = hiddenSlotIndex slot
let hiddenSlotSmi (slot: HiddenSlot) = int64 (mkSmi (hiddenSlotIndex slot))

let private accessorGetterByObjectAndName = Collections.Generic.Dictionary<struct (int64 * string), int64>()
let private accessorSetterByObjectAndName = Collections.Generic.Dictionary<struct (int64 * string), int64>()
let private weakMapNativeStores = Collections.Generic.Dictionary<int, Collections.Generic.Dictionary<int64, int64>>()
let mutable private nextWeakMapNativeId = 1
let mutable private customElementDefineHook: (int64 -> int64 -> int64 -> int64) option = None
let mutable private createDefaultObjectHook: (unit -> int64) option = None
let mutable private createObjectWithPrototypeHook: (int64 -> int64) option = None

type private DynamicPropertyEntry = {
    Name: string
    KeyRootSlot: int
    ValueRootSlot: int
}

let private dynamicPropertiesByObjectBits =
    Collections.Generic.Dictionary<int64, Collections.Generic.List<DynamicPropertyEntry>>()

let snapshotHiddenCarriers () : (int64 * int64)[] =
    hiddenCarrierByObjectBits
    |> Seq.map (fun kv ->
        let carrierBits =
            match hiddenCarrierRootSlotByObjectBits.TryGetValue kv.Key with
            | true, slot when slot >= 0 -> readHiddenCarrierRootSlot slot
            | _ -> kv.Value
        kv.Key, carrierBits)
    |> Seq.toArray

let restoreHiddenCarriers (snapshot: (int64 * int64)[]) =
    hiddenCarrierByObjectBits.Clear()
    hiddenCarrierRootSlotByObjectBits.Clear()
    dynamicPropertiesByObjectBits.Clear()
    for key, value in snapshot do
        hiddenCarrierByObjectBits.[key] <- value
        let slot = allocHiddenCarrierRootSlot value
        if slot >= 0 then hiddenCarrierRootSlotByObjectBits.[key] <- slot

let snapshotAccessorGetters () : (int64 * string * int64)[] =
    accessorGetterByObjectAndName
    |> Seq.map (fun kv ->
        let struct (objBits, name) = kv.Key
        objBits, name, kv.Value)
    |> Seq.toArray

let restoreAccessorGetters (snapshot: (int64 * string * int64)[]) =
    accessorGetterByObjectAndName.Clear()
    for objBits, name, value in snapshot do
        accessorGetterByObjectAndName.[struct (objBits, name)] <- value

let snapshotAccessorSetters () : (int64 * string * int64)[] =
    accessorSetterByObjectAndName
    |> Seq.map (fun kv ->
        let struct (objBits, name) = kv.Key
        objBits, name, kv.Value)
    |> Seq.toArray

let restoreAccessorSetters (snapshot: (int64 * string * int64)[]) =
    accessorSetterByObjectAndName.Clear()
    for objBits, name, value in snapshot do
        accessorSetterByObjectAndName.[struct (objBits, name)] <- value

let snapshotWeakMapNativeStores () : (int * (int64 * int64)[])[] =
    weakMapNativeStores
    |> Seq.map (fun kv ->
        kv.Key,
        (kv.Value |> Seq.map (fun inner -> inner.Key, inner.Value) |> Seq.toArray))
    |> Seq.toArray

let restoreWeakMapNativeStores (snapshot: (int * (int64 * int64)[])[]) =
    weakMapNativeStores.Clear()
    for id, entries in snapshot do
        let store = Collections.Generic.Dictionary<int64, int64>()
        for key, value in entries do
            store.[key] <- value
        weakMapNativeStores.[id] <- store
    nextWeakMapNativeId <-
        if snapshot.Length = 0 then 1
        else (snapshot |> Array.map fst |> Array.max) + 1

let setCustomElementDefineHook (hook: int64 -> int64 -> int64 -> int64) =
    customElementDefineHook <- Some hook

let setCreateDefaultObjectHook (hook: unit -> int64) =
    createDefaultObjectHook <- Some hook

let setCreateObjectWithPrototypeHook (hook: int64 -> int64) =
    createObjectWithPrototypeHook <- Some hook

let createDefaultObject () =
    match createDefaultObjectHook with
    | Some hook -> hook ()
    | None -> int64 jsUndefined

let createObjectWithPrototype (protoBits: int64) =
    match createObjectWithPrototypeHook with
    | Some hook -> hook protoBits
    | None -> int64 jsUndefined

let tryInvokeCustomElementDefineHook (nameBits: int64) (ctorBits: int64) (optionsBits: int64) =
    match customElementDefineHook with
    | Some hook -> Some (hook nameBits ctorBits optionsBits)
    | None -> None

let private normalizeGlobalBits (bits: int64) =
    let raw = int32 bits
    if raw <> 0 && isHeap raw then
        let mutable absPtr = nativeint (heapAbsolute raw)
        let mutable heapTag = int64 (Marshal.ReadByte absPtr)
        while heapTag = 7L do
            let forwarded = int64 (Marshal.ReadInt32(absPtr + 4n))
            if forwarded = 0L then
                heapTag <- -1L
            else
                absPtr <- nativeint (heapAbsolute (int32 forwarded))
                heapTag <- int64 (Marshal.ReadByte absPtr)
        if heapTag >= 0L then
            int64 (int64 absPtr - int64 heapBase)
        else
            bits
    else
        bits

// ============================================================================
// Global Object (globalThis)
// ============================================================================

/// Initialize the global object (must be called after heap is initialized)
/// Allocates a large object (8192 slots) since globalThis accumulates many properties:
/// prelude globals + user top-level var declarations written via obj_set_prop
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
    normalizeGlobalBits (int64 (Js.Runtime.Context.readCtx32 (int Js.Runtime.Context.ContextOffsets.GlobalThis)))

let createFreshGlobalThis () : int64 =
    let heap = Js.Runtime.Heap.get()
    let numSlots = 8192
    let size = objectSize numSlots
    let objPtr = heap.AllocRaw(size)
    let header = 2 ||| 0x4200 ||| (numSlots <<< 16)
    Marshal.WriteInt32(objPtr, header)
    Marshal.WriteInt32(objPtr + 4n, 0x02)
    initSlots objPtr numSlots
    let offset = int32 (int64 objPtr - int64 Js.Value.Tagged.heapBase)
    Js.Runtime.Context.writeCtx32 (int Js.Runtime.Context.ContextOffsets.GlobalThis) offset
    normalizeGlobalBits (int64 offset)

/// Get the global object as heap offset (Val, ready for use in IR constants)
let getGlobalThis () : int64 =
    normalizeGlobalBits (int64 (Js.Runtime.Context.readCtx32 (int Js.Runtime.Context.ContextOffsets.GlobalThis)))

let repairGlobalThisForwarding () : unit =
    let current = Js.Runtime.Context.readCtx32 (int Js.Runtime.Context.ContextOffsets.GlobalThis)
    if current <> 0 then
        let normalized = normalizeGlobalBits (int64 current)
        if normalized <> int64 current
           && normalized <> Tag.Undefined
           && normalized <> Tag.Null
           && normalized <> 0L then
            Js.Runtime.Context.writeCtx32 (int Js.Runtime.Context.ContextOffsets.GlobalThis) (int32 normalized)

let mutable private tryGetManagedGlobalForGlobalThis : string -> int64 option =
    fun _ -> None

let mutable private setManagedGlobalForGlobalThis : string -> int64 -> unit =
    fun _ _ -> ()

let private syncHeapFromContext () =
    let jitAllocPtr = Marshal.ReadInt64(Context.contextPtr)
    if jitAllocPtr > 0L then
        Heap.get().SyncWithJitAllocPtr(nativeint jitAllocPtr)

let private syncAllocPtrToContext () =
    Marshal.WriteInt64(Context.contextPtr, int64 (Heap.get().FreePtr()))

let private setPropertyNativeCore (initialObjPtr: nativeint) (propertyName: string) (hash: int64) (nameStr: int32) (nameSymbol: int32) (value: int32) : unit =
    let ctx = Js.Runtime.Context.contextPtr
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
    let resolveForwardingPtr (ptr: nativeint) =
        let mutable cur = ptr
        let mutable tag = Marshal.ReadInt32(cur) &&& 0xFF
        let mutable guard = 0
        while tag = 7 && guard < 32 do
            let forwarded = Marshal.ReadInt32(cur + 4n)
            cur <- nativeint (Js.Value.Tagged.heapAbsolute forwarded)
            tag <- Marshal.ReadInt32(cur) &&& 0xFF
            guard <- guard + 1
        cur
    let mutable objPtr = resolveForwardingPtr initialObjPtr
    let currentGlobalOffAtEntry = Js.Runtime.Context.readCtx32 (int Js.Runtime.Context.ContextOffsets.GlobalThis)
    let initialWasGlobalThis =
        currentGlobalOffAtEntry <> 0 && nativeint (Js.Value.Tagged.heapAbsolute currentGlobalOffAtEntry) = initialObjPtr
    if initialWasGlobalThis && objPtr <> initialObjPtr then
        let liveGlobalOffset = int32 (int64 objPtr - int64 Js.Value.Tagged.heapBase)
        Js.Runtime.Context.writeCtx32 (int Js.Runtime.Context.ContextOffsets.GlobalThis) liveGlobalOffset
    let objectSlotCapacity (ptr: nativeint) =
        let header = Marshal.ReadInt32(ptr)
        max 0 ((header >>> 16) - 1)
    let ensureObjectSlotCapacity requiredSlot =
        let capacity = objectSlotCapacity objPtr
        if requiredSlot >= capacity then
            syncHeapFromContext()
            let newCapacity = max (requiredSlot + 1) (max 8 (capacity * 2))
            let oldPtr = objPtr
            let currentGlobalOff = Js.Runtime.Context.readCtx32 (int Js.Runtime.Context.ContextOffsets.GlobalThis)
            let isGlobalThis =
                initialWasGlobalThis || (currentGlobalOff <> 0 && nativeint (Js.Value.Tagged.heapAbsolute currentGlobalOff) = oldPtr)
            let oldShape = Marshal.ReadInt32(oldPtr + 4n)
            let newPtr = Heap.get().AllocObject(newCapacity)
            Marshal.WriteInt32(newPtr + 4n, oldShape)
            for slot = 0 to capacity - 1 do
                Marshal.WriteInt32(newPtr + nativeint (8 + slot * 4), Marshal.ReadInt32(oldPtr + nativeint (8 + slot * 4)))
            let newOffset = int32 (int64 newPtr - int64 Js.Value.Tagged.heapBase)
            Marshal.WriteInt32(oldPtr, 7)
            Marshal.WriteInt32(oldPtr + 4n, newOffset)
            if isGlobalThis then
                Js.Runtime.Context.writeCtx32 (int Js.Runtime.Context.ContextOffsets.GlobalThis) newOffset
            objPtr <- newPtr
            syncAllocPtrToContext()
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
        let rawNameBits = Marshal.ReadInt32(pdAddr + 12n)
        let descSymbol = Marshal.ReadInt32(pdAddr + 16n)
        if (descSymbol <> Js.Runtime.NameSymbols.Invalid && descSymbol = nameSymbol)
           || (h = hash && descriptorNameMatches propertyName h rawNameBits) then
            let rawSlotAndFlags = Marshal.ReadInt32(pdAddr + 8n)
            let rawFlags = (rawSlotAndFlags >>> 16) &&& 0xFF
            let writable =
                if (rawFlags &&& 0x80) <> 0 then
                    let effectiveFlags = rawFlags &&& 0x7F
                    (effectiveFlags &&& 0x1) <> 0
                else
                    true
            if writable then
                let si = rawSlotAndFlags &&& 0xFFFF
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
            Marshal.WriteInt32(dstPdAddr + 16n, Marshal.ReadInt32(srcPdAddr + 16n))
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
        Marshal.WriteInt32(newPdAddr + 16n, nameSymbol)
        ensureObjectSlotCapacity newSlotIdx
        // Update object's shapeId
        Marshal.WriteInt32(objPtr + 4n, int32 newShapeId)
        // Write value to new slot
        Marshal.WriteInt32(objPtr + nativeint (8 + newSlotIdx * 4), value)

/// Set a property on a heap object using the NATIVE shape table.
/// This mimics the JIT obj_set_prop builtin but runs from managed code.
/// Must be used instead of JsObject.setProperty for objects accessed by JIT IC.
let setPropertyNative (objPtr: nativeint) (propertyName: string) (value: int32) : unit =
    let heap = Js.Runtime.Heap.get()
    let hash = Js.Runtime.Builtins.hashPropertyName propertyName
    propertyHashToName.[hash] <- propertyName
    let nameSymbol = Js.Runtime.NameSymbols.internName propertyName
    let nameStr = Js.Runtime.NameSymbols.stringBits nameSymbol
    setPropertyNativeCore objPtr propertyName hash nameStr nameSymbol value

let private setNativePropertyDescriptorFlags (objPtr: nativeint) (propertyName: string) (flags: int) : unit =
    let ctx = Js.Runtime.Context.contextPtr
    let shapeTableBase = Marshal.ReadInt64(ctx + nativeint (int Js.Runtime.Context.ContextOffsets.ShapeTableBase))
    let nameSymbol = Js.Runtime.NameSymbols.tryFindName propertyName
    if shapeTableBase <> 0L then
        let maxPB = MaxPropsPerBlock
        let shapeDescSize = int64 ShapeDescriptorSize
        let shapeHeaderSize = nativeint (Marshal.SizeOf<ShapeHeader>())
        let propDescSize = nativeint (Marshal.SizeOf<PropDescriptor>())
        let shapeId = int64 (Marshal.ReadInt32(objPtr + 4n))
        let tableIdx = shapeId >>> 8
        let mutable blkAddr = nativeint (shapeTableBase + tableIdx * shapeDescSize)
        let propCount = Marshal.ReadInt32(blkAddr)
        let mutable bj = 0
        let mutable i = 0
        let mutable found = false
        while i < propCount && not found do
            if bj >= maxPB then
                blkAddr <- nativeint (Marshal.ReadInt64(blkAddr + shapeHeaderSize + nativeint (MaxPropsPerBlock * int propDescSize)))
                bj <- 0
            let pdAddr = blkAddr + shapeHeaderSize + nativeint (bj * int propDescSize)
            let h = Marshal.ReadInt64(pdAddr)
            let rawNameBits = Marshal.ReadInt32(pdAddr + 12n)
            let descSymbol = Marshal.ReadInt32(pdAddr + 16n)
            if (descSymbol <> Js.Runtime.NameSymbols.Invalid && descSymbol = nameSymbol)
               || descriptorNameMatches propertyName h rawNameBits then
                let slotIndex = Marshal.ReadInt32(pdAddr + 8n) &&& 0xFFFF
                Marshal.WriteInt32(pdAddr + 8n, slotIndex ||| (flags <<< 16))
                found <- true
            bj <- bj + 1
            i <- i + 1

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
    let nameSymbol = Js.Runtime.NameSymbols.tryFindName propertyName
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
        let rawNameBits = Marshal.ReadInt32(pdAddr + 12n)
        let descSymbol = Marshal.ReadInt32(pdAddr + 16n)
        if (descSymbol <> Js.Runtime.NameSymbols.Invalid && descSymbol = nameSymbol)
           || descriptorNameMatches propertyName h rawNameBits then
            let si = Marshal.ReadInt32(pdAddr + 8n) &&& 0xFFFF
            value <- int64 (Marshal.ReadInt32(objPtr + nativeint (8 + si * 4)))
            found <- true
        bj <- bj + 1
        i <- i + 1

    value

let private hasPropertyNative (objPtr: nativeint) (propertyName: string) : bool =
    let ctx = Js.Runtime.Context.contextPtr
    let hash = Js.Runtime.Builtins.hashPropertyName propertyName
    let nameSymbol = Js.Runtime.NameSymbols.tryFindName propertyName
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
    let mutable bj = 0
    let mutable i = 0
    while i < curPropCount && not found do
        if bj >= maxPB then
            blkAddr <- nativeint (Marshal.ReadInt64(blkAddr + shapeHeaderSize + nativeint (MaxPropsPerBlock * int propDescSize)))
            bj <- 0
        let pdAddr = blkAddr + shapeHeaderSize + nativeint (bj * int propDescSize)
        let h = Marshal.ReadInt64(pdAddr)
        let rawNameBits = Marshal.ReadInt32(pdAddr + 12n)
        let descSymbol = Marshal.ReadInt32(pdAddr + 16n)
        if (descSymbol <> Js.Runtime.NameSymbols.Invalid && descSymbol = nameSymbol)
           || descriptorNameMatches propertyName h rawNameBits then
            let rawSlotAndFlags = Marshal.ReadInt32(pdAddr + 8n)
            let slotIdx = rawSlotAndFlags &&& 0xFFFF
            let slotVal = Marshal.ReadInt32(objPtr + nativeint (8 + slotIdx * 4))
            let rawFlags = (rawSlotAndFlags >>> 16) &&& 0xFF
            let effectiveFlags = if (rawFlags &&& 0x80) <> 0 then rawFlags &&& 0x7F else 7
            let hasAccessor = (effectiveFlags &&& 0x18) <> 0
            found <- int64 slotVal <> 7L || hasAccessor
        bj <- bj + 1
        i <- i + 1
    found

let normalizeForwardedHeapValue (value: int64) : int64 =
    let bits = int32 value
    if Js.Value.Tagged.isHeap bits && bits <> 0 then
        try
            let heap = Js.Runtime.Heap.get()
            let heapSize = max 1 heap.Size
            let permSize = max 32768 (heapSize / 10)
            let maxOffsetExclusive = int64 heapSize + int64 permSize
            let inline isPlausibleOffset (off: int32) =
                let v = int64 off
                v >= 8L && v < maxOffsetExclusive && (v &&& 7L) = 0L
            if not (isPlausibleOffset bits) then
                value
            else
                let mutable absPtr = nativeint (Js.Value.Tagged.heapAbsolute bits)
                let mutable headerTag = int64 (Marshal.ReadInt32(absPtr)) &&& 0xFFL
                let mutable hops = 0
                let mutable valid = true
                while valid && headerTag = 7L && hops < 32 do
                    let forwarded = Marshal.ReadInt32(absPtr + 4n)
                    if not (isPlausibleOffset forwarded) then
                        valid <- false
                    else
                        absPtr <- nativeint (Js.Value.Tagged.heapAbsolute forwarded)
                        headerTag <- int64 (Marshal.ReadInt32(absPtr)) &&& 0xFFL
                        hops <- hops + 1
                if not valid then
                    value
                else
                    int64 (int32 (int64 absPtr - int64 Js.Value.Tagged.heapBase))
        with
        | :? System.AccessViolationException
        | :? System.NullReferenceException
        | :? System.ArgumentException -> value
    else
        value

let private dynamicObjectKey objBits =
    normalizeForwardedHeapValue objBits

let private dynamicStringKeyName keyBits =
    let liveKey = normalizeForwardedHeapValue keyBits
    let keyPtr = nativeint (Js.Value.Tagged.heapAbsolute (int32 liveKey))
    Js.Runtime.Heap.readString keyPtr

let private findDynamicEntry (entries: Collections.Generic.List<DynamicPropertyEntry>) name =
    let mutable i = 0
    let mutable found = -1
    while i < entries.Count && found < 0 do
        if entries.[i].Name = name then found <- i
        i <- i + 1
    found

let private refreshDynamicPropertyKeys () =
    let rewrites = ResizeArray<int64 * int64 * Collections.Generic.List<DynamicPropertyEntry>>()
    for KeyValue(oldKey, entries) in dynamicPropertiesByObjectBits do
        let newKey = normalizeForwardedHeapValue oldKey
        if newKey <> oldKey then
            rewrites.Add(oldKey, newKey, entries)
    for oldKey, newKey, entries in rewrites do
        dynamicPropertiesByObjectBits.Remove(oldKey) |> ignore
        dynamicPropertiesByObjectBits.[newKey] <- entries

let tryGetDynamicStringProperty (objBits: int64) (name: string) : int64 option =
    let objKey = dynamicObjectKey objBits
    match dynamicPropertiesByObjectBits.TryGetValue objKey with
    | true, entries ->
        let idx = findDynamicEntry entries name
        if idx >= 0 then Some(readHiddenCarrierRootSlot entries.[idx].ValueRootSlot |> normalizeForwardedHeapValue)
        else None
    | _ ->
        refreshDynamicPropertyKeys ()
        match dynamicPropertiesByObjectBits.TryGetValue objKey with
        | true, entries ->
            let idx = findDynamicEntry entries name
            if idx >= 0 then Some(readHiddenCarrierRootSlot entries.[idx].ValueRootSlot |> normalizeForwardedHeapValue)
            else None
        | _ -> None

let tryGetDynamicStringKeyProperty (objBits: int64) (keyBits: int64) : int64 option =
    tryGetDynamicStringProperty objBits (dynamicStringKeyName keyBits)

let setDynamicStringKeyProperty (objBits: int64) (keyBits: int64) (valueBits: int64) : int64 =
    let objKey = dynamicObjectKey objBits
    let keyLive = normalizeForwardedHeapValue keyBits
    let name = dynamicStringKeyName keyLive
    let entries =
        match dynamicPropertiesByObjectBits.TryGetValue objKey with
        | true, existing -> existing
        | _ ->
            let created = Collections.Generic.List<DynamicPropertyEntry>()
            dynamicPropertiesByObjectBits.[objKey] <- created
            created
    let valueLive = normalizeForwardedHeapValue valueBits
    let idx = findDynamicEntry entries name
    if idx >= 0 then
        writeHiddenCarrierRootSlot entries.[idx].ValueRootSlot valueLive
    else
        let keyRootSlot = allocHiddenCarrierRootSlot keyLive
        let valueRootSlot = allocHiddenCarrierRootSlot valueLive
        entries.Add({ Name = name; KeyRootSlot = keyRootSlot; ValueRootSlot = valueRootSlot })
    valueLive

let enumerateDynamicStringKeys (objBits: int64) : int64 array =
    let liveEntryKey (entry: DynamicPropertyEntry) =
        let valueBits = readHiddenCarrierRootSlot entry.ValueRootSlot |> normalizeForwardedHeapValue
        if valueBits = 7L then
            None
        else
            Some(readHiddenCarrierRootSlot entry.KeyRootSlot |> normalizeForwardedHeapValue)
    let objKey = dynamicObjectKey objBits
    match dynamicPropertiesByObjectBits.TryGetValue objKey with
    | true, entries ->
        entries
        |> Seq.choose liveEntryKey
        |> Seq.toArray
    | _ ->
        refreshDynamicPropertyKeys ()
        match dynamicPropertiesByObjectBits.TryGetValue objKey with
        | true, entries ->
            entries
            |> Seq.choose liveEntryKey
            |> Seq.toArray
        | _ -> [||]

let private resolveForwardedObjectPtr (objBits: int32) =
    try
        let heap = Js.Runtime.Heap.get()
        let heapSize = max 1 heap.Size
        let permSize = max 32768 (heapSize / 10)
        let maxOffsetExclusive = int64 heapSize + int64 permSize
        let inline isPlausibleOffset (off: int32) =
            let v = int64 off
            v >= 8L && v < maxOffsetExclusive && (v &&& 7L) = 0L
        if not (isPlausibleOffset objBits) then
            0n
        else
            let mutable absPtr = nativeint (Js.Value.Tagged.heapAbsolute objBits)
            let mutable headerTag = int64 (Marshal.ReadInt32(absPtr)) &&& 0xFFL
            let mutable hops = 0
            let mutable valid = true
            while valid && headerTag = 7L && hops < 32 do
                let forwarded = Marshal.ReadInt32(absPtr + 4n)
                if not (isPlausibleOffset forwarded) then
                    valid <- false
                else
                    absPtr <- nativeint (Js.Value.Tagged.heapAbsolute forwarded)
                    headerTag <- int64 (Marshal.ReadInt32(absPtr)) &&& 0xFFL
                    hops <- hops + 1
            if valid then absPtr else 0n
    with
    | :? System.AccessViolationException
    | :? System.NullReferenceException
    | :? System.ArgumentException -> 0n

let private tryNormalizeHeapSymbolBits (bits: int64) =
    let liveBits = normalizeForwardedHeapValue bits
    let raw = int32 liveBits
    if raw <> 0 && Js.Value.Tagged.isHeap raw then
        let ptr = resolveForwardedObjectPtr raw
        if ptr <> 0n && Marshal.ReadByte(ptr) = byte HeapTag.Symbol then
            Some(int64 (int32 (int64 ptr - int64 Js.Value.Tagged.heapBase)))
        else
            None
    else
        None

let private tryParseInternalSymbolName (name: string) =
    if String.IsNullOrEmpty name || name.Length < 3 || name.[0] <> '@' || name.[1] <> '@' then
        None
    elif name.Length = 3 && name.[2] >= '1' && name.[2] <= '4' then
        let id = int32 (int name.[2] - int '0')
        Some(int64 (Js.Value.Tagged.mkSymbol id))
    elif name.Length > 3 && name.[2] = 's' then
        let mutable i = 3
        let mutable acc = 0L
        let mutable valid = true
        while i < name.Length && valid do
            let ch = name.[i]
            if ch < '0' || ch > '9' then
                valid <- false
            else
                let digit = int64 (int ch - int '0')
                if acc > (int64 Int32.MaxValue - digit) / 10L then
                    valid <- false
                else
                    acc <- acc * 10L + digit
            i <- i + 1
        if valid && acc <> 0L && (acc &&& 7L) = 0L then
            tryNormalizeHeapSymbolBits acc
        else
            None
    else
        None

let trySymbolValueFromInternalNameBits (nameBits: int64) =
    let liveNameBits = normalizeForwardedHeapValue nameBits
    match tryNormalizeHeapSymbolBits liveNameBits with
    | Some symbolBits -> Some symbolBits
    | None ->
        let raw = int32 liveNameBits
        if raw <> 0 && Js.Value.Tagged.isHeap raw then
            let ptr = resolveForwardedObjectPtr raw
            if ptr <> 0n && Marshal.ReadByte(ptr) = byte HeapTag.String then
                try
                    Js.Runtime.Heap.readString ptr |> tryParseInternalSymbolName
                with _ ->
                    None
            else
                None
        else
            None

let private ensureFunctionPrototypeConstructorProperty (protoBits: int64) (fnBits: int64) : unit =
    let protoBits = normalizeForwardedHeapValue protoBits
    if Js.Value.Tagged.isHeap (int32 protoBits) && protoBits <> 0L then
        let protoPtr = resolveForwardedObjectPtr (int32 protoBits)
        if protoPtr <> 0n && Marshal.ReadByte(protoPtr) = byte HeapTag.Object then
            let fnBits = normalizeForwardedHeapValue fnBits
            let existing = getPropertyNative protoPtr "constructor" |> normalizeForwardedHeapValue
            if existing <> fnBits then
                setPropertyNative protoPtr "constructor" (int32 fnBits)
                setNativePropertyDescriptorFlags protoPtr "constructor" 0x85

let private ensureWritableTargetPtr (objBits: int64) =
    let bits = int32 objBits
    if not (Js.Value.Tagged.isHeap bits) || bits = 0 then
        0n
    else
        let ptr = resolveForwardedObjectPtr bits
        if ptr = 0n then
            0n
        else
            let headerTag = int64 (Marshal.ReadInt32(ptr)) &&& 0xFFL
            if headerTag = int64 HeapTag.Function then
                let companionRaw = int64 (Marshal.ReadInt32(ptr + 8n))
                if (companionRaw &&& Tag.Mask) = Tag.Heap && companionRaw <> 0L then
                    let compPtr = resolveForwardedObjectPtr (int32 companionRaw)
                    let compTag =
                        if compPtr <> 0n then int64 (Marshal.ReadInt32(compPtr)) &&& 0xFFL
                        else -1L
                    if compTag = int64 HeapTag.Object then
                        compPtr
                    else
                        let newCompPtr = Heap.get().AllocObject(8)
                        let compOff = int32 (int64 newCompPtr - int64 Js.Value.Tagged.heapBase)
                        Marshal.WriteInt32(ptr + 8n, compOff)
                        newCompPtr
                else
                    let newCompPtr = Heap.get().AllocObject(8)
                    let compOff = int32 (int64 newCompPtr - int64 Js.Value.Tagged.heapBase)
                    Marshal.WriteInt32(ptr + 8n, compOff)
                    newCompPtr
            else
                ptr

let private allocateHiddenCarrierObject () =
    let jitAllocPtr = Js.Runtime.Context.readCtx64 (int Js.Runtime.Context.ContextOffsets.AllocPtr)
    if jitAllocPtr > 0L then
        Js.Runtime.Heap.get().SyncWithJitAllocPtr(nativeint jitAllocPtr)
    // Hidden carriers store engine-private slot payloads by hiddenSlotIndex.
    let ptr = Js.Runtime.Heap.get().AllocObject(hiddenSlotCapacity)
    for i = 0 to hiddenSlotCapacity - 1 do
        Marshal.WriteInt32(ptr + nativeint (8 + i * 4), int32 jsUndefined)
    Js.Runtime.Context.writeCtx64 (int Js.Runtime.Context.ContextOffsets.AllocPtr) (int64 (Js.Runtime.Heap.get().FreePtr()))
    ptr

let private refreshHiddenCarrierKeys () =
    let rewrites = ResizeArray<int64 * int64 * int64 * int>()
    for KeyValue(oldKey, carrierBits) in hiddenCarrierByObjectBits do
        let newKey = normalizeForwardedHeapValue oldKey
        let rootSlot =
            match hiddenCarrierRootSlotByObjectBits.TryGetValue oldKey with
            | true, slot -> slot
            | _ -> -1
        let liveCarrierBits =
            if rootSlot >= 0 then readHiddenCarrierRootSlot rootSlot
            else normalizeForwardedHeapValue carrierBits
        if newKey <> oldKey || liveCarrierBits <> carrierBits then
            rewrites.Add(oldKey, newKey, liveCarrierBits, rootSlot)
    for oldKey, newKey, carrierBits, rootSlot in rewrites do
        hiddenCarrierByObjectBits.Remove(oldKey) |> ignore
        hiddenCarrierByObjectBits.[newKey] <- carrierBits
        if rootSlot >= 0 then
            hiddenCarrierRootSlotByObjectBits.Remove(oldKey) |> ignore
            hiddenCarrierRootSlotByObjectBits.[newKey] <- rootSlot

let private tryGetObjectHiddenCarrierPtr (objBits: int64) =
    let key = normalizeForwardedHeapValue objBits
    match hiddenCarrierByObjectBits.TryGetValue key with
    | true, carrierBits ->
        let carrierBits =
            match hiddenCarrierRootSlotByObjectBits.TryGetValue key with
            | true, slot when slot >= 0 -> readHiddenCarrierRootSlot slot
            | _ -> normalizeForwardedHeapValue carrierBits
        hiddenCarrierByObjectBits.[key] <- carrierBits
        let ptr = resolveForwardedObjectPtr (int32 carrierBits)
        if ptr <> 0n && Marshal.ReadByte(ptr) = byte HeapTag.Object then Some ptr else None
    | _ ->
        refreshHiddenCarrierKeys ()
        match hiddenCarrierByObjectBits.TryGetValue key with
        | true, carrierBits ->
            let carrierBits =
                match hiddenCarrierRootSlotByObjectBits.TryGetValue key with
                | true, slot when slot >= 0 -> readHiddenCarrierRootSlot slot
                | _ -> normalizeForwardedHeapValue carrierBits
            hiddenCarrierByObjectBits.[key] <- carrierBits
            let ptr = resolveForwardedObjectPtr (int32 carrierBits)
            if ptr <> 0n && Marshal.ReadByte(ptr) = byte HeapTag.Object then Some ptr else None
        | _ -> None

let private ensureObjectHiddenCarrierPtr (objBits: int64) =
    match tryGetObjectHiddenCarrierPtr objBits with
    | Some ptr -> Some ptr
    | None ->
        let key = normalizeForwardedHeapValue objBits
        let ptr = allocateHiddenCarrierObject ()
        let bits = int64 ptr - int64 Js.Value.Tagged.heapBase
        hiddenCarrierByObjectBits.[key] <- bits
        let slot = allocHiddenCarrierRootSlot bits
        if slot >= 0 then hiddenCarrierRootSlotByObjectBits.[key] <- slot
        Some ptr

let tryGetDirectPrototypeBits (objBits: int64) =
    let bits = int32 objBits
    if not (Js.Value.Tagged.isHeap bits) || bits = 0 then
        None
    else
        let objPtr = resolveForwardedObjectPtr bits
        if objPtr = 0n then
            None
        else
            let heapTag = Marshal.ReadByte(objPtr) |> int64
            if heapTag = int64 HeapTag.Function then
                let shadowBits =
                    match tryGetObjectHiddenCarrierPtr objBits with
                    | None -> int64 jsUndefined
                    | Some targetPtr ->
                        let slotIdx = hiddenSlotIndex HiddenSlot.ProtoShadow
                        int64 (Marshal.ReadInt32(targetPtr + nativeint (8 + slotIdx * 4))) |> normalizeForwardedHeapValue
                if shadowBits <> 0L && shadowBits <> int64 jsUndefined && shadowBits <> int64 jsNull then
                    Some shadowBits
                else
                    let functionProtoBits =
                        readCtx64 (int ContextOffsets.FunctionProtoAddr)
                        |> normalizeForwardedHeapValue
                    if functionProtoBits <> 0L && functionProtoBits <> int64 jsUndefined && functionProtoBits <> int64 jsNull then
                        Some functionProtoBits
                    else
                        None
            elif heapTag = int64 HeapTag.Array then
                let shadowBits =
                    match tryGetObjectHiddenCarrierPtr objBits with
                    | None -> int64 jsUndefined
                    | Some targetPtr ->
                        let slotIdx = hiddenSlotIndex HiddenSlot.ProtoShadow
                        int64 (Marshal.ReadInt32(targetPtr + nativeint (8 + slotIdx * 4))) |> normalizeForwardedHeapValue
                if shadowBits <> 0L && shadowBits <> int64 jsUndefined && shadowBits <> int64 jsNull then
                    Some shadowBits
                else
                    let arrayProtoBits =
                        readCtx64 (int ContextOffsets.ArrayProtoAddr)
                        |> normalizeForwardedHeapValue
                    if arrayProtoBits <> 0L && arrayProtoBits <> int64 jsUndefined && arrayProtoBits <> int64 jsNull then
                        Some arrayProtoBits
                    else
                        None
            else
                let shadowBits =
                    match tryGetObjectHiddenCarrierPtr objBits with
                    | None -> int64 jsUndefined
                    | Some targetPtr ->
                        let slotIdx = hiddenSlotIndex HiddenSlot.ProtoShadow
                        int64 (Marshal.ReadInt32(targetPtr + nativeint (8 + slotIdx * 4))) |> normalizeForwardedHeapValue
                let ctx = Js.Runtime.Context.contextPtr
                let shapeTableBase = Marshal.ReadInt64(ctx + nativeint (int Js.Runtime.Context.ContextOffsets.ShapeTableBase))
                let defaultObjectProto () =
                    let objectProtoBits =
                        readCtx64 (int ContextOffsets.ObjectProtoAddr)
                        |> normalizeForwardedHeapValue
                    if objectProtoBits <> 0L && objectProtoBits <> int64 jsUndefined && objectProtoBits <> int64 jsNull then
                        Some objectProtoBits
                    else
                        None
                if shadowBits <> 0L && shadowBits <> int64 jsUndefined && shadowBits <> int64 jsNull then
                    Some shadowBits
                elif shapeTableBase = 0L then
                    defaultObjectProto ()
                else
                    let shapeDescSize = int64 ShapeDescriptorSize
                    let shapeId = int64 (Marshal.ReadInt32(objPtr + 4n))
                    let tableIdx = shapeId >>> 8
                    let blkAddr = nativeint (shapeTableBase + tableIdx * shapeDescSize)
                    let flags = Marshal.ReadInt32(blkAddr + 8n)
                    if flags &&& 1 = 1 then
                        let protoBits = int64 (Marshal.ReadInt32(objPtr + 8n)) |> normalizeForwardedHeapValue
                        if protoBits <> 0L && protoBits <> int64 jsUndefined && protoBits <> int64 jsNull then Some protoBits else None
                    else
                        let slot0Bits = int64 (Marshal.ReadInt32(objPtr + 8n)) |> normalizeForwardedHeapValue
                        if slot0Bits = int64 jsNull then None
                        else defaultObjectProto ()

let private wouldCreatePrototypeCycle (objBits: int64) (protoBits: int64) =
    if protoBits = int64 jsNull || protoBits = int64 jsUndefined || protoBits = 0L then
        false
    else
        let mutable cur = protoBits
        let mutable guard = 0
        let mutable found = false
        while not found
              && cur <> int64 jsNull
              && cur <> int64 jsUndefined
              && cur <> 0L
              && guard < 1024 do
            if cur = objBits then
                found <- true
            else
                cur <- tryGetDirectPrototypeBits cur |> Option.defaultValue (int64 jsNull)
                guard <- guard + 1
        found

let private isValidPrototypeValueBits (protoBits: int64) =
    let protoBits = normalizeForwardedHeapValue protoBits
    if protoBits = int64 jsNull then
        true
    else
        let value = JsValue.FromBits(int32 protoBits)
        value.IsObject || value.IsArray || value.IsFunction

let private setDirectPrototypeBits (objBits: int64) (protoBits: int64) =
    let protoBits = normalizeForwardedHeapValue protoBits
    if not (isValidPrototypeValueBits protoBits) then
        ()
    elif wouldCreatePrototypeCycle objBits protoBits then
        ()
    else
        let bits = int32 objBits
        if Js.Value.Tagged.isHeap bits && bits <> 0 then
            let mutable objPtr = resolveForwardedObjectPtr bits
            if objPtr <> 0n then
                let heapTag = Marshal.ReadByte(objPtr) |> int64
                match ensureObjectHiddenCarrierPtr objBits with
                | Some targetPtr ->
                    let slotIdx = hiddenSlotIndex HiddenSlot.ProtoShadow
                    Marshal.WriteInt32(targetPtr + nativeint (8 + slotIdx * 4), int32 protoBits)
                | None -> ()
                if heapTag = int64 HeapTag.Function then
                    ()
                elif heapTag = int64 HeapTag.Array then
                    ()
                elif heapTag <> int64 HeapTag.Object && heapTag <> int64 HeapTag.Symbol then
                    ()
                else
                    let ctx = Js.Runtime.Context.contextPtr
                    let shapeTableBase = Marshal.ReadInt64(ctx + nativeint (int Js.Runtime.Context.ContextOffsets.ShapeTableBase))
                    if shapeTableBase <> 0L then
                        let shapeDescSize = int64 ShapeDescriptorSize
                        let shapeHeaderSize = nativeint (Marshal.SizeOf<ShapeHeader>())
                        let propDescSize = nativeint (Marshal.SizeOf<PropDescriptor>())
                        let maxPB = MaxPropsPerBlock
                        let blockAddr tableIdx = nativeint (shapeTableBase + tableIdx * shapeDescSize)
                        let nextBlockAddrOf (blkAddr: nativeint) =
                            Marshal.ReadInt64(blkAddr + shapeHeaderSize + nativeint (maxPB * int propDescSize))
                        let writeNextBlockAddr (blkAddr: nativeint) (nextAddr: int64) =
                            Marshal.WriteInt64(blkAddr + shapeHeaderSize + nativeint (maxPB * int propDescSize), nextAddr)
                        let propDescAddr (blkAddr: nativeint) (slotIndex: int) =
                            blkAddr + shapeHeaderSize + nativeint (slotIndex * int propDescSize)
                        let objectSlotCapacity (ptr: nativeint) =
                            let header = Marshal.ReadInt32(ptr)
                            max 0 ((header >>> 16) - 1)
                        let ensureObjectSlotCapacity requiredSlot =
                            let capacity = objectSlotCapacity objPtr
                            if requiredSlot >= capacity then
                                syncHeapFromContext()
                                let newCapacity = max (requiredSlot + 1) (max 8 (capacity * 2))
                                let oldPtr = objPtr
                                let currentGlobalOff = Js.Runtime.Context.readCtx32 (int Js.Runtime.Context.ContextOffsets.GlobalThis)
                                let isGlobalThis =
                                    currentGlobalOff <> 0
                                    && nativeint (Js.Value.Tagged.heapAbsolute currentGlobalOff) = oldPtr
                                let oldShape = Marshal.ReadInt32(oldPtr + 4n)
                                let newPtr = Heap.get().AllocObject(newCapacity)
                                Marshal.WriteInt32(newPtr + 4n, oldShape)
                                for slot = 0 to capacity - 1 do
                                    Marshal.WriteInt32(newPtr + nativeint (8 + slot * 4), Marshal.ReadInt32(oldPtr + nativeint (8 + slot * 4)))
                                let newOffset = int32 (int64 newPtr - int64 Js.Value.Tagged.heapBase)
                                Marshal.WriteInt32(oldPtr, 7)
                                Marshal.WriteInt32(oldPtr + 4n, newOffset)
                                if isGlobalThis then
                                    Js.Runtime.Context.writeCtx32 (int Js.Runtime.Context.ContextOffsets.GlobalThis) newOffset
                                objPtr <- newPtr
                                syncAllocPtrToContext()
                        let shapeId = int64 (Marshal.ReadInt32(objPtr + 4n))
                        let tableIdx = shapeId >>> 8
                        let blkAddr = blockAddr tableIdx
                        let flags = Marshal.ReadInt32(blkAddr + 8n)
                        if flags &&& 1 = 1 then
                            Marshal.WriteInt32(objPtr + 8n, int32 protoBits)
                        else
                            let curPropCount = Marshal.ReadInt32(blkAddr)
                            ensureObjectSlotCapacity curPropCount
                            let shapeCount = Marshal.ReadInt64(ctx + nativeint (int Js.Runtime.Context.ContextOffsets.ShapeCount))
                            Marshal.WriteInt64(ctx + nativeint (int Js.Runtime.Context.ContextOffsets.ShapeCount), shapeCount + 1L)
                            let newShapeId = (shapeCount <<< 8) ||| 2L
                            let newBlockAddr = blockAddr shapeCount
                            Marshal.WriteInt32(newBlockAddr, curPropCount)
                            let rawSize = 8 + (curPropCount + 1) * 4
                            Marshal.WriteInt32(newBlockAddr + 4n, (rawSize + 7) &&& ~~~7)
                            Marshal.WriteInt32(newBlockAddr + 8n, flags ||| 1)
                            Marshal.WriteInt32(newBlockAddr + 12n, 0)

                            let mutable srcBlkAddr = blkAddr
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
                                    writeNextBlockAddr dstBlkAddr (int64 ovBlkAddr)
                                    Marshal.WriteInt32(ovBlkAddr, 0)
                                    Marshal.WriteInt32(ovBlkAddr + 4n, 0)
                                    Marshal.WriteInt32(ovBlkAddr + 8n, 0)
                                    Marshal.WriteInt32(ovBlkAddr + 12n, 0)
                                    dstBlkAddr <- ovBlkAddr
                                    dstJ <- 0
                                let srcPdAddr = propDescAddr srcBlkAddr srcJ
                                let dstPdAddr = propDescAddr dstBlkAddr dstJ
                                Marshal.WriteInt64(dstPdAddr, Marshal.ReadInt64(srcPdAddr))
                                let rawSlotAndFlags = Marshal.ReadInt32(srcPdAddr + 8n)
                                let oldSlot = rawSlotAndFlags &&& 0xFFFF
                                let rawFlags = rawSlotAndFlags &&& ~~~0xFFFF
                                Marshal.WriteInt32(dstPdAddr + 8n, rawFlags ||| (oldSlot + 1))
                                Marshal.WriteInt32(dstPdAddr + 12n, Marshal.ReadInt32(srcPdAddr + 12n))
                                Marshal.WriteInt32(dstPdAddr + 16n, Marshal.ReadInt32(srcPdAddr + 16n))
                                srcJ <- srcJ + 1
                                dstJ <- dstJ + 1
                                ci <- ci + 1

                            Marshal.WriteInt32(objPtr + 4n, int32 newShapeId)
                            for si in curPropCount - 1 .. -1 .. 0 do
                                let slotValue = Marshal.ReadInt32(objPtr + nativeint (8 + si * 4))
                                Marshal.WriteInt32(objPtr + nativeint (8 + (si + 1) * 4), slotValue)
                            Marshal.WriteInt32(objPtr + 8n, int32 protoBits)

let private shouldTraceProtoOps () =
    System.Environment.GetEnvironmentVariable("JS_TRACE_PROTO_OPS") = "1"

let resolveOrdinaryObject (objBits: int64) =
    let tag = objBits &&& 7L
    if tag = 0L && objBits <> 0L then
        let absPtr = resolveForwardedObjectPtr (int32 objBits)
        if absPtr = 0n then
            None
        else
            let heapTag = Marshal.ReadByte(absPtr) |> int64
            if heapTag = int64 HeapTag.Function then
                let companionRaw = int64 (Marshal.ReadInt32(absPtr + 8n))
                if (companionRaw &&& 7L) = 0L && companionRaw <> 0L then
                    let actualAbsPtr = resolveForwardedObjectPtr (int32 companionRaw)
                    if actualAbsPtr <> 0n && Marshal.ReadByte(actualAbsPtr) = byte HeapTag.Object then Some actualAbsPtr else None
                else None
            elif heapTag = int64 HeapTag.Object || heapTag = int64 HeapTag.Symbol then
                Some absPtr
            else
                None
    else
        None

let private ensureFunctionCompanionObjectPtr (fnBits: int64) =
    let absPtr = resolveForwardedObjectPtr (int32 fnBits)
    if absPtr = 0n then
        None
    else
        let heapTag = Marshal.ReadByte(absPtr) |> int64
        if heapTag <> int64 HeapTag.Function then
            None
        else
            let allocateCompanion () =
                let jitAllocPtr = Js.Runtime.Context.readCtx64 (int Js.Runtime.Context.ContextOffsets.AllocPtr)
                if jitAllocPtr > 0L then
                    Js.Runtime.Heap.get().SyncWithJitAllocPtr(nativeint jitAllocPtr)
                let ptr = Js.Runtime.Heap.get().AllocObject(8)
                let off = int64 ptr - int64 Js.Value.Tagged.heapBase
                Marshal.WriteInt32(absPtr + 8n, int32 off)
                Js.Runtime.Context.writeCtx64 (int Js.Runtime.Context.ContextOffsets.AllocPtr) (int64 (Js.Runtime.Heap.get().FreePtr()))
                ptr
            let companionRaw = int64 (Marshal.ReadInt32(absPtr + 8n))
            if (companionRaw &&& 7L) = 0L && companionRaw <> 0L then
                let actualAbsPtr = resolveForwardedObjectPtr (int32 companionRaw)
                if actualAbsPtr <> 0n && Marshal.ReadByte(actualAbsPtr) = byte HeapTag.Object then Some actualAbsPtr else Some (allocateCompanion())
            else
                Some (allocateCompanion())

let private tryGetArrayCompanionObjectPtr (arrBits: int64) =
    let absPtr = resolveForwardedObjectPtr (int32 arrBits)
    if absPtr = 0n then
        None
    else
        let heapTag = Marshal.ReadByte(absPtr) |> int64
        if heapTag <> int64 HeapTag.Array then
            None
        else
            let companionRaw = int64 (Marshal.ReadInt32(absPtr + 4n))
            if (companionRaw &&& 7L) = 0L && companionRaw <> 0L then
                let actualAbsPtr = resolveForwardedObjectPtr (int32 companionRaw)
                if actualAbsPtr <> 0n && Marshal.ReadByte(actualAbsPtr) = byte HeapTag.Object then Some actualAbsPtr else None
            else
                None

let private ensureArrayCompanionObjectPtr (arrBits: int64) =
    match tryGetArrayCompanionObjectPtr arrBits with
    | Some ptr -> Some ptr
    | None ->
        let absPtr = resolveForwardedObjectPtr (int32 arrBits)
        if absPtr = 0n then
            None
        else
            let heapTag = Marshal.ReadByte(absPtr) |> int64
            if heapTag <> int64 HeapTag.Array then
                None
            else
                let jitAllocPtr = Js.Runtime.Context.readCtx64 (int Js.Runtime.Context.ContextOffsets.AllocPtr)
                if jitAllocPtr > 0L then
                    Js.Runtime.Heap.get().SyncWithJitAllocPtr(nativeint jitAllocPtr)
                let ptr = Js.Runtime.Heap.get().AllocObject(8)
                let off = int64 ptr - int64 Js.Value.Tagged.heapBase
                Marshal.WriteInt32(absPtr + 4n, int32 off)
                Js.Runtime.Context.writeCtx64 (int Js.Runtime.Context.ContextOffsets.AllocPtr) (int64 (Js.Runtime.Heap.get().FreePtr()))
                Some ptr

let private tryGetHiddenCarrierPtr (objBits: int64) =
    let bits = int32 objBits
    if not (Js.Value.Tagged.isHeap bits) || bits = 0 then
        None
    else
        let absPtr = resolveForwardedObjectPtr bits
        if absPtr = 0n then
            None
        else
            let heapTag = Marshal.ReadByte(absPtr) |> int64
            if heapTag = int64 HeapTag.Function then
                tryGetObjectHiddenCarrierPtr objBits
            elif heapTag = int64 HeapTag.Array then
                tryGetObjectHiddenCarrierPtr objBits
            elif heapTag = int64 HeapTag.Object
                 || heapTag = int64 HeapTag.RegExp
                 || heapTag = int64 HeapTag.Symbol then
                tryGetObjectHiddenCarrierPtr objBits
            else
                None

let private ensureHiddenCarrierPtr (objBits: int64) =
    let bits = int32 objBits
    if not (Js.Value.Tagged.isHeap bits) || bits = 0 then
        None
    else
        let absPtr = resolveForwardedObjectPtr bits
        if absPtr = 0n then
            None
        else
            let heapTag = Marshal.ReadByte(absPtr) |> int64
            if heapTag = int64 HeapTag.Function then
                ensureObjectHiddenCarrierPtr objBits
            elif heapTag = int64 HeapTag.Array then
                ensureObjectHiddenCarrierPtr objBits
            elif heapTag = int64 HeapTag.Object
                 || heapTag = int64 HeapTag.RegExp
                 || heapTag = int64 HeapTag.Symbol then
                ensureObjectHiddenCarrierPtr objBits
            else
                None

let tryGetHiddenSlot (objBits: int64) (slot: HiddenSlot) : int64 =
    match tryGetHiddenCarrierPtr objBits with
    | Some ptr ->
        let slotIdx = hiddenSlotIndex slot
        int64 (Marshal.ReadInt32(ptr + nativeint (8 + slotIdx * 4))) |> normalizeForwardedHeapValue
    | None -> int64 jsUndefined

let setHiddenSlot (objBits: int64) (slot: HiddenSlot) (valueBits: int64) : unit =
    match ensureHiddenCarrierPtr objBits with
    | Some ptr ->
        let slotIdx = hiddenSlotIndex slot
        Marshal.WriteInt32(ptr + nativeint (8 + slotIdx * 4), int32 valueBits)
    | None -> ()

let private normalizeWeakMapNativeStore (store: Collections.Generic.Dictionary<int64, int64>) =
    let rewrites = ResizeArray<int64 * int64 * int64>()
    for KeyValue(keyBits, valueBits) in store do
        let liveKeyBits = normalizeForwardedHeapValue keyBits
        let liveValueBits = normalizeForwardedHeapValue valueBits
        if liveKeyBits <> keyBits || liveValueBits <> valueBits then
            rewrites.Add(keyBits, liveKeyBits, liveValueBits)
    for oldKeyBits, liveKeyBits, liveValueBits in rewrites do
        store.Remove(oldKeyBits) |> ignore
        store.[liveKeyBits] <- liveValueBits

let initWeakMapNativeStore (objBits: int64) : unit =
    let id = nextWeakMapNativeId
    nextWeakMapNativeId <- nextWeakMapNativeId + 1
    weakMapNativeStores.[id] <- Collections.Generic.Dictionary<int64, int64>()
    setHiddenSlot objBits HiddenSlot.WeakMapNativeId (int64 (mkSmi id))

let private tryGetWeakMapNativeStore (objBits: int64) =
    let idBits =
        try tryGetHiddenSlot objBits HiddenSlot.WeakMapNativeId |> normalizeForwardedHeapValue
        with _ -> int64 jsUndefined
    let idVal = JsValue.FromBits(int32 idBits)
    if idVal.IsSmi then
        let id = idVal.ToSmi()
        match weakMapNativeStores.TryGetValue id with
        | true, store ->
            normalizeWeakMapNativeStore store
            Some store
        | false, _ -> None
    else
        None

let tryWeakMapNativeSet (objBits: int64) (keyBits: int64) (valueBits: int64) =
    match tryGetWeakMapNativeStore objBits with
    | Some store ->
        store.[normalizeForwardedHeapValue keyBits] <- normalizeForwardedHeapValue valueBits
        true
    | None -> false

let tryWeakMapNativeGet (objBits: int64) (keyBits: int64) =
    match tryGetWeakMapNativeStore objBits with
    | Some store ->
        match store.TryGetValue(normalizeForwardedHeapValue keyBits) with
        | true, valueBits -> Some (normalizeForwardedHeapValue valueBits)
        | false, _ -> Some (int64 jsUndefined)
    | None -> None

let tryWeakMapNativeHas (objBits: int64) (keyBits: int64) =
    match tryGetWeakMapNativeStore objBits with
    | Some store -> Some (store.ContainsKey(normalizeForwardedHeapValue keyBits))
    | None -> None

let tryWeakMapNativeDelete (objBits: int64) (keyBits: int64) =
    match tryGetWeakMapNativeStore objBits with
    | Some store -> Some (store.Remove(normalizeForwardedHeapValue keyBits))
    | None -> None

let private normalizeAccessorOwnerBits (objBits: int64) =
    let normalized = normalizeForwardedHeapValue objBits
    let raw = int32 normalized
    if Js.Value.Tagged.isHeap raw && normalized <> 0L then normalized else 0L

let private refreshAccessorMapKeys
    (table: Collections.Generic.Dictionary<struct (int64 * string), int64>) =
    let rewrites = ResizeArray<struct (int64 * string) * struct (int64 * string) * int64>()
    for KeyValue(struct (owner, name), bits) in table do
        let owner2 = normalizeForwardedHeapValue owner
        let bits2 = normalizeForwardedHeapValue bits
        if owner2 <> owner || bits2 <> bits then
            rewrites.Add(struct (owner, name), struct (owner2, name), bits2)
    for (oldKey, newKey, bits) in rewrites do
        table.Remove(oldKey) |> ignore
        table.[newKey] <- bits

let setHiddenAccessorGetter (objBits: int64) (name: string) (getterBits: int64) : unit =
    let owner = normalizeAccessorOwnerBits objBits
    if owner <> 0L && not (String.IsNullOrEmpty name) then
        refreshAccessorMapKeys accessorGetterByObjectAndName
        accessorGetterByObjectAndName.[struct (owner, name)] <- normalizeForwardedHeapValue getterBits

let setHiddenAccessorSetter (objBits: int64) (name: string) (setterBits: int64) : unit =
    let owner = normalizeAccessorOwnerBits objBits
    if owner <> 0L && not (String.IsNullOrEmpty name) then
        refreshAccessorMapKeys accessorSetterByObjectAndName
        accessorSetterByObjectAndName.[struct (owner, name)] <- normalizeForwardedHeapValue setterBits

let clearHiddenAccessorPair (objBits: int64) (name: string) : unit =
    let owner = normalizeAccessorOwnerBits objBits
    if owner <> 0L && not (String.IsNullOrEmpty name) then
        refreshAccessorMapKeys accessorGetterByObjectAndName
        refreshAccessorMapKeys accessorSetterByObjectAndName
        accessorGetterByObjectAndName.Remove(struct (owner, name)) |> ignore
        accessorSetterByObjectAndName.Remove(struct (owner, name)) |> ignore

let tryGetHiddenAccessorGetter (objBits: int64) (name: string) : int64 =
    let owner = normalizeAccessorOwnerBits objBits
    if owner <> 0L && not (String.IsNullOrEmpty name) then
        refreshAccessorMapKeys accessorGetterByObjectAndName
        match accessorGetterByObjectAndName.TryGetValue(struct (owner, name)) with
        | true, bits -> normalizeForwardedHeapValue bits
        | _ -> int64 jsUndefined
    else
        int64 jsUndefined

let tryGetHiddenAccessorGetterInPrototypeChain (objBits: int64) (name: string) : int64 =
    let rec loop current guard =
        if guard >= 1024 || current = 0L || current = int64 jsUndefined || current = int64 jsNull then
            int64 jsUndefined
        else
            let getter = tryGetHiddenAccessorGetter current name |> normalizeForwardedHeapValue
            if getter <> int64 jsUndefined && getter <> 0L then
                getter
            else
                match tryGetDirectPrototypeBits current with
                | Some protoBits -> loop (normalizeForwardedHeapValue protoBits) (guard + 1)
                | None -> int64 jsUndefined
    loop (normalizeForwardedHeapValue objBits) 0

let tryGetHiddenAccessorSetter (objBits: int64) (name: string) : int64 =
    let owner = normalizeAccessorOwnerBits objBits
    if owner <> 0L && not (String.IsNullOrEmpty name) then
        refreshAccessorMapKeys accessorSetterByObjectAndName
        match accessorSetterByObjectAndName.TryGetValue(struct (owner, name)) with
        | true, bits -> normalizeForwardedHeapValue bits
        | _ -> int64 jsUndefined
    else
        int64 jsUndefined

let tryGetHiddenAccessorSetterInPrototypeChain (objBits: int64) (name: string) : int64 =
    let rec loop current guard =
        if guard >= 1024 || current = 0L || current = int64 jsUndefined || current = int64 jsNull then
            int64 jsUndefined
        else
            let setter = tryGetHiddenAccessorSetter current name |> normalizeForwardedHeapValue
            if setter <> int64 jsUndefined && setter <> 0L then
                setter
            else
                match tryGetDirectPrototypeBits current with
                | Some protoBits -> loop (normalizeForwardedHeapValue protoBits) (guard + 1)
                | None -> int64 jsUndefined
    loop (normalizeForwardedHeapValue objBits) 0

let setHiddenSymbolKey (symbolBits: int64) (keyBits: int64) : unit =
    setHiddenSlot symbolBits HiddenSlot.SymbolKey keyBits

let tryGetHiddenSymbolKey (symbolBits: int64) : int64 =
    tryGetHiddenSlot symbolBits HiddenSlot.SymbolKey |> normalizeForwardedHeapValue

let private ensureFunctionPrototypeProperty (fnBits: int64) =
    try
        let hiddenPrototype =
            tryGetHiddenSlot fnBits HiddenSlot.FunctionPrototypeProperty
            |> normalizeForwardedHeapValue
        if hiddenPrototype <> 0L && hiddenPrototype <> int64 jsUndefined then
            ensureFunctionPrototypeConstructorProperty hiddenPrototype fnBits
            hiddenPrototype
        else
            match ensureFunctionCompanionObjectPtr fnBits with
            | Some compPtr ->
                let existing = getPropertyNative compPtr "prototype" |> normalizeForwardedHeapValue
                let existingValue = JsValue.FromBits(int32 existing)
                let existingValid =
                    existing <> 0L
                    && existing <> int64 jsUndefined
                    && (existing = int64 jsNull || existingValue.IsObject || existingValue.IsFunction || existingValue.IsArray)
                if existingValid then
                    ensureFunctionPrototypeConstructorProperty existing fnBits
                    setHiddenSlot fnBits HiddenSlot.FunctionPrototypeProperty existing
                    let storedRaw = int64 (getPropertyNative compPtr "prototype")
                    if storedRaw <> existing then
                        setPropertyNative compPtr "prototype" (int32 existing)
                    if System.Environment.GetEnvironmentVariable("JS_TRACE_FUNCTION_PROTOTYPE") = "1" then
                        eprintfn "[net-fn-prototype-existing] fn=%d comp=%d value=%d"
                            fnBits
                            (int64 compPtr - int64 Js.Value.Tagged.heapBase)
                            existing
                    existing
                else
                    let jitAllocPtr = Js.Runtime.Context.readCtx64 (int Js.Runtime.Context.ContextOffsets.AllocPtr)
                    if jitAllocPtr > 0L then
                        Js.Runtime.Heap.get().SyncWithJitAllocPtr(nativeint jitAllocPtr)
                    let protoPtr = Js.Runtime.Heap.get().AllocObject(8)
                    let protoBits = int64 protoPtr - int64 Js.Value.Tagged.heapBase
                    let globalThisBits = getGlobalThis ()
                    if globalThisBits <> 0L && globalThisBits <> int64 jsUndefined && globalThisBits <> int64 jsNull then
                        let objectProtoBits =
                            readCtx64 (int ContextOffsets.ObjectProtoAddr)
                            |> normalizeForwardedHeapValue
                        if objectProtoBits <> 0L && objectProtoBits <> int64 jsUndefined && objectProtoBits <> int64 jsNull then
                            setDirectPrototypeBits protoBits objectProtoBits
                    ensureFunctionPrototypeConstructorProperty protoBits fnBits
                    setPropertyNative compPtr "prototype" (int32 protoBits)
                    setHiddenSlot fnBits HiddenSlot.FunctionPrototypeProperty protoBits
                    if System.Environment.GetEnvironmentVariable("JS_TRACE_FUNCTION_PROTOTYPE") = "1" then
                        let reread = getPropertyNative compPtr "prototype" |> normalizeForwardedHeapValue
                        eprintfn "[net-fn-prototype-alloc] fn=%d comp=%d proto=%d reread=%d"
                            fnBits
                            (int64 compPtr - int64 Js.Value.Tagged.heapBase)
                            protoBits
                            reread
                    Js.Runtime.Context.writeCtx64 (int Js.Runtime.Context.ContextOffsets.AllocPtr) (int64 (Js.Runtime.Heap.get().FreePtr()))
                    protoBits
            | None ->
                if System.Environment.GetEnvironmentVariable("JS_TRACE_FUNCTION_PROTOTYPE") = "1" then
                    eprintfn "[net-fn-prototype-none] fn=%d" fnBits
                int64 jsUndefined
    with ex ->
        if System.Environment.GetEnvironmentVariable("JS_TRACE_FUNCTION_PROTOTYPE") = "1" then
            eprintfn "[net-fn-prototype-error] fn=%d ex=%s" fnBits ex.Message
        int64 jsUndefined

let private shouldTraceFunctionSingletonProp (name: string) =
    System.Environment.GetEnvironmentVariable("JS_TRACE_FUNCTION_SINGLETON_PROP") = "1"
    && name = "YX"

let rec tryGetNamedPropertyNoAlloc (objBits: int64) (name: string) : int64 =
    let rec lookupOnProto (protoBits: int64) (guard: int) =
        if guard >= 1024 || protoBits = 0L || protoBits = int64 jsUndefined || protoBits = int64 jsNull then
            int64 jsUndefined
        else
            let protoValue = tryGetNamedPropertyNoAlloc protoBits name
            if protoValue <> int64 jsUndefined then
                protoValue
            else
                match tryGetDirectPrototypeBits protoBits with
                | Some nextProto -> lookupOnProto nextProto (guard + 1)
                | None -> int64 jsUndefined

    let bits = int32 objBits
    if not (Js.Value.Tagged.isHeap bits) || bits = 0 then
        int64 jsUndefined
    else
        let rawPtr = resolveForwardedObjectPtr bits
        if rawPtr = 0n then
            int64 jsUndefined
        else
            let heapTag = Marshal.ReadByte(rawPtr) |> int64
            if name = protoPropertyName then
                tryGetDirectPrototypeBits objBits |> Option.defaultValue (int64 jsNull)
            elif heapTag = int64 HeapTag.Array then
                if name = "length" then
                    let len = (Marshal.ReadInt32(rawPtr) >>> 16) &&& 0xFFFF
                    int64 (mkSmi len)
                else
                    // Raw arrays do not carry an ordinary object shape at +4;
                    // that word is the companion pointer. Treating it as a
                    // shape id can alias unrelated shape descriptors after
                    // bridge/runtime allocations and resurrect deleted names.
                    let companionValue =
                        match tryGetArrayCompanionObjectPtr objBits with
                        | Some compPtr -> getPropertyNative compPtr name |> normalizeForwardedHeapValue
                        | None -> int64 jsUndefined
                    if companionValue <> int64 jsUndefined then
                        companionValue
                    else
                        match tryGetDynamicStringProperty objBits name with
                        | Some value -> value
                        | None ->
                            match tryGetDirectPrototypeBits objBits with
                            | Some protoBits -> lookupOnProto protoBits 0
                            | None -> int64 jsUndefined
            elif heapTag = int64 HeapTag.Function then
                let directValue =
                    match resolveOrdinaryObject objBits with
                    | Some compPtr -> getPropertyNative compPtr name |> normalizeForwardedHeapValue
                    | None -> int64 jsUndefined
                let fallbackPromiseStatic () =
                    let readGlobalByName (globalName: string) =
                        let gtBits = getGlobalThis ()
                        let gtRaw = int32 gtBits
                        if Js.Value.Tagged.isHeap gtRaw then
                            let gtPtr = resolveForwardedObjectPtr gtRaw
                            if gtPtr <> 0n then
                                getPropertyNative gtPtr globalName |> normalizeForwardedHeapValue
                            else
                                int64 jsUndefined
                        else
                            int64 jsUndefined
                    if name = "resolve"
                       || name = "reject"
                       || name = "all"
                       || name = "race"
                       || name = "allSettled"
                       || name = "any" then
                        let normalizedObjBits = normalizeForwardedHeapValue objBits
                        let promiseLive = readGlobalByName "Promise"
                        if normalizedObjBits <> 0L
                           && normalizedObjBits = promiseLive
                           && promiseLive <> 0L
                           && promiseLive <> int64 jsUndefined then
                            let hiddenRaw = int32 promiseLive
                            if Js.Value.Tagged.isHeap hiddenRaw then
                                let hiddenPtr = resolveForwardedObjectPtr hiddenRaw
                                if hiddenPtr <> 0n && Marshal.ReadByte(hiddenPtr) = byte HeapTag.Function then
                                    let hiddenDirect = getPropertyNative hiddenPtr name |> normalizeForwardedHeapValue
                                    if hiddenDirect <> int64 jsUndefined then
                                        hiddenDirect
                                    else
                                        match ensureFunctionCompanionObjectPtr promiseLive with
                                        | Some hiddenCompPtr ->
                                            if hiddenCompPtr <> 0n && Marshal.ReadByte(hiddenCompPtr) = byte HeapTag.Object then
                                                getPropertyNative hiddenCompPtr name |> normalizeForwardedHeapValue
                                            else
                                                int64 jsUndefined
                                        | None -> int64 jsUndefined
                                else
                                    int64 jsUndefined
                            else
                                int64 jsUndefined
                        else
                            int64 jsUndefined
                    else
                        int64 jsUndefined
                if name = "prototype" then
                    ensureFunctionPrototypeProperty objBits
                elif name = "hasOwnProperty" then
                    let objectProto = readCtx64 (int ContextOffsets.ObjectProtoAddr)
                    if objectProto <> 0L && objectProto <> int64 jsUndefined then
                        lookupOnProto objectProto 0
                    else
                        int64 jsUndefined
                elif directValue <> int64 jsUndefined then
                    directValue
                else
                    let companionRaw = int64 (Marshal.ReadInt32(rawPtr + 8n))
                    let companionValue =
                        if (companionRaw &&& 7L) = 0L && companionRaw <> 0L then
                            let compPtr = resolveForwardedObjectPtr (int32 companionRaw)
                            if compPtr <> 0n && Marshal.ReadByte(compPtr) = byte HeapTag.Object then
                                getPropertyNative compPtr name |> normalizeForwardedHeapValue
                            else
                                int64 jsUndefined
                        else
                            int64 jsUndefined
                    if companionValue <> int64 jsUndefined then
                        companionValue
                    else
                        let fromProto =
                            match tryGetDirectPrototypeBits objBits with
                            | Some protoBits -> lookupOnProto protoBits 0
                            | None -> int64 jsUndefined
                        if fromProto <> int64 jsUndefined then
                            fromProto
                        else
                            let promiseStatic = fallbackPromiseStatic ()
                            if promiseStatic <> int64 jsUndefined then
                                promiseStatic
                            else
                                let objectProto = readCtx64 (int ContextOffsets.ObjectProtoAddr)
                                if objectProto <> 0L && objectProto <> int64 jsUndefined then
                                    lookupOnProto objectProto 0
                                else
                                    int64 jsUndefined
            else
                match resolveOrdinaryObject objBits with
                | Some objPtr -> getPropertyNative objPtr name |> normalizeForwardedHeapValue
                | None -> getPropertyNative rawPtr name |> normalizeForwardedHeapValue

let rec getNamedProperty (objBits: int64) (name: string) : int64 =
    // Code-sharing note:
    // property lookup here is shared across baseline-v2 runtime exec and the
    // optimizing/runtime-backed path. Constructor .prototype visibility,
    // function companion objects, and ordinary prototype-chain correctness
    // should be fixed here for both tiers instead of diverging in compiler glue.
    // Strategy note:
    // when baseline-v2 needs more language surface, prefer making this shared
    // runtime path more semantically robust rather than adding baseline-local
    // property/prototype exceptions.
    let tryOwnNamedProperty (candidateBits: int64) : int64 =
        let candidateBits = normalizeForwardedHeapValue candidateBits
        let rawBits = int32 candidateBits
        if candidateBits = 0L || candidateBits = int64 jsUndefined || candidateBits = int64 jsNull || not (Js.Value.Tagged.isHeap rawBits) then
            int64 jsUndefined
        else
            let tryNative ptr =
                try
                    let nativeValue = getPropertyNative ptr name |> normalizeForwardedHeapValue
                    if nativeValue <> int64 jsUndefined then nativeValue
                    else tryGetDynamicStringProperty candidateBits name |> Option.defaultValue (int64 jsUndefined)
                with _ ->
                    tryGetDynamicStringProperty candidateBits name |> Option.defaultValue (int64 jsUndefined)
            let rawPtr = resolveForwardedObjectPtr rawBits
            if rawPtr = 0n then
                int64 jsUndefined
            else
                let heapTag = Marshal.ReadByte(rawPtr) |> int64
                if name = protoPropertyName then
                    tryGetDirectPrototypeBits candidateBits |> Option.defaultValue (int64 jsNull)
                elif heapTag = int64 HeapTag.Array then
                    if name = "length" then
                        let len = (Marshal.ReadInt32(rawPtr) >>> 16) &&& 0xFFFF
                        int64 (mkSmi len)
                    else
                        // Raw arrays do not have an ordinary-object shape at
                        // +4; read named properties from the companion object
                        // and dynamic side table only.
                        let companionValue =
                            match tryGetArrayCompanionObjectPtr candidateBits with
                            | Some compPtr -> getPropertyNative compPtr name |> normalizeForwardedHeapValue
                            | None -> int64 jsUndefined
                        if companionValue <> int64 jsUndefined then
                            companionValue
                        else
                            tryGetDynamicStringProperty candidateBits name
                            |> Option.defaultValue (int64 jsUndefined)
                elif heapTag = int64 HeapTag.Function then
                    if name = "prototype" then
                        ensureFunctionPrototypeProperty candidateBits
                    else
                        let directValue =
                            match resolveOrdinaryObject candidateBits with
                            | Some compPtr -> tryNative compPtr
                            | None -> tryNative rawPtr
                        if directValue <> int64 jsUndefined then
                            directValue
                        elif name = "name" then
                            int64 (Marshal.ReadInt32(rawPtr + 12n))
                        elif name = "length" then
                            int64 (mkSmi 0)
                        else
                            match ensureFunctionCompanionObjectPtr candidateBits with
                            | Some compPtr -> tryNative compPtr
                            | None -> int64 jsUndefined
                elif heapTag = int64 HeapTag.String then
                    if name = "length" then
                        let len = (Marshal.ReadInt32(rawPtr) >>> 16) &&& 0xFFFF
                        int64 (mkSmi len)
                    else
                        let mutable idx = 0
                        let mutable isIndex = name.Length > 0
                        let mutable i = 0
                        while i < name.Length && isIndex do
                            let ch = name[i]
                            if ch >= '0' && ch <= '9' then
                                idx <- idx * 10 + int ch - int '0'
                            else
                                isIndex <- false
                            i <- i + 1
                        let len = (Marshal.ReadInt32(rawPtr) >>> 16) &&& 0xFFFF
                        if isIndex && idx < len then
                            let ch = Marshal.ReadInt16(rawPtr + 4n + nativeint (idx * 2))
                            int64 (allocStringValue (string (char ch))).Bits
                        else
                            int64 jsUndefined
                elif heapTag = int64 HeapTag.RegExp then
                    match name with
                    | "source" -> int64 (Marshal.ReadInt32(rawPtr + 12n))
                    | "flags" ->
                        let flags = int (Marshal.ReadByte(rawPtr + 1n))
                        let sb = System.Text.StringBuilder()
                        if (flags &&& 1) <> 0 then sb.Append('g') |> ignore
                        if (flags &&& 2) <> 0 then sb.Append('i') |> ignore
                        if (flags &&& 4) <> 0 then sb.Append('m') |> ignore
                        if (flags &&& 8) <> 0 then sb.Append('s') |> ignore
                        int64 (allocStringValue (sb.ToString())).Bits
                    | "lastIndex" -> int64 (mkSmi (Marshal.ReadInt32(rawPtr + 4n)))
                    | _ ->
                        match resolveOrdinaryObject candidateBits with
                        | Some objPtr -> tryNative objPtr
                        | None -> tryNative rawPtr
                else
                    match resolveOrdinaryObject candidateBits with
                    | Some objPtr -> tryNative objPtr
                    | None -> tryNative rawPtr

    let rec lookupOnProto (protoBits: int64) (guard: int) =
        if guard >= 1024 || protoBits = 0L || protoBits = int64 jsUndefined || protoBits = int64 jsNull then
            int64 jsUndefined
        else
            let protoValue = tryOwnNamedProperty protoBits
            if protoValue <> int64 jsUndefined then
                protoValue
            else
                match tryGetDirectPrototypeBits protoBits with
                | Some nextProto -> lookupOnProto nextProto (guard + 1)
                | None -> int64 jsUndefined

    let normalizedObjBits = normalizeForwardedHeapValue objBits
    let normalizedGlobalBits = normalizeForwardedHeapValue (getGlobalThis ())
    let traceNextLookup =
        System.Environment.GetEnvironmentVariable("JS_TRACE_ITER_NEXT_LOOKUP") = "1" && name = "next"
    let traceNamedRead =
        match System.Environment.GetEnvironmentVariable("JS_TRACE_NAMED_READ_NAME") with
        | null | "" -> System.Environment.GetEnvironmentVariable("JS_TRACE_NAMED_READ") = "1" && name = "x"
        | traceName -> name = traceName
    let globalSelfBits =
        if normalizedObjBits = normalizedGlobalBits
           && (name = "globalThis" || name = "self" || name = "global") then
            Some normalizedGlobalBits
        else
            None
    let isGlobalThisObject =
        normalizedGlobalBits <> 0L && normalizedObjBits = normalizedGlobalBits
    let value =
        match globalSelfBits with
        | Some bits -> bits
        | None ->
        let tryNative ptr =
            try
                let nativeValue = getPropertyNative ptr name |> normalizeForwardedHeapValue
                if nativeValue <> int64 jsUndefined then nativeValue
                else tryGetDynamicStringProperty normalizedObjBits name |> Option.defaultValue (int64 jsUndefined)
            with _ ->
                tryGetDynamicStringProperty normalizedObjBits name |> Option.defaultValue (int64 jsUndefined)
        let bits = int32 normalizedObjBits
        if Js.Value.Tagged.isHeap bits then
            let rawPtr = resolveForwardedObjectPtr bits
            let heapTag = Marshal.ReadByte(rawPtr) |> int64
            if name = protoPropertyName then
                let protoBits = tryGetDirectPrototypeBits normalizedObjBits |> Option.defaultValue (int64 jsNull)
                if shouldTraceProtoOps() then
                    eprintfn "[net-proto-get] obj=%d proto=%d heapTag=%d" normalizedObjBits protoBits heapTag
                protoBits
            elif heapTag = int64 HeapTag.Array then
                if name = "length" then
                    let len = (Marshal.ReadInt32(rawPtr) >>> 16) &&& 0xFFFF
                    int64 (mkSmi len)
                else
                    // Raw arrays do not have an ordinary-object shape at +4;
                    // read named properties from the companion object and
                    // dynamic side table before walking the prototype chain.
                    let companionValue =
                        match tryGetArrayCompanionObjectPtr normalizedObjBits with
                        | Some compPtr -> tryNative compPtr
                        | None -> int64 jsUndefined
                    if companionValue <> int64 jsUndefined then
                        companionValue
                    else
                        match tryGetDynamicStringProperty normalizedObjBits name with
                        | Some value -> value
                        | None ->
                            match tryGetDirectPrototypeBits normalizedObjBits with
                            | Some protoBits -> lookupOnProto protoBits 0
                            | None -> int64 jsUndefined
            elif heapTag = int64 HeapTag.Function then
                let directValue =
                    match resolveOrdinaryObject normalizedObjBits with
                    | Some compPtr -> tryNative compPtr
                    | None -> int64 jsUndefined
                let fallbackObjectStaticIfNeeded (candidateBits: int64) =
                    let candidateBits = normalizeForwardedHeapValue candidateBits
                    let readGlobalByName (globalName: string) =
                        let gtBits = getGlobalThis ()
                        let gtRaw = int32 gtBits
                        if Js.Value.Tagged.isHeap gtRaw then
                            let gtPtr = resolveForwardedObjectPtr gtRaw
                            if gtPtr <> 0n then
                                getPropertyNative gtPtr globalName |> normalizeForwardedHeapValue
                            else
                                int64 jsUndefined
                        else
                            int64 jsUndefined
                    let getGlobalBinding (globalName: string) =
                        readGlobalByName globalName
                    let isCandidateCallable =
                        let raw = int32 candidateBits
                        if Js.Value.Tagged.isHeap raw then
                            let ptr = resolveForwardedObjectPtr raw
                            ptr <> 0n && Marshal.ReadByte(ptr) = byte HeapTag.Function
                        else
                            false
                    let maybeSymbolContextOffset =
                        if name = "iterator" then Some ContextOffsets.SymbolIteratorValue
                        elif name = "toPrimitive" then Some ContextOffsets.SymbolToPrimitiveValue
                        elif name = "toStringTag" then Some ContextOffsets.SymbolToStringTagValue
                        elif name = "hasInstance" then Some ContextOffsets.SymbolHasInstanceValue
                        else None
                    let symbolFallback =
                        match maybeSymbolContextOffset with
                        | Some symbolOffset when candidateBits = 0L || candidateBits = int64 jsUndefined ->
                            let liveSymbolCtor = getGlobalBinding "Symbol"
                            let hiddenSymbolCtor = readCtx64 (int ContextOffsets.SymbolCtorAddr)
                            if normalizedObjBits = liveSymbolCtor || normalizedObjBits = hiddenSymbolCtor then
                                readCtx64 (int symbolOffset)
                            else
                                candidateBits
                        | _ -> candidateBits
                    let objectMethodName =
                        if name = "keys" then Some "keys"
                        elif name = "values" then Some "values"
                        elif name = "entries" then Some "entries"
                        elif name = "getOwnPropertyNames" then Some "getOwnPropertyNames"
                        else None
                    match objectMethodName with
                    | Some methodName when not isCandidateCallable ->
                        let liveObjectCtor = getGlobalBinding "Object"
                        if normalizedObjBits = liveObjectCtor then
                            let hiddenFn = getNamedProperty liveObjectCtor methodName |> normalizeForwardedHeapValue
                            let hiddenRaw = int32 hiddenFn
                            if Js.Value.Tagged.isHeap hiddenRaw then
                                let hiddenPtr = resolveForwardedObjectPtr hiddenRaw
                                if hiddenPtr <> 0n && Marshal.ReadByte(hiddenPtr) = byte HeapTag.Function then
                                    hiddenFn
                                else
                                    symbolFallback
                            else
                                symbolFallback
                        else
                            symbolFallback
                    | _ -> symbolFallback
                let fallbackPromiseStatic () =
                    if name = "resolve"
                       || name = "reject"
                       || name = "all"
                       || name = "race"
                       || name = "allSettled"
                       || name = "any" then
                        let readGlobalByName (globalName: string) =
                            let gtBits = getGlobalThis ()
                            let gtRaw = int32 gtBits
                            if Js.Value.Tagged.isHeap gtRaw then
                                let gtPtr = resolveForwardedObjectPtr gtRaw
                                if gtPtr <> 0n then
                                    getPropertyNative gtPtr globalName |> normalizeForwardedHeapValue
                                else
                                    int64 jsUndefined
                            else
                                int64 jsUndefined
                        let promiseLive = readGlobalByName "Promise"
                        if normalizedObjBits <> 0L
                           && normalizedObjBits = promiseLive
                           && promiseLive <> 0L
                           && promiseLive <> int64 jsUndefined then
                            let hiddenRaw = int32 promiseLive
                            if Js.Value.Tagged.isHeap hiddenRaw then
                                let hiddenPtr = resolveForwardedObjectPtr hiddenRaw
                                if hiddenPtr <> 0n && Marshal.ReadByte(hiddenPtr) = byte HeapTag.Function then
                                    let hiddenDirect = tryNative hiddenPtr
                                    if hiddenDirect <> int64 jsUndefined then
                                        hiddenDirect
                                    else
                                        match ensureFunctionCompanionObjectPtr promiseLive with
                                        | Some hiddenCompPtr when hiddenCompPtr <> 0n && Marshal.ReadByte(hiddenCompPtr) = byte HeapTag.Object ->
                                            tryNative hiddenCompPtr
                                        | _ -> int64 jsUndefined
                                else
                                    int64 jsUndefined
                            else
                                int64 jsUndefined
                        else
                            int64 jsUndefined
                    else
                        int64 jsUndefined
                if name = "prototype" then
                    ensureFunctionPrototypeProperty normalizedObjBits
                elif name = "hasOwnProperty" then
                    let objectProto = readCtx64 (int ContextOffsets.ObjectProtoAddr)
                    if objectProto <> 0L && objectProto <> int64 jsUndefined then
                        lookupOnProto objectProto 0
                    else
                        int64 jsUndefined
                elif directValue <> int64 jsUndefined then
                    fallbackObjectStaticIfNeeded directValue
                else
                    match ensureFunctionCompanionObjectPtr normalizedObjBits with
                    | Some compPtr ->
                        let companionValue = tryNative compPtr
                        if shouldTraceFunctionSingletonProp name then
                            eprintfn "[net-fn-prop-get] obj=%d name=%s comp=%d value=%d" normalizedObjBits name (int64 compPtr - int64 Js.Value.Tagged.heapBase) companionValue
                        if companionValue <> int64 jsUndefined then
                            fallbackObjectStaticIfNeeded companionValue
                        elif name = "name" then
                            int64 (Marshal.ReadInt32(rawPtr + 12n))
                        elif name = "length" then
                            int64 (mkSmi 0)
                        else
                            let fromProto =
                                match tryGetDirectPrototypeBits normalizedObjBits with
                                | Some protoBits -> lookupOnProto protoBits 0
                                | None -> int64 jsUndefined
                            if fromProto <> int64 jsUndefined then
                                fallbackObjectStaticIfNeeded fromProto
                            else
                                let promiseStatic = fallbackPromiseStatic ()
                                if promiseStatic <> int64 jsUndefined then
                                    promiseStatic
                                else
                                    let objectProto = readCtx64 (int ContextOffsets.ObjectProtoAddr)
                                    if objectProto <> 0L && objectProto <> int64 jsUndefined then
                                        lookupOnProto objectProto 0
                                    else
                                        int64 jsUndefined
                    | None ->
                        if name = "name" then
                            int64 (Marshal.ReadInt32(rawPtr + 12n))
                        elif name = "length" then
                            int64 (mkSmi 0)
                        else
                            let fromProto =
                                match tryGetDirectPrototypeBits normalizedObjBits with
                                | Some protoBits -> lookupOnProto protoBits 0
                                | None -> int64 jsUndefined
                            if fromProto <> int64 jsUndefined then
                                fallbackObjectStaticIfNeeded fromProto
                            else
                                let promiseStatic = fallbackPromiseStatic ()
                                if promiseStatic <> int64 jsUndefined then
                                    promiseStatic
                                else
                                    let objectProto = readCtx64 (int ContextOffsets.ObjectProtoAddr)
                                    if objectProto <> 0L && objectProto <> int64 jsUndefined then
                                        lookupOnProto objectProto 0
                                    else
                                        int64 jsUndefined
            elif heapTag = int64 HeapTag.String then
                if name = "length" then
                    let len = (Marshal.ReadInt32(rawPtr) >>> 16) &&& 0xFFFF
                    int64 (mkSmi len)
                else
                    let mutable idx = 0
                    let mutable isIndex = name.Length > 0
                    let mutable i = 0
                    while i < name.Length && isIndex do
                        let ch = name[i]
                        if ch >= '0' && ch <= '9' then
                            idx <- idx * 10 + int ch - int '0'
                        else
                            isIndex <- false
                        i <- i + 1
                    let len = (Marshal.ReadInt32(rawPtr) >>> 16) &&& 0xFFFF
                    if isIndex && idx < len then
                        let ch = Marshal.ReadInt16(rawPtr + 4n + nativeint (idx * 2))
                        int64 (allocStringValue (string (char ch))).Bits
                    else
                        let stringProto = readCtx64 (int ContextOffsets.StringProtoAddr)
                        if stringProto <> 0L && stringProto <> int64 jsUndefined then
                            lookupOnProto stringProto 0
                        else
                            int64 jsUndefined
            elif heapTag = int64 HeapTag.RegExp then
                match name with
                | "source" ->
                    int64 (Marshal.ReadInt32(rawPtr + 12n))
                | "flags" ->
                    let flags = int (Marshal.ReadByte(rawPtr + 1n))
                    let sb = System.Text.StringBuilder()
                    if (flags &&& 1) <> 0 then sb.Append('g') |> ignore
                    if (flags &&& 2) <> 0 then sb.Append('i') |> ignore
                    if (flags &&& 4) <> 0 then sb.Append('m') |> ignore
                    if (flags &&& 8) <> 0 then sb.Append('s') |> ignore
                    int64 (allocStringValue (sb.ToString())).Bits
                | "lastIndex" ->
                    int64 (mkSmi (Marshal.ReadInt32(rawPtr + 4n)))
                | _ ->
                    match resolveOrdinaryObject normalizedObjBits with
                    | Some objPtr ->
                        let directValue = tryNative objPtr
                        if directValue <> int64 jsUndefined then
                            directValue
                        else
                            match tryGetDirectPrototypeBits normalizedObjBits with
                            | Some protoBits when protoBits <> 0L && protoBits <> int64 jsUndefined ->
                                lookupOnProto protoBits 0
                            | _ ->
                                let regexpProto = readCtx64 (int ContextOffsets.RegExpProtoAddr)
                                if regexpProto <> 0L && regexpProto <> int64 jsUndefined then
                                    lookupOnProto regexpProto 0
                                else
                                    int64 jsUndefined
                    | None ->
                        let directValue = tryNative rawPtr
                        if directValue <> int64 jsUndefined then directValue
                        else
                            match tryGetDirectPrototypeBits normalizedObjBits with
                            | Some protoBits when protoBits <> 0L && protoBits <> int64 jsUndefined ->
                                lookupOnProto protoBits 0
                            | _ ->
                                let regexpProto = readCtx64 (int ContextOffsets.RegExpProtoAddr)
                                if regexpProto <> 0L && regexpProto <> int64 jsUndefined then
                                    lookupOnProto regexpProto 0
                                else
                                    int64 jsUndefined
            else
                match resolveOrdinaryObject normalizedObjBits with
                | Some objPtr ->
                    let directValue = tryNative objPtr
                    if traceNamedRead then
                        let protoBitsForTrace = tryGetDirectPrototypeBits normalizedObjBits |> Option.defaultValue 0L
                        eprintfn "[net-named-read] obj=%d ptr=%d name=%s direct=%d"
                            normalizedObjBits
                            (int64 objPtr - int64 Js.Value.Tagged.heapBase)
                            name
                            directValue
                        eprintfn "[net-named-read-proto] obj=%d name=%s proto=%d"
                            normalizedObjBits
                            name
                            protoBitsForTrace
                    if directValue <> int64 jsUndefined then
                        directValue
                    else
                        match tryGetDirectPrototypeBits normalizedObjBits with
                        | Some protoBits -> lookupOnProto protoBits 0
                        | None -> int64 jsUndefined
                | None ->
                    let directValue = tryNative rawPtr
                    if traceNamedRead then
                        eprintfn "[net-named-read-raw] obj=%d ptr=%d name=%s direct=%d"
                            normalizedObjBits
                            (int64 rawPtr - int64 Js.Value.Tagged.heapBase)
                            name
                            directValue
                    if directValue <> int64 jsUndefined then
                        directValue
                    else
                        match tryGetDirectPrototypeBits normalizedObjBits with
                        | Some protoBits -> lookupOnProto protoBits 0
                        | None -> int64 jsUndefined
        else
            let primitiveValue = JsValue.FromBits(int32 normalizedObjBits)
            if primitiveValue.IsNumber || primitiveValue.IsInt32 || primitiveValue.IsSmi then
                let numberProto = readCtx64 (int ContextOffsets.NumberProtoAddr)
                if numberProto <> 0L && numberProto <> int64 jsUndefined then
                    lookupOnProto numberProto 0
                else
                    int64 jsUndefined
            elif primitiveValue.IsBool then
                let boolProto = readCtx64 (int ContextOffsets.BooleanProtoAddr)
                if boolProto <> 0L && boolProto <> int64 jsUndefined then
                    lookupOnProto boolProto 0
                else
                    int64 jsUndefined
            else
                int64 jsUndefined
    if System.Environment.GetEnvironmentVariable("JS_BASELINE_RUNTIME_EXEC_TRACE_ADDPROPS") = "1" && name = "addPropertiesHandler" then
        eprintfn "[bre-addprops-get] obj=%d value=%d" objBits value
    if traceNextLookup then
        let protoBits =
            tryGetDirectPrototypeBits normalizedObjBits |> Option.defaultValue 0L |> normalizeForwardedHeapValue
        let iterSourceBits =
            try
                tryGetHiddenSlot normalizedObjBits HiddenSlot.IteratorSource |> normalizeForwardedHeapValue
            with _ ->
                int64 jsUndefined
        let heapTag =
            let raw = int32 normalizedObjBits
            if Js.Value.Tagged.isHeap raw then
                let ptr = resolveForwardedObjectPtr raw
                if ptr <> 0n then int (Marshal.ReadByte ptr) else -1
            else -1
        eprintfn "[net-next-get] obj=0x%X tag=%d proto=0x%X iterSource=0x%X value=0x%X"
            normalizedObjBits heapTag protoBits iterSourceBits value
    if isGlobalThisObject && value = int64 jsUndefined then
        tryGetManagedGlobalForGlobalThis name |> Option.defaultValue value
    else
        value

let setNamedProperty (objBits: int64) (name: string) (value: int64) : unit =
    if System.Environment.GetEnvironmentVariable("JS_BASELINE_RUNTIME_EXEC_TRACE_SETPROP") = "1" then
        let tag =
            let bits = int32 objBits
            if Js.Value.Tagged.isHeap bits then
                let ptr = resolveForwardedObjectPtr bits
                int (Marshal.ReadByte ptr)
            else -1
        eprintfn "[bre-setprop] obj=%d tag=%d name=%s value=%d" objBits tag name value
    if System.Environment.GetEnvironmentVariable("JS_BASELINE_RUNTIME_EXEC_TRACE_ADDPROPS") = "1" && name = "addPropertiesHandler" then
        eprintfn "[bre-addprops-set] obj=%d value=%d" objBits value
    let normalizedObjBits = normalizeForwardedHeapValue objBits
    let normalizedGlobalBits = normalizeForwardedHeapValue (getGlobalThis ())
    let isGlobalThisObject =
        normalizedGlobalBits <> 0L && normalizedObjBits = normalizedGlobalBits
    if isGlobalThisObject then
        setManagedGlobalForGlobalThis name value
    if name = protoPropertyName then
        if shouldTraceProtoOps() then
            eprintfn "[net-proto-set] obj=%d value=%d" objBits value
        setDirectPrototypeBits objBits value
    else
        match resolveOrdinaryObject objBits with
        | Some objPtr -> setPropertyNative objPtr name (int32 value)
        | None ->
            let bits = int32 objBits
            if Js.Value.Tagged.isHeap bits then
                let objPtr = resolveForwardedObjectPtr bits
                let heapTag = Marshal.ReadByte(objPtr) |> int64
                if heapTag = int64 HeapTag.Function then
                    match ensureFunctionCompanionObjectPtr objBits with
                    | Some compPtr ->
                        if shouldTraceFunctionSingletonProp name then
                            eprintfn "[net-fn-prop-set] obj=%d name=%s value=%d comp=%d" objBits name value (int64 compPtr - int64 Js.Value.Tagged.heapBase)
                        setPropertyNative compPtr name (int32 value)
                    | None -> ()
                elif heapTag = int64 HeapTag.RegExp && name = "lastIndex" then
                    let normalized = normalizeForwardedHeapValue value
                    let idx =
                        let v = JsValue.FromBits(int32 normalized)
                        if v.IsSmi then max 0 (v.ToSmi())
                        elif v.IsInt32 then max 0 (v.ToInt32())
                        elif v.IsNumber then max 0 (int (Js.Value.Tagged.toNumber (int32 normalized)))
                        else 0
                    Marshal.WriteInt32(objPtr + 4n, idx)
                elif heapTag = int64 HeapTag.Array then
                    match ensureArrayCompanionObjectPtr objBits with
                    | Some compPtr -> setPropertyNative compPtr name (int32 value)
                    | None -> ()
                elif heapTag = int64 HeapTag.Object || heapTag = int64 HeapTag.RegExp || heapTag = int64 HeapTag.Symbol then
                    setPropertyNative objPtr name (int32 value)
                else
                    ()

/// Get a property from globalThis (called from F# for global lookup)
let getGlobalProperty (name: string) : int64 =
    let globalThisOffset = Js.Runtime.Context.readCtx32 (int Js.Runtime.Context.ContextOffsets.GlobalThis)
    let directValue =
        if globalThisOffset <> 0 then
            let objPtr = resolveForwardedObjectPtr globalThisOffset
            try
                getPropertyNative objPtr name |> normalizeForwardedHeapValue
            with _ ->
                Tag.Undefined
        else
            Tag.Undefined
    if directValue <> Tag.Undefined then directValue
    else tryGetManagedGlobalForGlobalThis name |> Option.defaultValue Tag.Undefined

let getOwnNamedPropertyDirect (objBits: int64) (name: string) : int64 =
    let normalizedObjBits = normalizeForwardedHeapValue objBits
    if normalizedObjBits = 0L || normalizedObjBits = int64 jsUndefined || normalizedObjBits = int64 jsNull then
        int64 jsUndefined
    else
        match resolveOrdinaryObject normalizedObjBits with
        | Some objPtr ->
            try
                getPropertyNative objPtr name |> normalizeForwardedHeapValue
            with _ ->
                int64 jsUndefined
        | None ->
            let bits = int32 normalizedObjBits
            if not (Js.Value.Tagged.isHeap bits) || bits = 0 then
                int64 jsUndefined
            else
                let objPtr = resolveForwardedObjectPtr bits
                if objPtr = 0n then
                    int64 jsUndefined
                else
                    let heapTag = Marshal.ReadByte(objPtr) |> int64
                    if heapTag = int64 HeapTag.Function then
                        let directValue =
                            try
                                getPropertyNative objPtr name |> normalizeForwardedHeapValue
                            with _ ->
                                int64 jsUndefined
                        if directValue <> int64 jsUndefined then
                            directValue
                        else
                            match ensureFunctionCompanionObjectPtr normalizedObjBits with
                            | Some compPtr ->
                                try
                                    getPropertyNative compPtr name |> normalizeForwardedHeapValue
                                with _ ->
                                    int64 jsUndefined
                            | None -> int64 jsUndefined
                    elif heapTag = int64 HeapTag.Array then
                        match tryGetArrayCompanionObjectPtr normalizedObjBits with
                        | Some compPtr ->
                            try
                                getPropertyNative compPtr name |> normalizeForwardedHeapValue
                            with _ ->
                                int64 jsUndefined
                        | None -> int64 jsUndefined
                    else
                        try
                            getPropertyNative objPtr name |> normalizeForwardedHeapValue
                        with _ ->
                            int64 jsUndefined

let enumerateEnumerableKeys (obj: int64) : int64 array =
    // Keep this path maximally defensive: probing key metadata during hot
    // enumeration has previously correlated with AVs under YouTube load.
    // Namespace hygiene is enforced at descriptor/definition surfaces.
    let isHiddenInternalKey = false

    let enumerateOrdinaryObjectOwnEnumerableKeys (objPtr: nativeint) =
        try
            let ctx = Js.Runtime.Context.contextPtr
            let shapeTableBase = Marshal.ReadInt64(ctx + nativeint (int Js.Runtime.Context.ContextOffsets.ShapeTableBase))
            if shapeTableBase = 0L then
                [||]
            else
                let maxPB = MaxPropsPerBlock
                let shapeDescSize = int64 ShapeDescriptorSize
                let shapeHeaderSize = nativeint (Marshal.SizeOf<ShapeHeader>())
                let propDescSize = nativeint (Marshal.SizeOf<PropDescriptor>())
                let curShapeId = int64 (Marshal.ReadInt32(objPtr + 4n))
                let curTableIdx = curShapeId >>> 8
                let mutable blkAddr = nativeint (shapeTableBase + curTableIdx * shapeDescSize)
                let curPropCount = Marshal.ReadInt32(blkAddr)
                if curPropCount < 0 || curPropCount > 16384 then
                    [||]
                else
                    let keys = ResizeArray<int64>(max 0 curPropCount)
                    let mutable bj = 0
                    let mutable i = 0
                    while i < curPropCount do
                        if bj >= maxPB then
                            blkAddr <- nativeint (Marshal.ReadInt64(blkAddr + shapeHeaderSize + nativeint (MaxPropsPerBlock * int propDescSize)))
                            bj <- 0
                        if blkAddr <> 0n then
                            let pdAddr = blkAddr + shapeHeaderSize + nativeint (bj * int propDescSize)
                            let rawSI = int64 (Marshal.ReadInt32(pdAddr + 8n))
                            let slotIdx = rawSI &&& 0xFFFFL
                            if slotIdx >= 0L && slotIdx < int64 Js.Object.JsObject.MAX_SLOTS then
                                let slotVal = int64 (Marshal.ReadInt32(objPtr + nativeint (8L + slotIdx * 4L)))
                                let rawFlags = (rawSI >>> 16) &&& 0xFFL
                                let effFlags =
                                    if (rawFlags &&& 0x80L) <> 0L then rawFlags &&& 0x7FL
                                    else 7L
                                let hasAccessor = (effFlags &&& 0x18L) <> 0L
                                let isEnumerable =
                                    if (rawFlags &&& 0x80L) <> 0L then (rawFlags &&& 0x2L) <> 0L
                                    else true
                                if (slotVal <> 7L || hasAccessor) && isEnumerable then
                                    let nameHash = Marshal.ReadInt64(pdAddr)
                                    let rawNameBits = Marshal.ReadInt32(pdAddr + 12n)
                                    let descSymbol = Marshal.ReadInt32(pdAddr + 16n)
                                    let normalizedNameBits =
                                        int64 rawNameBits
                                        |> normalizeForwardedHeapValue
                                    let nameBits =
                                        let isStringBits (bits: int64) =
                                            let raw = int32 bits
                                            raw <> 0
                                            && Js.Value.Tagged.isHeap raw
                                            && Js.Value.Tagged.readHeapTagVal raw = HeapTag.String
                                        if isStringBits normalizedNameBits then
                                            normalizedNameBits
                                        elif descSymbol <> Js.Runtime.NameSymbols.Invalid then
                                            int64 (Js.Runtime.NameSymbols.stringBits descSymbol)
                                        else
                                            match propertyHashToName.TryGetValue nameHash with
                                            | true, name ->
                                                int64 (Js.Runtime.Heap.get().AllocPermanentStringValue(name).Bits)
                                            | _ ->
                                                normalizedNameBits
                                    if nameBits <> 0L
                                       && nameBits <> Tag.Undefined
                                       && nameBits <> Tag.Null
                                       && Option.isNone (trySymbolValueFromInternalNameBits nameBits)
                                       && not isHiddenInternalKey then
                                        keys.Add(nameBits)
                        bj <- bj + 1
                        i <- i + 1
                    keys.ToArray()
        with
        | :? System.AccessViolationException
        | :? System.NullReferenceException
        | :? System.ArgumentException -> [||]

    let tag = obj &&& 7L
    if tag <> 0L || obj = 0L then
        [||]
    else
        try
            let bits = int32 (normalizeForwardedHeapValue obj)
            if not (Js.Value.Tagged.isHeap bits) || bits = 0 then
                [||]
            else
                let absPtr = resolveForwardedObjectPtr bits
                if absPtr = 0n then
                    [||]
                else
                    let heapTag = Marshal.ReadByte(absPtr) |> int64
                    if heapTag = int64 HeapTag.Array then
                        let arrLen = (int64 (Marshal.ReadInt32(absPtr))) >>> 16
                        let keys = ResizeArray<int64>(int arrLen)
                        let mutable idx = 0L
                        while idx < arrLen do
                            let elem = int64 (Marshal.ReadInt32(absPtr + nativeint (8L + idx * 4L)))
                            if elem <> 3L && elem <> 7L then
                                let keyBits = int64 (Js.Runtime.Heap.get().AllocPermanentStringValue(string idx).Bits)
                                keys.Add(keyBits)
                            idx <- idx + 1L
                        match tryGetArrayCompanionObjectPtr obj with
                        | Some compPtr ->
                            for key in enumerateOrdinaryObjectOwnEnumerableKeys compPtr do
                                keys.Add(key)
                            for key in enumerateDynamicStringKeys obj |> Array.filter (trySymbolValueFromInternalNameBits >> Option.isNone) do
                                keys.Add(key)
                        | None -> ()
                        keys.ToArray()
                    else
                        match resolveOrdinaryObject obj with
                        | Some objPtr ->
                            let nativeKeys = enumerateOrdinaryObjectOwnEnumerableKeys objPtr
                            let dynamicKeys =
                                enumerateDynamicStringKeys obj
                                |> Array.filter (trySymbolValueFromInternalNameBits >> Option.isNone)
                            if dynamicKeys.Length = 0 then nativeKeys
                            else Array.append nativeKeys dynamicKeys
                        | None ->
                            if heapTag = int64 HeapTag.RegExp then
                                let nativeKeys = enumerateOrdinaryObjectOwnEnumerableKeys absPtr
                                let dynamicKeys =
                                    enumerateDynamicStringKeys obj
                                    |> Array.filter (trySymbolValueFromInternalNameBits >> Option.isNone)
                                if dynamicKeys.Length = 0 then nativeKeys
                                else Array.append nativeKeys dynamicKeys
                            else
                                [||]
        with _ ->
            [||]

let enumerateEnumerableKeysIncludingPrototypes (obj: int64) : int64 array =
    let keys = ResizeArray<int64>()
    let addKeys bits =
        for keyBits in enumerateEnumerableKeys bits do
            keys.Add keyBits
    let mutable current = normalizeForwardedHeapValue obj
    let mutable guard = 0
    while guard < 1024
          && current <> 0L
          && current <> int64 jsUndefined
          && current <> int64 jsNull
          && (int32 current |> Js.Value.Tagged.isHeap) do
        addKeys current
        match tryGetDirectPrototypeBits current with
        | Some protoBits -> current <- normalizeForwardedHeapValue protoBits
        | None -> current <- int64 jsNull
        guard <- guard + 1
    keys.ToArray()

let enumerateOwnSymbolKeys (obj: int64) : int64 array =
    let addUnique (keys: ResizeArray<int64>) (seen: Collections.Generic.HashSet<int64>) (symbolBits: int64) =
        let liveBits = normalizeForwardedHeapValue symbolBits
        if liveBits <> 0L
           && liveBits <> Tag.Undefined
           && liveBits <> Tag.Null
           && seen.Add(liveBits) then
            keys.Add(liveBits)

    let addSymbolNameBits keys seen nameBits =
        match trySymbolValueFromInternalNameBits nameBits with
        | Some symbolBits -> addUnique keys seen symbolBits
        | None -> ()

    let enumerateOrdinaryObjectOwnSymbolKeys (objPtr: nativeint) (keys: ResizeArray<int64>) (seen: Collections.Generic.HashSet<int64>) =
        try
            let ctx = Js.Runtime.Context.contextPtr
            let shapeTableBase = Marshal.ReadInt64(ctx + nativeint (int Js.Runtime.Context.ContextOffsets.ShapeTableBase))
            if shapeTableBase <> 0L then
                let maxPB = MaxPropsPerBlock
                let shapeDescSize = int64 ShapeDescriptorSize
                let shapeHeaderSize = nativeint (Marshal.SizeOf<ShapeHeader>())
                let propDescSize = nativeint (Marshal.SizeOf<PropDescriptor>())
                let curShapeId = int64 (Marshal.ReadInt32(objPtr + 4n))
                let curTableIdx = curShapeId >>> 8
                let mutable blkAddr = nativeint (shapeTableBase + curTableIdx * shapeDescSize)
                let curPropCount = Marshal.ReadInt32(blkAddr)
                if curPropCount >= 0 && curPropCount <= 16384 then
                    let mutable bj = 0
                    let mutable i = 0
                    while i < curPropCount && blkAddr <> 0n do
                        if bj >= maxPB then
                            blkAddr <- nativeint (Marshal.ReadInt64(blkAddr + shapeHeaderSize + nativeint (MaxPropsPerBlock * int propDescSize)))
                            bj <- 0
                        if blkAddr <> 0n then
                            let pdAddr = blkAddr + shapeHeaderSize + nativeint (bj * int propDescSize)
                            let rawSI = int64 (Marshal.ReadInt32(pdAddr + 8n))
                            let slotIdx = rawSI &&& 0xFFFFL
                            if slotIdx >= 0L && slotIdx < int64 Js.Object.JsObject.MAX_SLOTS then
                                let slotVal = int64 (Marshal.ReadInt32(objPtr + nativeint (8L + slotIdx * 4L)))
                                let rawFlags = (rawSI >>> 16) &&& 0xFFL
                                let effFlags =
                                    if (rawFlags &&& 0x80L) <> 0L then rawFlags &&& 0x7FL
                                    else 7L
                                let hasAccessor = (effFlags &&& 0x18L) <> 0L
                                if slotVal <> 7L || hasAccessor then
                                    let rawNameBits = Marshal.ReadInt32(pdAddr + 12n)
                                    if rawNameBits <> 0 then
                                        addSymbolNameBits keys seen (int64 rawNameBits)
                                    else
                                        let descSymbol = Marshal.ReadInt32(pdAddr + 16n)
                                        if descSymbol <> Js.Runtime.NameSymbols.Invalid then
                                            addSymbolNameBits keys seen (int64 (Js.Runtime.NameSymbols.stringBits descSymbol))
                        bj <- bj + 1
                        i <- i + 1
        with
        | :? System.AccessViolationException
        | :? System.NullReferenceException
        | :? System.ArgumentException -> ()

    let addDynamicSymbolKeys objBits keys seen =
        for keyBits in enumerateDynamicStringKeys objBits do
            addSymbolNameBits keys seen keyBits

    let liveObj = normalizeForwardedHeapValue obj
    if (liveObj &&& 7L) <> 0L || liveObj = 0L then
        [||]
    else
        try
            let raw = int32 liveObj
            if not (Js.Value.Tagged.isHeap raw) || raw = 0 then
                [||]
            else
                let absPtr = resolveForwardedObjectPtr raw
                if absPtr = 0n then
                    [||]
                else
                    let keys = ResizeArray<int64>()
                    let seen = Collections.Generic.HashSet<int64>()
                    let heapTag = Marshal.ReadByte(absPtr) |> int64
                    if heapTag = int64 HeapTag.Array then
                        match tryGetArrayCompanionObjectPtr liveObj with
                        | Some compPtr -> enumerateOrdinaryObjectOwnSymbolKeys compPtr keys seen
                        | None -> ()
                        addDynamicSymbolKeys liveObj keys seen
                    else
                        match resolveOrdinaryObject liveObj with
                        | Some objPtr ->
                            enumerateOrdinaryObjectOwnSymbolKeys objPtr keys seen
                            addDynamicSymbolKeys liveObj keys seen
                        | None ->
                            if heapTag = int64 HeapTag.RegExp then
                                enumerateOrdinaryObjectOwnSymbolKeys absPtr keys seen
                                addDynamicSymbolKeys liveObj keys seen
                    keys.ToArray()
        with _ ->
            [||]

// ============================================================================
// Global Store (for compiler access to prelude globals)
// ============================================================================

/// Fast map-based global store for compiler
/// Maps global name -> native root slot index.
let mutable private globalStore : Map<string, int> = Map.empty
let private nativeScratchRootCount = 4
let mutable private globalRootCapacity = 4096
let mutable private globalRootTable =
    let bytes = globalRootCapacity * 8
    let p = Marshal.AllocHGlobal(bytes)
    for i in 0..bytes-1 do Marshal.WriteByte(p + nativeint i, 0uy)
    p
let mutable private globalRootCount = nativeScratchRootCount
let mutable private pinnedRootFloor = nativeScratchRootCount
let mutable private persistentRootActiveCount = 0
let private persistentRootFreeSlots = Collections.Generic.Stack<int>()
let private persistentRootFreeSet = Collections.Generic.HashSet<int>()
let private globalRootTableLock = obj()

let private writeGlobalRootContext () =
    Js.Runtime.Context.writeCtx64 (int Js.Runtime.Context.ContextOffsets.NativeRootTableBase) (int64 globalRootTable)
    Js.Runtime.Context.writeCtx64 (int Js.Runtime.Context.ContextOffsets.NativeRootCount) (int64 globalRootCount)

let private readGlobalRootValueByIndex (index: int) =
    Marshal.ReadInt64(globalRootTable + nativeint (index * 8))

let private writeGlobalRootValueByIndex (index: int) (value: int64) =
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
        for i in 0..newBytes-1 do Marshal.WriteByte(newPtr + nativeint i, 0uy)
        for i in 0..(oldCap * 8) - 1 do
            Marshal.WriteByte(newPtr + nativeint i, Marshal.ReadByte(globalRootTable + nativeint i))
        globalRootTable <- newPtr
        // Do not free the old table here. JIT/native code reads the table base
        // from context at safepoints, and another execution thread may still
        // have observed the previous pointer while managed code grows roots.
        // Leaking the old slabs is temporary execution glue until root tables
        // become per-context/per-execution arenas.
        writeGlobalRootContext ()

let private allocGlobalRootSlot (value: int64) =
    lock globalRootTableLock (fun () ->
        ensureGlobalRootCapacity (globalRootCount + 1)
        let slot = globalRootCount
        writeGlobalRootValueByIndex slot value
        globalRootCount <- globalRootCount + 1
        pinnedRootFloor <- max pinnedRootFloor globalRootCount
        writeGlobalRootContext ()
        slot)

/// Get the entire global store (for per-tab save)
let getGlobalStore () =
    lock globalRootTableLock (fun () ->
        globalStore |> Map.map (fun _ idx -> readGlobalRootValueByIndex idx))

/// Set the entire global store (for per-tab restore)
let setGlobalStore (store: Map<string, int64>) =
    lock globalRootTableLock (fun () ->
        let count = nativeScratchRootCount + store.Count
        ensureGlobalRootCapacity count
        globalStore <- Map.empty
        globalRootCount <- nativeScratchRootCount
        pinnedRootFloor <- nativeScratchRootCount
        persistentRootActiveCount <- 0
        persistentRootFreeSlots.Clear()
        persistentRootFreeSet.Clear()
        clearNativeScratchRootsUnsafe ()
        for KeyValue(name, value) in store do
            ensureGlobalRootCapacity (globalRootCount + 1)
            let slot = globalRootCount
            writeGlobalRootValueByIndex slot value
            globalRootCount <- globalRootCount + 1
            pinnedRootFloor <- max pinnedRootFloor globalRootCount
            globalStore <- Map.add name slot globalStore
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
        let value = normalizeForwardedHeapValue value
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
        else readGlobalRootValueByIndex slot |> normalizeForwardedHeapValue)

do
    allocHiddenCarrierRootSlot <- allocPersistentRoot
    readHiddenCarrierRootSlot <- readPersistentRoot

let writePersistentRoot (slot: int) (value: int64) =
    lock globalRootTableLock (fun () ->
        if isPersistentRootSlot slot then
            writeGlobalRootValueByIndex slot (normalizeForwardedHeapValue value))

do
    writeHiddenCarrierRootSlot <- writePersistentRoot

let releasePersistentRoot (slot: int) =
    lock globalRootTableLock (fun () ->
        if slot >= nativeScratchRootCount && slot < pinnedRootFloor && persistentRootFreeSet.Add(slot) then
            writeGlobalRootValueByIndex slot (int64 jsUndefined)
            persistentRootActiveCount <- max 0 (persistentRootActiveCount - 1)
            persistentRootFreeSlots.Push(slot))

let getPersistentRootActiveCount () =
    lock globalRootTableLock (fun () -> persistentRootActiveCount)

let setNamedPropertySafe (objBits: int64) (name: string) (value: int64) : unit =
    if name = protoPropertyName then
        setDirectPrototypeBits objBits value
    else
        let normalizedObjBits = normalizeForwardedHeapValue objBits
        let normalizedGlobalBits = normalizeForwardedHeapValue (getGlobalThis ())
        if normalizedGlobalBits <> 0L && normalizedObjBits = normalizedGlobalBits then
            setManagedGlobalForGlobalThis name value
        let frozenBits = tryGetHiddenSlot normalizedObjBits HiddenSlot.ObjectFrozen
        if frozenBits = int64 jsTrue then
            ()
        else
            let rootStart =
                pushTemporaryRoots
                    [| normalizedObjBits
                       normalizeForwardedHeapValue value |]
            try
                let hash = Js.Runtime.Builtins.hashPropertyName name
                propertyHashToName.[hash] <- name
                let nameSymbol = Js.Runtime.NameSymbols.internName name
                let nameStr = Js.Runtime.NameSymbols.stringBits nameSymbol
                let rooted = readTemporaryRoots rootStart 2
                let liveObjBits = rooted[0]
                let liveValue = int32 rooted[1]
                if name = "prototype" && Js.Value.Tagged.isHeap (int32 liveObjBits) then
                    let liveObjPtr = resolveForwardedObjectPtr (int32 liveObjBits)
                    if liveObjPtr <> 0n && Marshal.ReadByte(liveObjPtr) = byte HeapTag.Function then
                        setHiddenSlot liveObjBits HiddenSlot.FunctionPrototypeProperty (int64 liveValue)
                match resolveOrdinaryObject liveObjBits with
                | Some objPtr -> setPropertyNativeCore objPtr name hash nameStr nameSymbol liveValue
                | None ->
                    let bits = int32 liveObjBits
                    if Js.Value.Tagged.isHeap bits then
                        let objPtr = resolveForwardedObjectPtr bits
                        let heapTag = Marshal.ReadByte(objPtr) |> int64
                        if heapTag = int64 HeapTag.Function then
                            if name = "prototype" then
                                setHiddenSlot liveObjBits HiddenSlot.FunctionPrototypeProperty (int64 liveValue)
                            match ensureFunctionCompanionObjectPtr liveObjBits with
                            | Some compPtr -> setPropertyNativeCore compPtr name hash nameStr nameSymbol liveValue
                            | None -> ()
                        elif heapTag = int64 HeapTag.RegExp && name = "lastIndex" then
                            let normalized = rooted[1]
                            let v = JsValue.FromBits(int32 normalized)
                            let idx =
                                if v.IsSmi then max 0 (v.ToSmi())
                                elif v.IsInt32 then max 0 (v.ToInt32())
                                elif v.IsNumber then max 0 (int (Js.Value.Tagged.toNumber (int32 normalized)))
                                else 0
                            Marshal.WriteInt32(objPtr + 4n, idx)
                        elif heapTag = int64 HeapTag.Array then
                            match ensureArrayCompanionObjectPtr liveObjBits with
                            | Some compPtr -> setPropertyNativeCore compPtr name hash nameStr nameSymbol liveValue
                            | None -> ()
                        elif heapTag = int64 HeapTag.Object || heapTag = int64 HeapTag.RegExp || heapTag = int64 HeapTag.Symbol then
                            setPropertyNativeCore objPtr name hash nameStr nameSymbol liveValue
                        else
                            ()
            finally
                popTemporaryRoots rootStart

let setGlobalPropertySafe (name: string) (value: int64) : unit =
    let globalThisBits = getGlobalThis ()
    if globalThisBits <> 0L then
        setNamedPropertySafe globalThisBits name value

/// Store a global value (called during prelude loading)
let setGlobal (name: string) (value: int64) : unit =
    match Map.tryFind name globalStore with
    | Some slot -> writeGlobalRootValueByIndex slot value
    | None ->
        let slot = allocGlobalRootSlot value
        globalStore <- Map.add name slot globalStore

do setManagedGlobalForGlobalThis <- setGlobal

/// Remove a managed global binding from the side store.
/// This does not compact the root table; it only stops name resolution from finding it.
let removeGlobal (name: string) : unit =
    globalStore <- Map.remove name globalStore

/// Get a global value (returns None if not found)
let tryGetGlobal (name: string) : int64 option =
    Map.tryFind name globalStore |> Option.map readGlobalRootValueByIndex

do tryGetManagedGlobalForGlobalThis <- tryGetGlobal

/// Check if a global exists
let hasGlobal (name: string) : bool =
    Map.containsKey name globalStore

let hasGlobalProperty (name: string) : bool =
    if hasGlobal name then
        true
    else
        let globalThisOffset = Js.Runtime.Context.readCtx32 (int Js.Runtime.Context.ContextOffsets.GlobalThis)
        let rec loop current guard =
            if guard >= 1024 || current = 0L || current = int64 jsUndefined || current = int64 jsNull then
                false
            else
                let bits = int32 (normalizeForwardedHeapValue current)
                if not (Js.Value.Tagged.isHeap bits) then
                    false
                else
                    let ptr = resolveForwardedObjectPtr bits
                    if ptr <> 0n && hasPropertyNative ptr name then
                        true
                    else
                        match tryGetDirectPrototypeBits (int64 bits) with
                        | Some protoBits -> loop (normalizeForwardedHeapValue protoBits) (guard + 1)
                        | None -> false
        if globalThisOffset <> 0 then loop (int64 globalThisOffset) 0 else false

/// Get all global names
let getGlobalNames () : string list =
    globalStore |> Map.toList |> List.map fst

/// Replay the managed global store onto the actual globalThis object.
/// Browser navigation reuses the tab heap/checkpoint, and some bridge paths
/// can leave the compiler's globalStore ahead of the live page global object.
/// Page scripts resolve globals from globalThis, so re-sync before browser code runs.
let syncGlobalStoreToGlobalThis () =
    for KeyValue(name, slot) in globalStore do
        setGlobalPropertySafe name (readGlobalRootValueByIndex slot)

/// Replay only missing globals from the managed store onto globalThis.
/// This preserves bridge-installed host globals like document/window while
/// making prelude builtins visible to ordinary page scripts.
let syncMissingGlobalStoreToGlobalThis () =
    for KeyValue(name, slot) in globalStore do
        if getGlobalProperty name = int64 jsUndefined then
            setGlobalPropertySafe name (readGlobalRootValueByIndex slot)

let private intrinsicSyncAlias (name: string) =
    match name with
    | _ -> None

/// Replay selected globals from the managed store onto the live globalThis,
/// overwriting any prelude-side shadow objects for those names.
let syncSelectedGlobalsToGlobalThis (names: string seq) =
    for name in names do
        let preferredValue =
            intrinsicSyncAlias name
            |> Option.bind tryGetGlobal
            |> Option.orElseWith (fun () -> Map.tryFind name globalStore |> Option.map readGlobalRootValueByIndex)
        match preferredValue with
        | Some value ->
            setGlobal name value
            setGlobalPropertySafe name value
        | None -> ()

/// Initialize native root table context fields for the compiler-visible global store.
/// The collector now reads these roots directly from native memory.
let registerGlobalStoreAsGcRoots () =
    writeGlobalRootContext ()

// ============================================================================
// Value Display (used by Program.fs for test output)
// ============================================================================

/// Convert JsValue to display string
let rec valueToString (v: JsValue) : string =
    let tryReadStringBits (bits: int64) =
        let normalizedBits = normalizeForwardedHeapValue bits
        if Js.Value.Tagged.isHeap (int32 normalizedBits) && normalizedBits <> 0L then
            try
                let ptr = resolveForwardedObjectPtr (int32 normalizedBits)
                if ptr <> 0n && Marshal.ReadByte(ptr) = byte HeapTag.String then
                    Some (readString ptr)
                else
                    None
            with _ ->
                None
        else
            None

    let v =
        if Js.Value.Tagged.isHeap v.Bits && v.Bits <> 0 then
            let normalizedBits = normalizeForwardedHeapValue (int64 v.Bits)
            let ptr = resolveForwardedObjectPtr (int32 normalizedBits)
            if ptr = 0n then
                JsValue.FromBits(int32 jsUndefined)
            else
                JsValue.FromBits(int32 (int64 ptr - int64 Js.Value.Tagged.heapBase))
        else
            v

    match tryReadStringBits (int64 v.Bits) with
    | Some s -> s
    | None ->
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
        elif Js.Value.Tagged.isSymbolImmediate v.Bits then
            let id = Js.Value.Tagged.symbolId v.Bits
            sprintf "Symbol(%d)" id
        elif Js.Value.Tagged.isHeap v.Bits
             && Js.Value.Tagged.readHeapTagVal v.Bits = HeapTag.Symbol then
            let descBits = getNamedProperty (int64 v.Bits) "description" |> normalizeForwardedHeapValue
            if descBits = int64 jsUndefined || descBits = int64 jsNull then
                "Symbol()"
            else
                sprintf "Symbol(%s)" (valueToString (JsValue.FromBits(int32 descBits)))
        elif v.IsArray then
            // JsArray format: [tag:4][length:4][elem0:4]...
            let ptr = v.ToPointer()
            let header = Marshal.ReadInt32(ptr)
            let length = header >>> 16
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
            "[object Object]"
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
