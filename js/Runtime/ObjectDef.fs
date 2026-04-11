/// Declarative runtime-side object/prototype builder.
///
/// This is a small managed API for defining JS objects, prototypes, and
/// constructor/prototype links without going through JS prelude code.
module Js.Runtime.ObjectDef

open System
open System.Collections.Generic
open System.Runtime.InteropServices
open System.Text.RegularExpressions
open Microsoft.FSharp.Quotations
open Js.Value.Tagged
open Js.Runtime.Context
open Js.Runtime.Heap
open Js.Compile
open Js.Object.JsObject
open Js.QuoteLang.TypedPtr
open Js.QuoteLang.QuoteLang

type PropertyFlags = private PropertyFlags of int32

module PropertyFlags =
    let create (writable: bool) (enumerable: bool) (configurable: bool) =
        let bits =
            (if writable then 1 else 0)
            ||| (if enumerable then 2 else 0)
            ||| (if configurable then 4 else 0)
        PropertyFlags bits

    let data = create true true true
    let method_ = create true false true
    let frozen = create false false false

    let internal rawDescriptorBits (PropertyFlags bits) =
        ((bits &&& 0x7F) ||| 0x80) <<< 16

type PropertySpec = {
    Name: string
    Value: int64
    Flags: PropertyFlags
}

type PropertyKeySpec =
    | NamedKey of string
    | SymbolKey of int64

type KeyedPropertySpec = {
    Key: PropertyKeySpec
    Value: int64
    Flags: PropertyFlags
}

type ObjectSpec = {
    DebugName: string option
    Prototype: int64 option
    SlotCapacity: int option
    Properties: PropertySpec list
}

type JsMethod = int64 -> int64 array -> int64

type NativeBuiltinMethodSpec =
    | NativeBuiltin0 of name: string * builtinName: string
    | NativeBuiltin1 of name: string * builtinName: string
    | NativeBuiltin2 of name: string * builtinName: string

type QuotedMethodSpec =
    | Quoted0 of name: string * quotation: Expr<Val -> int64>
    | Quoted1 of name: string * quotation: Expr<Val -> Val -> int64>
    | Quoted2 of name: string * quotation: Expr<Val -> Val -> Val -> int64>

type NativeMethodBody =
    | Builtin0 of builtinName: string
    | Builtin1 of builtinName: string
    | Builtin2 of builtinName: string
    | Quote0 of quotation: Expr<Val -> int64>
    | Quote1 of quotation: Expr<Val -> Val -> int64>
    | Quote2 of quotation: Expr<Val -> Val -> Val -> int64>

type JsVal = private JsVal of int64 with
    member x.Bits =
        let (JsVal bits) = x
        bits
    member x.Value = JsValue.FromBits(int32 x.Bits)
    member x.IsUndefined = x.Value.IsUndefined
    member x.AsInt() =
        let v = x.Value
        if v.IsInt32 then v.ToInt32()
        elif v.IsSmi then v.ToSmi()
        else 0
    member x.AsString() =
        let v = x.Value
        if v.IsString then Some (Js.Runtime.NetRuntime.valueToString v)
        else None
    static member FromBits(bits: int64) = JsVal bits
    static member Undefined = JsVal (int64 jsUndefined)
    static member True = JsVal (int64 jsTrue)
    static member False = JsVal (int64 jsFalse)
    static member Bool(value: bool) = if value then JsVal.True else JsVal.False
    static member Int(value: int) = JsVal (int64 (mkSmi value))

let mutable private propertyNameValueCache = Collections.Generic.Dictionary<string, int64>()

let private syncHeapFromContext () =
    let jitAllocPtr = Marshal.ReadInt64(Context.contextPtr)
    if jitAllocPtr > 0L then
        Heap.get().SyncWithJitAllocPtr(nativeint jitAllocPtr)

let private syncAllocPtrToContext () =
    let freePtr = Heap.get().FreePtr()
    Marshal.WriteInt64(Context.contextPtr, int64 freePtr)

let private objectPtrFromVal (objBits: int64) =
    nativeint (heapAbsolute (int32 objBits))

let mutable private traceSetProtoCounter = 0
let mutable private traceInstanceOfCounter = 0

let private resolveForwardedHeapPtr (ptr: nativeint) =
    let mutable cur = ptr
    let mutable headerTag = int64 (Marshal.ReadInt32(cur)) &&& 0xFFL
    while headerTag = 7L do
        let forwarded = int64 (Marshal.ReadInt32(cur + 4n))
        cur <- nativeint (heapAbsolute (int32 forwarded))
        headerTag <- int64 (Marshal.ReadInt32(cur)) &&& 0xFFL
    cur

let private actualTargetPtr (objBits: int64) =
    let liveObjBits = Js.Runtime.NetRuntime.normalizeForwardedHeapValue objBits
    let ptr = objectPtrFromVal liveObjBits |> resolveForwardedHeapPtr
    let headerTag = int64 (Marshal.ReadInt32(ptr)) &&& 0xFFL
    if headerTag = int64 HeapTag.Function || headerTag = int64 HeapTag.Array then
        let companionRaw =
            if headerTag = int64 HeapTag.Array then int64 (Marshal.ReadInt32(ptr + 4n))
            else int64 (Marshal.ReadInt32(ptr + 8n))
        if (companionRaw &&& Tag.Mask) = Tag.Heap && companionRaw <> 0L then
            let compPtr = resolveForwardedHeapPtr (objectPtrFromVal companionRaw)
            let compTag = int64 (Marshal.ReadInt32(compPtr)) &&& 0xFFL
            if compTag = int64 HeapTag.Object then compPtr else ptr
        else
            ptr
    else
        ptr

let private ensureWritableTargetPtr (objBits: int64) =
    let liveObjBits = Js.Runtime.NetRuntime.normalizeForwardedHeapValue objBits
    let ptr = objectPtrFromVal liveObjBits |> resolveForwardedHeapPtr
    let headerTag = int64 (Marshal.ReadInt32(ptr)) &&& 0xFFL
    if headerTag = int64 HeapTag.Function || headerTag = int64 HeapTag.Array then
        let companionFieldOffset = if headerTag = int64 HeapTag.Array then 4n else 8n
        let companionRaw = int64 (Marshal.ReadInt32(ptr + companionFieldOffset))
        if (companionRaw &&& Tag.Mask) = Tag.Heap && companionRaw <> 0L then
            let compPtr = resolveForwardedHeapPtr (objectPtrFromVal companionRaw)
            let compTag = int64 (Marshal.ReadInt32(compPtr)) &&& 0xFFL
            if compTag = int64 HeapTag.Object then
                compPtr
            else
                syncHeapFromContext()
                let compPtr = Heap.get().AllocObject(8)
                let compOff = int32 (int64 compPtr - int64 Js.Value.Tagged.heapBase)
                Marshal.WriteInt32(ptr + companionFieldOffset, compOff)
                syncAllocPtrToContext()
                compPtr
        else
            syncHeapFromContext()
            let compPtr = Heap.get().AllocObject(8)
            let compOff = int32 (int64 compPtr - int64 Js.Value.Tagged.heapBase)
            Marshal.WriteInt32(ptr + companionFieldOffset, compOff)
            syncAllocPtrToContext()
            compPtr
    else
        ptr

let private resolveForwardedPtr (ptr: nativeint) =
    let mutable cur = ptr
    let mutable headerTag = int64 (Marshal.ReadInt32(cur)) &&& 0xFFL
    while headerTag = 7L do
        let forwarded = int64 (Marshal.ReadInt32(cur + 4n))
        cur <- nativeint (heapAbsolute (int32 forwarded))
        headerTag <- int64 (Marshal.ReadInt32(cur)) &&& 0xFFL
    cur

let hasOwnNamedProperty (objBits: int64) (propertyName: string) =
    let objPtr = actualTargetPtr objBits
    let ctx = Context.contextPtr
    let hash = Js.Runtime.Builtins.hashPropertyName propertyName
    let shapeTableBase = Marshal.ReadInt64(ctx + nativeint (int ContextOffsets.ShapeTableBase))
    let maxPB = MaxPropsPerBlock
    let shapeDescSize = int64 ShapeDescriptorSize
    let shapeHeaderSize = nativeint (Marshal.SizeOf<ShapeHeader>())
    let propDescSize = nativeint (Marshal.SizeOf<PropDescriptor>())
    let blockAddr (tableIndex: int64) = nativeint (shapeTableBase + tableIndex * shapeDescSize)
    let nextBlockAddrOf (blkAddr: nativeint) =
        Marshal.ReadInt64(blkAddr + shapeHeaderSize + nativeint (MaxPropsPerBlock * int propDescSize))
    let propDescAddr (blkAddr: nativeint) (slotIndex: int) =
        blkAddr + shapeHeaderSize + nativeint (slotIndex * int propDescSize)

    let curShapeId = int64 (Marshal.ReadInt32(objPtr + 4n))
    let curTableIdx = curShapeId >>> 8
    let curBlockAddr = blockAddr curTableIdx
    let curPropCount = Marshal.ReadInt32(curBlockAddr)

    let mutable found = false
    let mutable blkAddr = curBlockAddr
    let mutable bj = 0
    let mutable i = 0
    while i < curPropCount && not found do
        if bj >= maxPB then
            blkAddr <- nativeint (nextBlockAddrOf blkAddr)
            bj <- 0
        let pdAddr = propDescAddr blkAddr bj
        if Marshal.ReadInt64(pdAddr) = hash then
            let slotIdx = Marshal.ReadInt32(pdAddr + 8n) &&& 0xFFFF
            let slotVal = Marshal.ReadInt32(objPtr + nativeint (8 + slotIdx * 4))
            found <- int64 slotVal <> 7L
        bj <- bj + 1
        i <- i + 1
    found

let private isValidPrototypeValueBits (protoBits: int64) =
    let protoBits = Js.Runtime.NetRuntime.normalizeForwardedHeapValue protoBits
    if protoBits = int64 jsNull then
        true
    else
        let value = JsValue.FromBits(int32 protoBits)
        value.IsObject || value.IsArray || value.IsFunction

let private setPrototypeNative (objBits: int64) (protoBits: int64) =
    let protoBits = Js.Runtime.NetRuntime.normalizeForwardedHeapValue protoBits
    if not (isValidPrototypeValueBits protoBits) then
        ()
    else
        let rawPtr = objectPtrFromVal objBits |> resolveForwardedHeapPtr
        let heapTag = int64 (Marshal.ReadInt32(rawPtr)) &&& 0xFFL
        if heapTag = int64 HeapTag.Function then
            // Temporary bring-up note:
            // shared/source-compiled closures use +4 for funcIdx and +8 for
            // non-object metadata until a companion object exists. Mutating the
            // closure body as if it were a plain object corrupts the callable.
            // Keep function prototype state in the shared companion shadow path.
            let compPtr = ensureWritableTargetPtr objBits
            Js.Runtime.NetRuntime.setHiddenSlot objBits Js.Runtime.NetRuntime.HiddenSlot.ProtoShadow protoBits
        else
            let objPtr = actualTargetPtr objBits
            let ctx = Context.contextPtr
            let shapeTableBase = Marshal.ReadInt64(ctx + nativeint (int ContextOffsets.ShapeTableBase))
            let maxPB = MaxPropsPerBlock
            let shapeDescSize = int64 ShapeDescriptorSize
            let shapeHeaderSize = nativeint (Marshal.SizeOf<ShapeHeader>())
            let propDescSize = nativeint (Marshal.SizeOf<PropDescriptor>())
            let blockAddr (tableIndex: int64) = nativeint (shapeTableBase + tableIndex * shapeDescSize)
            let propCountOf (blkAddr: nativeint) = Marshal.ReadInt32(blkAddr)
            let flagsOf (blkAddr: nativeint) = Marshal.ReadInt32(blkAddr + 8n)
            let nextBlockAddrOf (blkAddr: nativeint) =
                Marshal.ReadInt64(blkAddr + shapeHeaderSize + nativeint (MaxPropsPerBlock * int propDescSize))
            let writeNextBlockAddr (blkAddr: nativeint) (nextAddr: int64) =
                Marshal.WriteInt64(blkAddr + shapeHeaderSize + nativeint (MaxPropsPerBlock * int propDescSize), nextAddr)
            let propDescAddr (blkAddr: nativeint) (slotIndex: int) =
                blkAddr + shapeHeaderSize + nativeint (slotIndex * int propDescSize)

            let curShapeId = int64 (Marshal.ReadInt32(objPtr + 4n))
            let curTableIdx = curShapeId >>> 8
            let curBlockAddr = blockAddr curTableIdx
            let curPropCount = propCountOf curBlockAddr
            let curFlags = flagsOf curBlockAddr

            if curFlags &&& 1 = 1 then
                Marshal.WriteInt32(objPtr + 8n, int32 protoBits)
            else
                let shapeCount = Marshal.ReadInt64(ctx + nativeint (int ContextOffsets.ShapeCount))
                Marshal.WriteInt64(ctx + nativeint (int ContextOffsets.ShapeCount), shapeCount + 1L)
                let newShapeId = (shapeCount <<< 8) ||| 2L
                let newBlockAddr = blockAddr shapeCount
                let newFlags = curFlags ||| 1
                let newPropCount = curPropCount
                Marshal.WriteInt32(newBlockAddr, newPropCount)
                let rawSize = 8 + (newPropCount + 1) * 4
                Marshal.WriteInt32(newBlockAddr + 4n, (rawSize + 7) &&& ~~~7)
                Marshal.WriteInt32(newBlockAddr + 8n, newFlags)
                Marshal.WriteInt32(newBlockAddr + 12n, 0)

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
                        let ovIdx = Marshal.ReadInt64(ctx + nativeint (int ContextOffsets.ShapeCount))
                        Marshal.WriteInt64(ctx + nativeint (int ContextOffsets.ShapeCount), ovIdx + 1L)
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
                    let oldSlot = Marshal.ReadInt32(srcPdAddr + 8n) &&& 0xFFFF
                    Marshal.WriteInt32(dstPdAddr + 8n, oldSlot + 1)
                    Marshal.WriteInt32(dstPdAddr + 12n, Marshal.ReadInt32(srcPdAddr + 12n))
                    srcJ <- srcJ + 1
                    dstJ <- dstJ + 1
                    ci <- ci + 1

                Marshal.WriteInt32(objPtr + 4n, int32 newShapeId)
                for si in curPropCount - 1 .. -1 .. 0 do
                    let v = Marshal.ReadInt32(objPtr + nativeint (8 + si * 4))
                    Marshal.WriteInt32(objPtr + nativeint (8 + (si + 1) * 4), v)
                Marshal.WriteInt32(objPtr + 8n, int32 protoBits)

let private setPrototypeBits (objBits: int64) (protoBits: int64) =
    syncHeapFromContext ()
    setPrototypeNative objBits protoBits
    syncAllocPtrToContext ()

let private setPropertyRawFlagsNative (objBits: int64) (propertyName: string) (rawFlags: int32) =
    let objPtr = actualTargetPtr objBits
    let ctx = Context.contextPtr
    let hash = Js.Runtime.Builtins.hashPropertyName propertyName
    let shapeTableBase = Marshal.ReadInt64(ctx + nativeint (int ContextOffsets.ShapeTableBase))
    let maxPB = MaxPropsPerBlock
    let shapeDescSize = int64 ShapeDescriptorSize
    let shapeHeaderSize = nativeint (Marshal.SizeOf<ShapeHeader>())
    let propDescSize = nativeint (Marshal.SizeOf<PropDescriptor>())
    let blockAddr (tableIndex: int64) = nativeint (shapeTableBase + tableIndex * shapeDescSize)
    let propCountOf (blkAddr: nativeint) = Marshal.ReadInt32(blkAddr)
    let objectSizeOf (blkAddr: nativeint) = Marshal.ReadInt32(blkAddr + 4n)
    let flagsOf (blkAddr: nativeint) = Marshal.ReadInt32(blkAddr + 8n)
    let validityCellIdxOf (blkAddr: nativeint) = Marshal.ReadInt32(blkAddr + 12n)
    let nextBlockAddrOf (blkAddr: nativeint) =
        Marshal.ReadInt64(blkAddr + shapeHeaderSize + nativeint (MaxPropsPerBlock * int propDescSize))
    let writeNextBlockAddr (blkAddr: nativeint) (nextAddr: int64) =
        Marshal.WriteInt64(blkAddr + shapeHeaderSize + nativeint (MaxPropsPerBlock * int propDescSize), nextAddr)
    let propDescAddr (blkAddr: nativeint) (slotIndex: int) =
        blkAddr + shapeHeaderSize + nativeint (slotIndex * int propDescSize)

    let curShapeId = int64 (Marshal.ReadInt32(objPtr + 4n))
    let curTableIdx = curShapeId >>> 8
    let curBlockAddr = blockAddr curTableIdx
    let curPropCount = propCountOf curBlockAddr

    let mutable found = false
    let mutable srcBlk0 = curBlockAddr
    let mutable srcJ0 = 0
    let mutable i0 = 0
    while i0 < curPropCount && not found do
        if srcJ0 >= maxPB then
            srcBlk0 <- nativeint (nextBlockAddrOf srcBlk0)
            srcJ0 <- 0
        let srcDesc0 = propDescAddr srcBlk0 srcJ0
        if Marshal.ReadInt64(srcDesc0) = hash then
            found <- true
        srcJ0 <- srcJ0 + 1
        i0 <- i0 + 1

    if not found then
        eprintfn "[objectdef] flag patch miss name=%s shape=0x%X props=%d" propertyName curShapeId curPropCount
        let mutable dbgBlk = curBlockAddr
        let mutable dbgJ = 0
        let mutable dbgI = 0
        while dbgI < curPropCount do
            if dbgJ >= maxPB then
                dbgBlk <- nativeint (nextBlockAddrOf dbgBlk)
                dbgJ <- 0
            let dbgDesc = propDescAddr dbgBlk dbgJ
            eprintfn "[objectdef]   desc[%d] hash=0x%X slot=0x%X nameStr=0x%X"
                dbgI (Marshal.ReadInt64(dbgDesc)) (Marshal.ReadInt32(dbgDesc + 8n)) (Marshal.ReadInt32(dbgDesc + 12n))
            dbgJ <- dbgJ + 1
            dbgI <- dbgI + 1
        invalidArg "propertyName" (sprintf "Property '%s' not found on target object" propertyName)

    let shapeCount = Marshal.ReadInt64(ctx + nativeint (int ContextOffsets.ShapeCount))
    Marshal.WriteInt64(ctx + nativeint (int ContextOffsets.ShapeCount), shapeCount + 1L)
    let newShapeId = (shapeCount <<< 8) ||| 2L
    let newBlockAddr = blockAddr shapeCount

    Marshal.WriteInt32(newBlockAddr, curPropCount)
    Marshal.WriteInt32(newBlockAddr + 4n, objectSizeOf curBlockAddr)
    Marshal.WriteInt32(newBlockAddr + 8n, flagsOf curBlockAddr)
    Marshal.WriteInt32(newBlockAddr + 12n, 0)

    let oldCellIdx = validityCellIdxOf curBlockAddr
    if oldCellIdx > 0 then
        let vcBase = Marshal.ReadInt64(ctx + nativeint (int ContextOffsets.ValidityCellBase))
        Marshal.WriteInt32(nativeint (vcBase + int64 oldCellIdx), 0)

    let rawFlagBits = ((rawFlags &&& 0x7F) ||| 0x80) <<< 16
    let mutable srcBlk = curBlockAddr
    let mutable srcJ = 0
    let mutable dstBlk = newBlockAddr
    let mutable dstJ = 0
    let mutable i = 0
    while i < curPropCount do
        if srcJ >= maxPB then
            srcBlk <- nativeint (nextBlockAddrOf srcBlk)
            srcJ <- 0
        if dstJ >= maxPB then
            let ovIdx = Marshal.ReadInt64(ctx + nativeint (int ContextOffsets.ShapeCount))
            Marshal.WriteInt64(ctx + nativeint (int ContextOffsets.ShapeCount), ovIdx + 1L)
            let ovBlkAddr = blockAddr ovIdx
            writeNextBlockAddr dstBlk (int64 ovBlkAddr)
            Marshal.WriteInt32(ovBlkAddr, 0)
            Marshal.WriteInt32(ovBlkAddr + 4n, 0)
            Marshal.WriteInt32(ovBlkAddr + 8n, 0)
            Marshal.WriteInt32(ovBlkAddr + 12n, 0)
            dstBlk <- ovBlkAddr
            dstJ <- 0
        let srcDesc = propDescAddr srcBlk srcJ
        let dstDesc = propDescAddr dstBlk dstJ
        Marshal.WriteInt64(dstDesc, Marshal.ReadInt64(srcDesc))
        let rawSI = Marshal.ReadInt32(srcDesc + 8n)
        let newSI =
            if Marshal.ReadInt64(srcDesc) = hash then
                (rawSI &&& 0xFFFF) ||| rawFlagBits
            else
                rawSI
        Marshal.WriteInt32(dstDesc + 8n, newSI)
        Marshal.WriteInt32(dstDesc + 12n, Marshal.ReadInt32(srcDesc + 12n))
        srcJ <- srcJ + 1
        dstJ <- dstJ + 1
        i <- i + 1

    Marshal.WriteInt32(objPtr + 4n, int32 newShapeId)

let private setPropertyFlagsNative (objBits: int64) (propertyName: string) (flags: PropertyFlags) =
    let rawFlags = (PropertyFlags.rawDescriptorBits flags >>> 16) &&& 0x7F
    setPropertyRawFlagsNative objBits propertyName rawFlags

let private defineObjectInternal (spec: ObjectSpec) =
    syncHeapFromContext ()
    let heapBase = Heap.get().FromSpaceBase()
    let initialSlots =
        spec.SlotCapacity
        |> Option.defaultValue (max 8 (spec.Properties.Length + 2))
    let ptr = Heap.get().AllocObject(initialSlots)
    let bits = int64 (int32 (int64 ptr - int64 heapBase))
    let protoRoot = spec.Prototype |> Option.defaultValue (int64 jsUndefined)
    let initialRoots =
        Array.append
            [| bits; protoRoot |]
            (spec.Properties |> List.map (fun p -> p.Value) |> List.toArray)
    let rootStart = Js.Runtime.NetRuntime.pushTemporaryRoots initialRoots
    try
        let rooted = Js.Runtime.NetRuntime.readTemporaryRoots rootStart initialRoots.Length
        let liveBits = rooted[0]
        let liveProto = rooted[1]
        if liveProto <> int64 jsUndefined && liveProto <> int64 jsNull && liveProto <> 0L then
            setPrototypeNative liveBits liveProto
        for i = 0 to spec.Properties.Length - 1 do
            let prop = spec.Properties[i]
            let liveTargetBits = Js.Runtime.NetRuntime.readTemporaryRoots rootStart 1 |> fun xs -> xs[0]
            let liveValueBits = Js.Runtime.NetRuntime.readTemporaryRoots (rootStart + 2 + i) 1 |> fun xs -> xs[0]
            NetRuntime.setNamedPropertySafe liveTargetBits prop.Name liveValueBits
            let currentTargetBits = Js.Runtime.NetRuntime.readTemporaryRoots rootStart 1 |> fun xs -> xs[0]
            setPropertyFlagsNative currentTargetBits prop.Name prop.Flags
        syncAllocPtrToContext ()
        Js.Runtime.NetRuntime.readTemporaryRoots rootStart 1 |> fun xs -> xs[0]
    finally
        Js.Runtime.NetRuntime.popTemporaryRoots rootStart

let defineObjectRaw (spec: ObjectSpec) =
    defineObjectInternal spec

let definePrototypeRaw (spec: ObjectSpec) =
    defineObjectInternal spec

let defineProperty (targetBits: int64) (property: PropertySpec) =
    syncHeapFromContext ()
    let rootStart = Js.Runtime.NetRuntime.pushTemporaryRoots [| targetBits; property.Value |]
    try
        let rooted = Js.Runtime.NetRuntime.readTemporaryRoots rootStart 2
        let liveTargetBits = rooted[0]
        let liveValueBits = rooted[1]
        NetRuntime.setNamedPropertySafe liveTargetBits property.Name liveValueBits
        let currentTargetBits = Js.Runtime.NetRuntime.readTemporaryRoots rootStart 1 |> fun xs -> xs[0]
        setPropertyFlagsNative currentTargetBits property.Name property.Flags
        syncAllocPtrToContext ()
    finally
        Js.Runtime.NetRuntime.popTemporaryRoots rootStart

let defineProperties (targetBits: int64) (properties: PropertySpec list) =
    for property in properties do
        defineProperty targetBits property

let private propertyKeyToInternalNameBits (keyBits: int64) =
    let tag = keyBits &&& 7L
    if tag = 6L then
        let id = keyBits >>> 3
        if id = 1L then int64 (Str.literal "@@1")
        elif id = 2L then int64 (Str.literal "@@2")
        elif id = 3L then int64 (Str.literal "@@3")
        elif id = 4L then int64 (Str.literal "@@4")
        else int64 (Str.literal "@@0")
    else
        // Temporary baseline bring-up hardening:
        // keyBits occasionally arrives as stale/invalid heap bits during heavy
        // polyfill/property-definition traffic. Avoid direct heap-tag probing
        // (`IsString` / `readHeapTagVal`) here and route through the normalized
        // shared-runtime conversion path instead.
        let liveKeyBits = Js.Runtime.NetRuntime.normalizeForwardedHeapValue keyBits
        let symbolKeyBits =
            Js.Runtime.NetRuntime.tryGetHiddenSymbolKey liveKeyBits
            |> Js.Runtime.NetRuntime.normalizeForwardedHeapValue
        if symbolKeyBits <> 0L
           && symbolKeyBits <> int64 jsUndefined
           && symbolKeyBits <> int64 jsNull then
            symbolKeyBits
        else
            let keyText =
                try
                    Js.Runtime.NetRuntime.valueToString (JsValue.FromBits(int32 liveKeyBits))
                with _ ->
                    "undefined"
            int64 (allocStringValue keyText).Bits

let propertyKeyToInternalName (keyBits: int64) =
    let nameBits = propertyKeyToInternalNameBits keyBits
    Js.Runtime.NetRuntime.valueToString (JsValue.FromBits(int32 nameBits))

let applyDefinePropertyDirect (targetBits: int64) (keyBits: int64) (descBits: int64) =
    if targetBits <> int64 jsUndefined && targetBits <> int64 jsNull && targetBits <> 0L then
        let normalizedKeyBits = propertyKeyToInternalNameBits keyBits
        let name = Js.Runtime.NetRuntime.valueToString (JsValue.FromBits(int32 normalizedKeyBits))
        let definePropertyResilient (valueBits: int64) (flags: PropertyFlags) =
            try
                defineProperty targetBits { Name = name; Value = valueBits; Flags = flags }
            with
            | :? System.ArgumentException ->
                // Temporary bring-up hardening:
                // Some host/bridge targets don't participate in native shape
                // flag patching. Preserve value write and continue instead of
                // aborting bootstrap.
                Js.Runtime.NetRuntime.setNamedPropertySafe targetBits name valueBits
            | _ ->
                Js.Runtime.NetRuntime.setNamedPropertySafe targetBits name valueBits
        let valueBits = Js.Runtime.NetRuntime.getNamedProperty descBits "value" |> Js.Runtime.NetRuntime.normalizeForwardedHeapValue
        let writableBits = Js.Runtime.NetRuntime.getNamedProperty descBits "writable" |> Js.Runtime.NetRuntime.normalizeForwardedHeapValue
        let enumerableBits = Js.Runtime.NetRuntime.getNamedProperty descBits "enumerable" |> Js.Runtime.NetRuntime.normalizeForwardedHeapValue
        let configurableBits = Js.Runtime.NetRuntime.getNamedProperty descBits "configurable" |> Js.Runtime.NetRuntime.normalizeForwardedHeapValue
        let getterBits = Js.Runtime.NetRuntime.getNamedProperty descBits "get" |> Js.Runtime.NetRuntime.normalizeForwardedHeapValue
        let setterBits = Js.Runtime.NetRuntime.getNamedProperty descBits "set" |> Js.Runtime.NetRuntime.normalizeForwardedHeapValue
        let flagValue bits =
            bits <> 0L
            && bits <> int64 jsUndefined
            && bits <> int64 jsNull
            && bits <> int64 jsFalse
        let hasGetterValue = getterBits <> int64 jsUndefined && getterBits <> int64 jsNull
        let hasSetterValue = setterBits <> int64 jsUndefined && setterBits <> int64 jsNull
        let getterIsCallable = JsValue.FromBits(int32 getterBits).IsFunction
        let setterIsCallable = JsValue.FromBits(int32 setterBits).IsFunction
        if hasGetterValue && not getterIsCallable then
            raise (System.Exception("TypeError: Getter must be a function"))
        if hasSetterValue && not setterIsCallable then
            raise (System.Exception("TypeError: Setter must be a function"))
        let hasGetter = hasGetterValue && getterIsCallable
        let hasSetter = hasSetterValue && setterIsCallable
        let writable = flagValue writableBits
        let enumerable = flagValue enumerableBits
        let configurable = flagValue configurableBits
        if hasGetter || hasSetter then
            let baseValue = if hasGetter then getterBits else int64 jsUndefined
            definePropertyResilient baseValue (PropertyFlags.create false enumerable configurable)
            if hasGetter then
                Js.Runtime.NetRuntime.setHiddenAccessorGetter targetBits name getterBits
            if hasSetter then
                Js.Runtime.NetRuntime.setHiddenAccessorSetter targetBits name setterBits
            let mutable rawFlags = 0
            if writable then rawFlags <- rawFlags ||| 1
            if enumerable then rawFlags <- rawFlags ||| 2
            if configurable then rawFlags <- rawFlags ||| 4
            if hasGetter then rawFlags <- rawFlags ||| 8
            if hasSetter then rawFlags <- rawFlags ||| 16
            try
                setPropertyRawFlagsNative targetBits name rawFlags
            with
            | :? System.ArgumentException -> ()
            | _ -> ()
        else
            Js.Runtime.NetRuntime.clearHiddenAccessorPair targetBits name
            let flags = PropertyFlags.create writable enumerable configurable
            if System.Environment.GetEnvironmentVariable("JS_TRACE_DEFINE_PROPERTY_DIRECT") = "1"
               && (name = "CLOSURE_FLAGS"
                   || name = "__proto_shadow__"
                   || name = "yt"
                   || name = "findLastIndex"
                   || name = "parseInt"
                   || name = "withResolvers") then
                eprintfn "[definePropertyDirect] target=%d key=%s desc=%d value=%d writable=%d enumerable=%d configurable=%d"
                    targetBits name descBits valueBits writableBits enumerableBits configurableBits
                if Js.Value.Tagged.isHeap (int32 valueBits) then
                    let tag = int (Js.Value.Tagged.readHeapTagVal (int32 valueBits))
                    let ptr = objectPtrFromVal valueBits |> resolveForwardedHeapPtr
                    let word1 = Marshal.ReadInt32(ptr + 4n)
                    let word2 = Marshal.ReadInt32(ptr + 8n)
                    let nameRead =
                        try Js.Runtime.NetRuntime.getNamedProperty valueBits "name"
                        with _ -> int64 jsUndefined
                    eprintfn "[definePropertyDirect-value] key=%s value=%d tag=%d word1=%d word2=%d name=%d"
                        name valueBits tag word1 word2 nameRead
            definePropertyResilient valueBits flags
            if System.Environment.GetEnvironmentVariable("JS_TRACE_DEFINE_PROPERTY_DIRECT") = "1"
               && (name = "findLastIndex" || name = "parseInt" || name = "withResolvers") then
                let readBack = Js.Runtime.NetRuntime.getNamedProperty targetBits name
                eprintfn "[definePropertyDirect-post] target=%d key=%s readBack=%d"
                    targetBits name readBack
    targetBits

let applyGetOwnPropertyDescriptorDirect (objectProtoBits: int64) (targetBits: int64) (keyBits: int64) =
    if targetBits = int64 jsUndefined || targetBits = int64 jsNull || targetBits = 0L then
        int64 jsUndefined
    else
        let name = propertyKeyToInternalName keyBits
        if hasOwnNamedProperty targetBits name then
            let valueBits = Js.Runtime.NetRuntime.getNamedProperty targetBits name
            let getterBits =
                Js.Runtime.NetRuntime.tryGetHiddenAccessorGetter targetBits name
                |> Js.Runtime.NetRuntime.normalizeForwardedHeapValue
            let setterBits =
                Js.Runtime.NetRuntime.tryGetHiddenAccessorSetter targetBits name
                |> Js.Runtime.NetRuntime.normalizeForwardedHeapValue
            let hasAccessor = getterBits <> int64 jsUndefined || setterBits <> int64 jsUndefined
            let descBits =
                defineObjectRaw {
                    DebugName = Some "__getOwnPropertyDescriptorDirect.result"
                    Prototype = Some objectProtoBits
                    SlotCapacity = Some 4
                    Properties = []
                }
            defineProperty descBits { Name = "enumerable"; Value = int64 jsTrue; Flags = PropertyFlags.data }
            defineProperty descBits { Name = "configurable"; Value = int64 jsTrue; Flags = PropertyFlags.data }
            if hasAccessor then
                if getterBits <> int64 jsUndefined then
                    defineProperty descBits { Name = "get"; Value = getterBits; Flags = PropertyFlags.data }
                if setterBits <> int64 jsUndefined then
                    defineProperty descBits { Name = "set"; Value = setterBits; Flags = PropertyFlags.data }
            else
                defineProperty descBits { Name = "value"; Value = valueBits; Flags = PropertyFlags.data }
                defineProperty descBits { Name = "writable"; Value = int64 jsTrue; Flags = PropertyFlags.data }
            descBits
        else
            int64 jsUndefined

let definePropertyByKey (targetBits: int64) (keyBits: int64) (valueBits: int64) (flags: PropertyFlags) =
    syncHeapFromContext ()
    let rootStart = Js.Runtime.NetRuntime.pushTemporaryRoots [| targetBits; keyBits; valueBits |]
    try
        let rooted = Js.Runtime.NetRuntime.readTemporaryRoots rootStart 3
        let liveTargetBits = rooted[0]
        let liveKeyBits = rooted[1]
        let liveValueBits = rooted[2]
        let nameBits = propertyKeyToInternalNameBits liveKeyBits
        let name = Js.Runtime.NetRuntime.valueToString (JsValue.FromBits(int32 nameBits))
        NetRuntime.setNamedPropertySafe liveTargetBits name liveValueBits
        let currentTargetBits = Js.Runtime.NetRuntime.readTemporaryRoots rootStart 1 |> fun xs -> xs[0]
        setPropertyFlagsNative currentTargetBits name flags
        syncAllocPtrToContext ()
    finally
        Js.Runtime.NetRuntime.popTemporaryRoots rootStart

let defineKeyedProperty (targetBits: int64) (property: KeyedPropertySpec) =
    match property.Key with
    | NamedKey name ->
        defineProperty targetBits { Name = name; Value = property.Value; Flags = property.Flags }
    | SymbolKey keyBits ->
        definePropertyByKey targetBits keyBits property.Value property.Flags

let private tryGetDirectPrototypeBits (objBits: int64) =
    let rawPtr = objectPtrFromVal objBits |> resolveForwardedHeapPtr
    let heapTag = int64 (Marshal.ReadInt32(rawPtr)) &&& 0xFFL
    if heapTag = int64 HeapTag.Function then
        let shadowBits =
            Js.Runtime.NetRuntime.tryGetHiddenSlot objBits Js.Runtime.NetRuntime.HiddenSlot.ProtoShadow
            |> Js.Runtime.NetRuntime.normalizeForwardedHeapValue
        if shadowBits <> 0L && shadowBits <> int64 jsUndefined && shadowBits <> int64 jsNull then Some shadowBits else None
    else
        let objPtr = actualTargetPtr objBits
        let ctx = Context.contextPtr
        let shapeTableBase = Marshal.ReadInt64(ctx + nativeint (int ContextOffsets.ShapeTableBase))
        if shapeTableBase = 0L then
            None
        else
            let shapeDescSize = int64 ShapeDescriptorSize
            let shapeId = int64 (Marshal.ReadInt32(objPtr + 4n))
            let tableIdx = shapeId >>> 8
            let blkAddr = nativeint (shapeTableBase + tableIdx * shapeDescSize)
            let flags = Marshal.ReadInt32(blkAddr + 8n)
            if flags &&& 1 = 1 then
                let protoBits = int64 (Marshal.ReadInt32(objPtr + 8n)) |> Js.Runtime.NetRuntime.normalizeForwardedHeapValue
                if protoBits <> 0L && protoBits <> int64 jsUndefined && protoBits <> int64 jsNull then Some protoBits else None
            else
                None

let private hasPropertyByKey (objBits: int64) (keyBits: int64) =
    let nameBits = propertyKeyToInternalNameBits keyBits
    let name = Js.Runtime.NetRuntime.valueToString (JsValue.FromBits(int32 nameBits))
    let sharedProbe =
        Js.Runtime.NetRuntime.tryGetNamedPropertyNoAlloc objBits name
        |> Js.Runtime.NetRuntime.normalizeForwardedHeapValue
    if sharedProbe <> 0L && sharedProbe <> int64 jsUndefined then
        true
    else
        let mutable cur =
            if objBits <> 0L then Some(Js.Runtime.NetRuntime.normalizeForwardedHeapValue objBits) else None
        let mutable found = false
        let mutable guard = 0
        while cur.IsSome && not found && guard < 1024 do
            let currentBits = cur.Value
            if hasOwnNamedProperty currentBits name then
                found <- true
            else
                cur <- tryGetDirectPrototypeBits currentBits
                guard <- guard + 1
        found

let defineMethodValue (jit: Js.Asm.Jit.JitCompiler) (name: string) (impl: JsMethod) =
    let handler (frame: nativeint) =
        let thisBits = Compile.MethodFrame.thisArg frame
        let argc = int (Compile.MethodFrame.argCount frame)
        let args = Array.init argc (fun i -> Compile.MethodFrame.arg frame i)
        impl thisBits args
    let codeAddr = Compile.registerJsCallTrampoline jit name handler
    int64 (BridgeClass.createFunction codeAddr)

let defineMethodProperty
    (jit: Js.Asm.Jit.JitCompiler)
    (targetBits: int64)
    (name: string)
    (flags: PropertyFlags)
    (impl: JsMethod)
    =
    let methodBits = defineMethodValue jit name impl
    defineProperty targetBits { Name = name; Value = methodBits; Flags = flags }
    methodBits

let private defineNativeMethodCode0 (jit: Js.Asm.Jit.JitCompiler) (builtinAddr: int64) =
    Compile.compileJsMethodBuiltinAdapter0 jit builtinAddr

let private defineNativeMethodCode1 (jit: Js.Asm.Jit.JitCompiler) (builtinAddr: int64) =
    Compile.compileJsMethodBuiltinAdapter1 jit builtinAddr

let private defineNativeMethodCode2 (jit: Js.Asm.Jit.JitCompiler) (builtinAddr: int64) =
    Compile.compileJsMethodBuiltinAdapter2 jit builtinAddr

let private defineNativeMethodCode3 (jit: Js.Asm.Jit.JitCompiler) (builtinAddr: int64) =
    Compile.compileJsMethodBuiltinAdapter3 jit builtinAddr

let private defineNativeFunctionCode0 (jit: Js.Asm.Jit.JitCompiler) (builtinAddr: int64) =
    Compile.compileJsBuiltinAdapter0 jit builtinAddr

let private defineNativeFunctionCode1 (jit: Js.Asm.Jit.JitCompiler) (builtinAddr: int64) =
    Compile.compileJsBuiltinAdapter1 jit builtinAddr

let private defineNativeFunctionCode2 (jit: Js.Asm.Jit.JitCompiler) (builtinAddr: int64) =
    Compile.compileJsBuiltinAdapter2 jit builtinAddr

let private defineNativeFunctionCode3 (jit: Js.Asm.Jit.JitCompiler) (builtinAddr: int64) =
    Compile.compileJsBuiltinAdapter3 jit builtinAddr

let private defineNativeFunctionCode5 (jit: Js.Asm.Jit.JitCompiler) (builtinAddr: int64) =
    Compile.compileJsBuiltinAdapter5 jit builtinAddr

let private builtinAddress (name: string) =
    Js.Runtime.BuiltinRegistry.getAddress name

let private defineBuiltinFunctionValue0 (jit: Js.Asm.Jit.JitCompiler) (builtinName: string) =
    int64 (BridgeClass.createFunction (defineNativeFunctionCode0 jit (builtinAddress builtinName)))

let private defineBuiltinFunctionValue1 (jit: Js.Asm.Jit.JitCompiler) (builtinName: string) =
    int64 (BridgeClass.createFunction (defineNativeFunctionCode1 jit (builtinAddress builtinName)))

let private defineBuiltinFunctionValue2 (jit: Js.Asm.Jit.JitCompiler) (builtinName: string) =
    int64 (BridgeClass.createFunction (defineNativeFunctionCode2 jit (builtinAddress builtinName)))

let private defineBuiltinFunctionValue3 (jit: Js.Asm.Jit.JitCompiler) (builtinName: string) =
    int64 (BridgeClass.createFunction (defineNativeFunctionCode3 jit (builtinAddress builtinName)))

let private defineBuiltinFunctionValue5 (jit: Js.Asm.Jit.JitCompiler) (builtinName: string) =
    int64 (BridgeClass.createFunction (defineNativeFunctionCode5 jit (builtinAddress builtinName)))

let private defineBuiltinFunctionProperty1
    (jit: Js.Asm.Jit.JitCompiler)
    (targetBits: int64)
    (name: string)
    (flags: PropertyFlags)
    (builtinName: string)
    =
    let methodBits = defineBuiltinFunctionValue1 jit builtinName
    defineProperty targetBits { Name = name; Value = methodBits; Flags = flags }
    methodBits

let defineNativeMethodProperty0
    (jit: Js.Asm.Jit.JitCompiler)
    (targetBits: int64)
    (name: string)
    (flags: PropertyFlags)
    (builtinAddr: int64)
    =
    let codeAddr = defineNativeMethodCode0 jit builtinAddr
    let methodBits = int64 (BridgeClass.createFunction codeAddr)
    defineProperty targetBits { Name = name; Value = methodBits; Flags = flags }
    methodBits

let defineNativeMethodProperty1
    (jit: Js.Asm.Jit.JitCompiler)
    (targetBits: int64)
    (name: string)
    (flags: PropertyFlags)
    (builtinAddr: int64)
    =
    let codeAddr = defineNativeMethodCode1 jit builtinAddr
    let methodBits = int64 (BridgeClass.createFunction codeAddr)
    defineProperty targetBits { Name = name; Value = methodBits; Flags = flags }
    methodBits

let defineNativeMethodProperty2
    (jit: Js.Asm.Jit.JitCompiler)
    (targetBits: int64)
    (name: string)
    (flags: PropertyFlags)
    (builtinAddr: int64)
    =
    let codeAddr = defineNativeMethodCode2 jit builtinAddr
    let methodBits = int64 (BridgeClass.createFunction codeAddr)
    defineProperty targetBits { Name = name; Value = methodBits; Flags = flags }
    methodBits

let defineNativeMethodProperty3
    (jit: Js.Asm.Jit.JitCompiler)
    (targetBits: int64)
    (name: string)
    (flags: PropertyFlags)
    (builtinAddr: int64)
    =
    let codeAddr = defineNativeMethodCode3 jit builtinAddr
    let methodBits = int64 (BridgeClass.createFunction codeAddr)
    defineProperty targetBits { Name = name; Value = methodBits; Flags = flags }
    methodBits

let defineNativeBuiltinMethodProperty0
    (jit: Js.Asm.Jit.JitCompiler)
    (targetBits: int64)
    (name: string)
    (flags: PropertyFlags)
    (builtinName: string)
    =
    defineNativeMethodProperty0 jit targetBits name flags (builtinAddress builtinName)

let defineNativeBuiltinMethodProperty1
    (jit: Js.Asm.Jit.JitCompiler)
    (targetBits: int64)
    (name: string)
    (flags: PropertyFlags)
    (builtinName: string)
    =
    defineNativeMethodProperty1 jit targetBits name flags (builtinAddress builtinName)

let defineNativeBuiltinMethodProperty2
    (jit: Js.Asm.Jit.JitCompiler)
    (targetBits: int64)
    (name: string)
    (flags: PropertyFlags)
    (builtinName: string)
    =
    defineNativeMethodProperty2 jit targetBits name flags (builtinAddress builtinName)

let defineNativeBuiltinMethodProperty3
    (jit: Js.Asm.Jit.JitCompiler)
    (targetBits: int64)
    (name: string)
    (flags: PropertyFlags)
    (builtinName: string)
    =
    defineNativeMethodProperty3 jit targetBits name flags (builtinAddress builtinName)

let defineNativeBuiltinFoldMethodProperty1
    (jit: Js.Asm.Jit.JitCompiler)
    (targetBits: int64)
    (name: string)
    (flags: PropertyFlags)
    (builtinName: string)
    =
    let builtinAddr = builtinAddress builtinName
    let codeAddr = Compile.compileJsMethodBuiltinFoldAdapter1 jit builtinAddr
    let methodBits = int64 (BridgeClass.createFunction codeAddr)
    defineProperty targetBits { Name = name; Value = methodBits; Flags = flags }
    methodBits

let defineJsMethodPropertyCode
    (targetBits: int64)
    (name: string)
    (flags: PropertyFlags)
    (codeAddr: int64)
    =
    let methodBits = int64 (BridgeClass.createFunction codeAddr)
    defineProperty targetBits { Name = name; Value = methodBits; Flags = flags }
    methodBits

let defineQuotedMethodProperty0
    (jit: Js.Asm.Jit.JitCompiler)
    (targetBits: int64)
    (name: string)
    (flags: PropertyFlags)
    (quotation: Expr<Val -> int64>)
    =
    let builtin = Js.Runtime.Builtins.defineBuiltin name quotation.Raw
    let builtinAddr = Compile.compileBuiltinNative jit builtin 1
    defineNativeMethodProperty0 jit targetBits name flags builtinAddr

let defineQuotedMethodProperty1
    (jit: Js.Asm.Jit.JitCompiler)
    (targetBits: int64)
    (name: string)
    (flags: PropertyFlags)
    (quotation: Expr<Val -> Val -> int64>)
    =
    let builtin = Js.Runtime.Builtins.defineBuiltin name quotation.Raw
    let builtinAddr = Compile.compileBuiltinNative jit builtin 2
    defineNativeMethodProperty1 jit targetBits name flags builtinAddr

let defineQuotedMethodProperty2
    (jit: Js.Asm.Jit.JitCompiler)
    (targetBits: int64)
    (name: string)
    (flags: PropertyFlags)
    (quotation: Expr<Val -> Val -> Val -> int64>)
    =
    let builtin = Js.Runtime.Builtins.defineBuiltin name quotation.Raw
    let builtinAddr = Compile.compileBuiltinNative jit builtin 3
    defineNativeMethodProperty2 jit targetBits name flags builtinAddr

let defineMethodValueFromSource (jit: Js.Asm.Jit.JitCompiler) (source: string) =
    let func = Compile.compileSharedRuntimeWithFunctions jit source
    let bits = Compile.runWithHeap func
    if System.Environment.GetEnvironmentVariable("JS_TRACE_SOURCE_METHOD_BITS") = "1" then
        let raw = int32 bits
        if Js.Value.Tagged.isHeap raw && int (Js.Value.Tagged.readHeapTagVal raw) = 3 then
            let absPtr = nativeint (int64 Js.Value.Tagged.heapBase + bits)
            let funcIdxSmi = System.Runtime.InteropServices.Marshal.ReadInt32(absPtr + 4n)
            let funcIdx = funcIdxSmi >>> 3
            let codeAddr = Js.Runtime.FuncTable.lookup funcIdx
            let snippet =
                let s = source.Replace('\n', ' ').Replace('\r', ' ')
                if s.Length > 96 then s.Substring(0, 96) + "..."
                else s
            printfn "  source_method bits=%d funcIdx=%d code=0x%X src=%s" bits funcIdx codeAddr snippet
    bits

let defineMethodPropertyFromSource
    (jit: Js.Asm.Jit.JitCompiler)
    (targetBits: int64)
    (name: string)
    (flags: PropertyFlags)
    (source: string)
    =
    let methodBits = defineMethodValueFromSource jit source
    defineProperty targetBits { Name = name; Value = methodBits; Flags = flags }
    methodBits

let objectCreateSource =
    // Temporary baseline/runtime-exec bring-up path:
    // avoid the native Object.create builtin adapter here and keep creation on
    // the shared source/runtime path until the late object-static native
    // wrapper crash is cleared.
    "(function(proto, props) { if (proto !== null && typeof proto !== 'object' && typeof proto !== 'function') throw new TypeError('Object prototype may only be an Object or null'); var obj = {}; __setPrototypeOfDirect(obj, proto === undefined ? Object.prototype : proto); if (props !== undefined && props !== null) { for (var key in props) { if (Object.prototype.hasOwnProperty.call(props, key)) Object.defineProperty(obj, key, props[key]); } } return obj; })"

let applyObjectSetPrototypeOf (objBits: int64) (protoBits: int64) =
    if objBits <> int64 jsUndefined && objBits <> int64 jsNull && objBits <> 0L then
        let currentProtoBits =
            let shadowBits =
                Js.Runtime.NetRuntime.tryGetHiddenSlot objBits Js.Runtime.NetRuntime.HiddenSlot.ProtoShadow
                |> Js.Runtime.NetRuntime.normalizeForwardedHeapValue
            if shadowBits <> 0L && shadowBits <> int64 jsUndefined && shadowBits <> int64 jsNull then
                shadowBits
            else
                tryGetDirectPrototypeBits objBits |> Option.defaultValue (int64 jsNull)
        let hostHandleBits =
            Js.Runtime.NetRuntime.tryGetHiddenSlot objBits Js.Runtime.NetRuntime.HiddenSlot.HostHandle
            |> Js.Runtime.NetRuntime.normalizeForwardedHeapValue
        if currentProtoBits <> protoBits then
            if hostHandleBits <> 0L && hostHandleBits <> int64 jsUndefined && hostHandleBits <> int64 jsNull then
                Js.Runtime.NetRuntime.setHiddenSlot objBits Js.Runtime.NetRuntime.HiddenSlot.ProtoShadow protoBits
            else
                setPrototypeBits objBits protoBits
    objBits

let applyObjectCreate (fallbackObjectProto: int64) (protoBits: int64) (propsBits: int64) =
    let protoVal = JsValue.FromBits(int32 protoBits)
    if protoBits <> int64 jsNull
       && protoBits <> int64 jsUndefined
       && not protoVal.IsObject
       && not protoVal.IsFunction then
        raise (System.Exception("TypeError: Object prototype may only be an Object or null"))
    let objectProto =
        let bits = readCtx64 (int ContextOffsets.ObjectProtoAddr)
        if bits <> 0L && bits <> int64 jsUndefined then bits else fallbackObjectProto
    let targetProto =
        if protoBits = int64 jsUndefined then objectProto else protoBits
    let objBits =
        defineObjectInternal {
            DebugName = None
            Prototype = None
            SlotCapacity = Some 8
            Properties = []
        }
    let rootStart = Js.Runtime.NetRuntime.pushTemporaryRoots [| objBits; propsBits |]
    try
        let liveObjBits = Js.Runtime.NetRuntime.readTemporaryRoots rootStart 1 |> fun xs -> xs[0]
        applyObjectSetPrototypeOf liveObjBits targetProto |> ignore
        let livePropsBits = Js.Runtime.NetRuntime.readTemporaryRoots (rootStart + 1) 1 |> fun xs -> xs[0]
        let propsVal = JsValue.FromBits(int32 livePropsBits)
        if livePropsBits <> int64 jsUndefined && livePropsBits <> int64 jsNull && (propsVal.IsObject || propsVal.IsFunction) then
            let keys = Js.Runtime.NetRuntime.enumerateEnumerableKeys livePropsBits
            for keyBits in keys do
                let keyBits = Js.Runtime.NetRuntime.normalizeForwardedHeapValue keyBits
                let keyStr = Js.Runtime.NetRuntime.valueToString (JsValue.FromBits(int32 keyBits))
                let descBits = Js.Runtime.NetRuntime.getNamedProperty livePropsBits keyStr
                let valueBits = Js.Runtime.NetRuntime.getNamedProperty descBits "value"
                let writableBits = Js.Runtime.NetRuntime.getNamedProperty descBits "writable"
                let enumerableBits = Js.Runtime.NetRuntime.getNamedProperty descBits "enumerable"
                let configurableBits = Js.Runtime.NetRuntime.getNamedProperty descBits "configurable"
                let flagValue bits =
                    bits <> 0L
                    && bits <> int64 jsUndefined
                    && bits <> int64 jsNull
                    && bits <> int64 jsFalse
                let flags =
                    PropertyFlags.create
                        (flagValue writableBits)
                        (flagValue enumerableBits)
                        (flagValue configurableBits)
                let currentObjBits = Js.Runtime.NetRuntime.readTemporaryRoots rootStart 1 |> fun xs -> xs[0]
                defineProperty currentObjBits { Name = keyStr; Value = valueBits; Flags = flags }
        Js.Runtime.NetRuntime.readTemporaryRoots rootStart 1 |> fun xs -> xs[0]
    finally
        Js.Runtime.NetRuntime.popTemporaryRoots rootStart

let defineObjectSetPrototypeOfMethod
    (jit: Js.Asm.Jit.JitCompiler)
    (targetBits: int64)
    =
    // Temporary baseline/runtime-exec bring-up path:
    // keep Object.setPrototypeOf on a managed shared implementation to avoid
    // late source-wrapper crashes in the page-script path while still using the
    // canonical prototype mutation helper.
    defineMethodProperty jit targetBits "setPrototypeOf" PropertyFlags.method_ (fun _this args ->
        let objBits = if args.Length > 0 then args[0] else int64 jsUndefined
        let protoBits = if args.Length > 1 then args[1] else int64 jsUndefined
        applyObjectSetPrototypeOf objBits protoBits)

let defineObjectCreateMethod
    (jit: Js.Asm.Jit.JitCompiler)
    (targetBits: int64)
    =
    // Temporary baseline/runtime-exec bring-up path:
    // keep Object.create on a managed shared implementation so runtime-exec
    // stops depending on the fragile source-wrapper chain around create +
    // setPrototypeOf during large page bootstrap.
    defineMethodProperty jit targetBits "create" PropertyFlags.method_ (fun _this args ->
        let protoBits = if args.Length > 0 then args[0] else int64 jsUndefined
        let propsBits = if args.Length > 1 then args[1] else int64 jsUndefined
        applyObjectCreate targetBits protoBits propsBits)

let defineObjectAssignMethod
    (jit: Js.Asm.Jit.JitCompiler)
    (targetBits: int64)
    =
    // Temporary baseline/runtime-exec bring-up path:
    // keep Object.assign on shared NetRuntime enumeration/property reads until
    // the native fold builtin can handle shared/bridge-backed object shells on
    // the page-script path.
    defineMethodProperty jit targetBits "assign" PropertyFlags.method_ (fun _this args ->
        let targetObj =
            if args.Length > 0 then args[0] else int64 jsUndefined
            |> Js.Runtime.NetRuntime.normalizeForwardedHeapValue
        let mutable sourceIdx = 1
        while sourceIdx < args.Length do
            let sourceObj =
                args[sourceIdx]
                |> Js.Runtime.NetRuntime.normalizeForwardedHeapValue
            if sourceObj <> int64 jsUndefined && sourceObj <> int64 jsNull then
                let rootStart =
                    Js.Runtime.NetRuntime.pushTemporaryRoots
                        [| targetObj; sourceObj |]
                try
                    let rooted = Js.Runtime.NetRuntime.readTemporaryRoots rootStart 2
                    let liveTargetObj = rooted[0]
                    let liveSourceObj = rooted[1]
                    let keys = Js.Runtime.NetRuntime.enumerateEnumerableKeys liveSourceObj
                    for keyBits in keys do
                        let keyBits = Js.Runtime.NetRuntime.normalizeForwardedHeapValue keyBits
                        let keyStr = Js.Runtime.NetRuntime.valueToString (JsValue.FromBits(int32 keyBits))
                        let valueBits =
                            Js.Runtime.NetRuntime.getNamedProperty liveSourceObj keyStr
                            |> Js.Runtime.NetRuntime.normalizeForwardedHeapValue
                        Js.Runtime.NetRuntime.setNamedPropertySafe liveTargetObj keyStr valueBits
                finally
                    Js.Runtime.NetRuntime.popTemporaryRoots rootStart
            sourceIdx <- sourceIdx + 1
        targetObj)

let defineObjectDefinePropertiesMethod
    (jit: Js.Asm.Jit.JitCompiler)
    (targetBits: int64)
    =
    // Temporary shared-runtime bring-up path:
    // keep Object.defineProperties on managed key enumeration/descriptor
    // application until baseline runtime-exec key builtins converge.
    defineMethodProperty jit targetBits "defineProperties" PropertyFlags.method_ (fun _this args ->
        let objBits = if args.Length > 0 then args[0] else int64 jsUndefined
        let propsBits = if args.Length > 1 then args[1] else int64 jsUndefined
        if objBits = int64 jsUndefined || objBits = int64 jsNull then
            raise (System.Exception("TypeError: Cannot convert undefined or null to object"))
        let propsVal = JsValue.FromBits(int32 propsBits)
        if propsBits <> int64 jsUndefined && propsBits <> int64 jsNull && (propsVal.IsObject || propsVal.IsFunction) then
            let rootStart = Js.Runtime.NetRuntime.pushTemporaryRoots [| objBits; propsBits |]
            try
                let rooted = Js.Runtime.NetRuntime.readTemporaryRoots rootStart 2
                let liveTarget = rooted[0]
                let liveProps = rooted[1]
                let keys = Js.Runtime.NetRuntime.enumerateEnumerableKeys liveProps
                for keyBits in keys do
                    let liveKeyBits = Js.Runtime.NetRuntime.normalizeForwardedHeapValue keyBits
                    let keyName = Js.Runtime.NetRuntime.valueToString (JsValue.FromBits(int32 liveKeyBits))
                    let descBits =
                        Js.Runtime.NetRuntime.getNamedProperty liveProps keyName
                        |> Js.Runtime.NetRuntime.normalizeForwardedHeapValue
                    applyDefinePropertyDirect liveTarget liveKeyBits descBits |> ignore
            finally
                Js.Runtime.NetRuntime.popTemporaryRoots rootStart
        objBits)

let private escapeJsonString (s: string) =
    s
        .Replace("\\", "\\\\")
        .Replace("\"", "\\\"")
        .Replace("\n", "\\n")
        .Replace("\r", "\\r")
        .Replace("\t", "\\t")

let private defineManagedJsonStringifyMethod
    (jit: Js.Asm.Jit.JitCompiler)
    (jsonObjBits: int64)
    =
    // Temporary shared-runtime bring-up path:
    // keep JSON.stringify off the source-level replace/join stack until
    // string replace and omitted-separator join are correct again on the
    // baseline runtime-exec path.
    defineMethodProperty jit jsonObjBits "stringify" PropertyFlags.method_ (fun _this args ->
        let valueBits =
            if args.Length > 0 then args[0] |> NetRuntime.normalizeForwardedHeapValue
            else int64 jsUndefined
        let replacerBits =
            if args.Length > 1 then args[1] |> NetRuntime.normalizeForwardedHeapValue
            else int64 jsUndefined
        let spaceBits =
            if args.Length > 2 then args[2] |> NetRuntime.normalizeForwardedHeapValue
            else int64 jsUndefined

        let indent =
            let v = JsValue.FromBits(int32 spaceBits)
            if v.IsInt32 then
                String.replicate (max 0 (v.ToInt32())) " "
            elif v.IsSmi then
                String.replicate (max 0 (v.ToSmi())) " "
            elif v.IsString then
                NetRuntime.valueToString v
            else
                ""

        let getArrayLengthBits (bits: int64) =
            try
                let lenBits = NetRuntime.getNamedProperty bits "length" |> NetRuntime.normalizeForwardedHeapValue
                let lenVal = JsValue.FromBits(int32 lenBits)
                if lenVal.IsInt32 then lenVal.ToInt32()
                elif lenVal.IsSmi then lenVal.ToSmi()
                else 0
            with _ ->
                0

        let getArrayItemBits (bits: int64) (idx: int) =
            try
                NetRuntime.getNamedProperty bits (string idx) |> NetRuntime.normalizeForwardedHeapValue
            with _ ->
                int64 jsUndefined

        let allowedKeys =
            let rv = JsValue.FromBits(int32 replacerBits)
            if rv.IsArray then
                let keys = HashSet<string>()
                let len =
                    getArrayLengthBits replacerBits
                for i = 0 to max 0 (len - 1) do
                    let itemBits =
                        getArrayItemBits replacerBits i
                    if itemBits <> int64 jsUndefined then
                        let key = NetRuntime.valueToString (JsValue.FromBits(int32 itemBits))
                        keys.Add(key) |> ignore
                Some keys
            else
                None

        let seen = HashSet<int64>()

        let rec pad depth =
            if indent = "" || depth <= 0 then "" else String.replicate depth indent

        let rec ser (key: string) (bits: int64) (depth: int) : string option =
            let bits = bits |> NetRuntime.normalizeForwardedHeapValue
            let value = JsValue.FromBits(int32 bits)
            if bits = int64 jsUndefined || value.IsFunction then
                None
            elif bits = int64 jsNull then
                Some "null"
            elif value.IsBool then
                Some (if bits = int64 jsTrue then "true" else "false")
            elif value.IsNumber then
                Some (NetRuntime.valueToString value)
            elif value.IsString then
                Some ("\"" + escapeJsonString (NetRuntime.valueToString value) + "\"")
            elif value.IsArray then
                if not (seen.Add bits) then
                    raise (Exception("Converting circular structure to JSON"))
                let len =
                    getArrayLengthBits bits
                let items =
                    [ for i in 0 .. max 0 (len - 1) do
                        let itemBits =
                            getArrayItemBits bits i
                        yield defaultArg (ser (string i) itemBits (depth + 1)) "null" ]
                seen.Remove bits |> ignore
                if indent = "" then
                    Some ("[" + String.concat "," items + "]")
                else
                    let innerPad = pad (depth + 1)
                    let outerPad = pad depth
                    Some ("[\n" + innerPad + String.concat (",\n" + innerPad) items + "\n" + outerPad + "]")
            elif value.IsObject || value.IsFunction then
                if not (seen.Add bits) then
                    raise (Exception("Converting circular structure to JSON"))
                let rawKeys = NetRuntime.enumerateEnumerableKeys bits
                let entries =
                    rawKeys
                    |> Array.choose (fun keyBits ->
                        let keyBits = keyBits |> NetRuntime.normalizeForwardedHeapValue
                        let keyText = NetRuntime.valueToString (JsValue.FromBits(int32 keyBits))
                        let includeKey =
                            match allowedKeys with
                            | Some keys -> keys.Contains keyText
                            | None -> true
                        if not includeKey then
                            None
                        else
                            let childBits =
                                NetRuntime.getNamedProperty bits keyText
                                |> NetRuntime.normalizeForwardedHeapValue
                            match ser keyText childBits (depth + 1) with
                            | Some rendered ->
                                let sep = if indent = "" then ":" else ": "
                                Some ("\"" + escapeJsonString keyText + "\"" + sep + rendered)
                            | None -> None)
                    |> Array.toList
                seen.Remove bits |> ignore
                if entries.IsEmpty then
                    Some "{}"
                elif indent = "" then
                    Some ("{" + String.concat "," entries + "}")
                else
                    let innerPad = pad (depth + 1)
                    let outerPad = pad depth
                    Some ("{\n" + innerPad + String.concat (",\n" + innerPad) entries + "\n" + outerPad + "}")
            else
                None

        let rendered =
            match ser "" valueBits 0 with
            | Some text -> text
            | None -> "null"
        int64 (allocStringValue rendered).Bits)

let linkConstructorAndPrototype (ctorBits: int64) (protoBits: int64) =
    NetRuntime.setNamedPropertySafe ctorBits "prototype" protoBits
    setPropertyFlagsNative ctorBits "prototype" PropertyFlags.method_
    NetRuntime.setNamedPropertySafe protoBits "constructor" ctorBits
    setPropertyFlagsNative protoBits "constructor" PropertyFlags.method_

let relinkCoreConstructorsToIntrinsicPrototypes () =
    let tryRelink (ctorName: string) (protoBits: int64) =
        let ctorBits =
            let live = NetRuntime.getGlobalProperty ctorName
            if live <> int64 jsUndefined && live <> 0L then live
            else NetRuntime.tryGetGlobal ctorName |> Option.defaultValue 0L
        match ctorBits with
        | ctorBits when ctorBits <> 0L && protoBits <> 0L ->
            let ctorVal = JsValue.FromBits(int32 ctorBits)
            if ctorVal.IsFunction || ctorVal.IsObject then
                linkConstructorAndPrototype ctorBits protoBits
        | _ -> ()

    tryRelink "Object" (readCtx64 (int ContextOffsets.ObjectProtoAddr))
    tryRelink "Function" (readCtx64 (int ContextOffsets.FunctionProtoAddr))
    tryRelink "Array" (readCtx64 (int ContextOffsets.ArrayProtoAddr))
    tryRelink "String" (readCtx64 (int ContextOffsets.StringProtoAddr))
    tryRelink "Number" (readCtx64 (int ContextOffsets.NumberProtoAddr))
    tryRelink "Boolean" (readCtx64 (int ContextOffsets.BooleanProtoAddr))
    tryRelink "RegExp" (readCtx64 (int ContextOffsets.RegExpProtoAddr))
    match NetRuntime.tryGetGlobal "__DateProto" with
    | Some dateProtoBits -> tryRelink "Date" dateProtoBits
    | None -> ()

let repairCoreConstructorStatics (jit: Js.Asm.Jit.JitCompiler) =
    let isObjectLikeValueBitsLocal (bits: int64) =
        let bits = Js.Runtime.NetRuntime.normalizeForwardedHeapValue bits
        let value = JsValue.FromBits(int32 bits)
        value.IsObject || value.IsArray || value.IsFunction
    let setHiddenObjectFlagLocal
        (objBits: int64)
        (slot: Js.Runtime.NetRuntime.HiddenSlot)
        (flagBits: int64)
        =
        if isObjectLikeValueBitsLocal objBits then
            NetRuntime.setHiddenSlot objBits slot flagBits
    let getHiddenObjectFlagLocal
        (objBits: int64)
        (slot: Js.Runtime.NetRuntime.HiddenSlot)
        =
        if isObjectLikeValueBitsLocal objBits then
            NetRuntime.tryGetHiddenSlot objBits slot |> Js.Runtime.NetRuntime.normalizeForwardedHeapValue
        else
            int64 jsUndefined
    let objectCtor =
        match NetRuntime.tryGetGlobal "__ObjectCtor" with
        | Some bits when bits <> 0L && bits <> int64 jsUndefined -> bits
        | _ -> NetRuntime.getGlobalProperty "Object"
    let objectVal = JsValue.FromBits(int32 objectCtor)
    if objectCtor <> 0L && objectCtor <> int64 jsUndefined && (objectVal.IsFunction || objectVal.IsObject) then
        let ensureMethod name define =
            let existing =
                NetRuntime.getNamedProperty objectCtor name
                |> NetRuntime.normalizeForwardedHeapValue
            if existing = 0L || existing = int64 jsUndefined then
                define ()
        let relinkMethodIfDrifted name hiddenName =
            match NetRuntime.tryGetGlobal hiddenName with
            | Some bits when bits <> 0L && bits <> int64 jsUndefined ->
                let existing =
                    NetRuntime.getNamedProperty objectCtor name
                    |> NetRuntime.normalizeForwardedHeapValue
                if existing <> bits then
                    defineProperty objectCtor { Name = name; Value = bits; Flags = PropertyFlags.method_ }
            | _ -> ()
        relinkMethodIfDrifted "keys" "__ObjectKeysFn"
        relinkMethodIfDrifted "values" "__ObjectValuesFn"
        relinkMethodIfDrifted "entries" "__ObjectEntriesFn"
        ensureMethod "assign" (fun () ->
            ignore (defineObjectAssignMethod jit objectCtor))
        ensureMethod "defineProperty" (fun () ->
            ignore (defineMethodPropertyFromSource jit objectCtor "defineProperty" PropertyFlags.method_ "(function(obj, prop, desc) { return __definePropertyDirect(obj, prop, desc); })"))
        ensureMethod "defineProperties" (fun () ->
            ignore (defineObjectDefinePropertiesMethod jit objectCtor))
        ensureMethod "getPrototypeOf" (fun () ->
            ignore (defineMethodPropertyFromSource jit objectCtor "getPrototypeOf" PropertyFlags.method_ "(function(obj) { return __getPrototypeOfDirect(obj); })"))
        ensureMethod "setPrototypeOf" (fun () ->
            ignore (defineObjectSetPrototypeOfMethod jit objectCtor))
        ensureMethod "getOwnPropertyDescriptor" (fun () ->
            ignore (defineMethodPropertyFromSource jit objectCtor "getOwnPropertyDescriptor" PropertyFlags.method_ "(function(obj, prop) { return __getOwnPropertyDescriptorDirect(obj, prop); })"))
        ensureMethod "getOwnPropertyNames" (fun () ->
            let maybeNamesFn =
                match NetRuntime.tryGetGlobal "__ObjectGetOwnPropertyNamesFn" with
                | Some bits when bits <> 0L && bits <> int64 jsUndefined -> Some bits
                | _ -> None
            match maybeNamesFn with
            | Some bits ->
                defineProperty objectCtor { Name = "getOwnPropertyNames"; Value = bits; Flags = PropertyFlags.method_ }
            | None ->
                ignore (defineMethodPropertyFromSource jit objectCtor "getOwnPropertyNames" PropertyFlags.method_ "(function(obj) { if (obj === null || obj === undefined) throw new TypeError('Cannot convert undefined or null to object'); return Object.keys(obj); })"))
        ensureMethod "create" (fun () ->
            ignore (defineObjectCreateMethod jit objectCtor))
        ensureMethod "getOwnPropertySymbols" (fun () ->
            ignore (defineNativeBuiltinMethodProperty1 jit objectCtor "getOwnPropertySymbols" PropertyFlags.method_ "js_object_get_own_property_symbols"))
        ensureMethod "freeze" (fun () ->
            let freezeImpl (_this: int64) (args: int64 array) =
                let objBits = if args.Length > 0 then args[0] else int64 jsUndefined
                // Temporary shared-runtime bring-up behavior:
                // keep freeze/seal/extensibility checks coherent for polyfill
                // capability probes until the native shape-patching path is
                // fully reliable again on the baseline runtime-exec path.
                if isObjectLikeValueBitsLocal objBits then
                    setHiddenObjectFlagLocal objBits Js.Runtime.NetRuntime.HiddenSlot.ObjectNonExtensible (int64 jsTrue)
                    setHiddenObjectFlagLocal objBits Js.Runtime.NetRuntime.HiddenSlot.ObjectSealed (int64 jsTrue)
                    setHiddenObjectFlagLocal objBits Js.Runtime.NetRuntime.HiddenSlot.ObjectFrozen (int64 jsTrue)
                objBits
            ignore (defineMethodProperty jit objectCtor "freeze" PropertyFlags.method_ freezeImpl))
        ensureMethod "seal" (fun () ->
            let sealImpl (_this: int64) (args: int64 array) =
                let objBits = if args.Length > 0 then args[0] else int64 jsUndefined
                if isObjectLikeValueBitsLocal objBits then
                    setHiddenObjectFlagLocal objBits Js.Runtime.NetRuntime.HiddenSlot.ObjectNonExtensible (int64 jsTrue)
                    setHiddenObjectFlagLocal objBits Js.Runtime.NetRuntime.HiddenSlot.ObjectSealed (int64 jsTrue)
                objBits
            ignore (defineMethodProperty jit objectCtor "seal" PropertyFlags.method_ sealImpl))
        ensureMethod "isFrozen" (fun () ->
            let isFrozenImpl (_this: int64) (args: int64 array) =
                let objBits = if args.Length > 0 then args[0] else int64 jsUndefined
                let frozenBits = getHiddenObjectFlagLocal objBits Js.Runtime.NetRuntime.HiddenSlot.ObjectFrozen
                if frozenBits <> 0L && frozenBits <> int64 jsUndefined && frozenBits <> int64 jsFalse then int64 jsTrue else int64 jsFalse
            ignore (defineMethodProperty jit objectCtor "isFrozen" PropertyFlags.method_ isFrozenImpl))
        ensureMethod "isSealed" (fun () ->
            let isSealedImpl (_this: int64) (args: int64 array) =
                let objBits = if args.Length > 0 then args[0] else int64 jsUndefined
                let sealedBits = getHiddenObjectFlagLocal objBits Js.Runtime.NetRuntime.HiddenSlot.ObjectSealed
                if sealedBits <> 0L && sealedBits <> int64 jsUndefined && sealedBits <> int64 jsFalse then int64 jsTrue else int64 jsFalse
            ignore (defineMethodProperty jit objectCtor "isSealed" PropertyFlags.method_ isSealedImpl))
        ensureMethod "fromEntries" (fun () ->
            ignore (defineNativeBuiltinMethodProperty1 jit objectCtor "fromEntries" PropertyFlags.method_ "js_object_from_entries"))
        ensureMethod "is" (fun () ->
            ignore (defineNativeBuiltinMethodProperty2 jit objectCtor "is" PropertyFlags.method_ "js_same_value"))
        ensureMethod "preventExtensions" (fun () ->
            let preventExtensionsImpl (_this: int64) (args: int64 array) =
                let objBits = if args.Length > 0 then args[0] else int64 jsUndefined
                if isObjectLikeValueBitsLocal objBits then
                    setHiddenObjectFlagLocal objBits Js.Runtime.NetRuntime.HiddenSlot.ObjectNonExtensible (int64 jsTrue)
                objBits
            ignore (defineMethodProperty jit objectCtor "preventExtensions" PropertyFlags.method_ preventExtensionsImpl))
        ensureMethod "isExtensible" (fun () ->
            let isExtensibleImpl (_this: int64) (args: int64 array) =
                let objBits = if args.Length > 0 then args[0] else int64 jsUndefined
                let nonExtensibleBits = getHiddenObjectFlagLocal objBits Js.Runtime.NetRuntime.HiddenSlot.ObjectNonExtensible
                if nonExtensibleBits <> 0L && nonExtensibleBits <> int64 jsUndefined && nonExtensibleBits <> int64 jsFalse then int64 jsFalse else int64 jsTrue
            ignore (defineMethodProperty jit objectCtor "isExtensible" PropertyFlags.method_ isExtensibleImpl))
        ensureMethod "hasOwn" (fun () ->
            ignore (defineNativeBuiltinMethodProperty2 jit objectCtor "hasOwn" PropertyFlags.method_ "js_object_has_own"))
    let relinkCollectionCtor liveName hiddenName =
        match NetRuntime.tryGetGlobal hiddenName with
        | Some bits when bits <> 0L && bits <> int64 jsUndefined ->
            let value = JsValue.FromBits(int32 bits)
            if value.IsFunction || value.IsObject then
                NetRuntime.setGlobalProperty liveName bits
                NetRuntime.setGlobal liveName bits
        | _ -> ()
    let relinkCtorStaticMethod liveName hiddenCtorName methodName =
        match NetRuntime.tryGetGlobal hiddenCtorName with
        | Some ctorBits when ctorBits <> 0L && ctorBits <> int64 jsUndefined ->
            let liveCtorBits =
                let live = NetRuntime.getGlobalProperty liveName |> NetRuntime.normalizeForwardedHeapValue
                if live <> 0L && live <> int64 jsUndefined then live else ctorBits
            let hiddenMethodBits =
                NetRuntime.getNamedProperty ctorBits methodName
                |> NetRuntime.normalizeForwardedHeapValue
            if hiddenMethodBits <> 0L && hiddenMethodBits <> int64 jsUndefined then
                let liveMethodBits =
                    NetRuntime.getNamedProperty liveCtorBits methodName
                    |> NetRuntime.normalizeForwardedHeapValue
                if liveMethodBits <> hiddenMethodBits then
                    defineProperty liveCtorBits { Name = methodName; Value = hiddenMethodBits; Flags = PropertyFlags.method_ }
        | _ -> ()
    let relinkPrototypeMethod ctorHiddenName methodName methodHiddenName =
        match NetRuntime.tryGetGlobal ctorHiddenName, NetRuntime.tryGetGlobal methodHiddenName with
        | Some ctorBits, Some methodBits
            when ctorBits <> 0L
                 && ctorBits <> int64 jsUndefined
                 && methodBits <> 0L
                 && methodBits <> int64 jsUndefined ->
            let protoBits =
                NetRuntime.getNamedProperty ctorBits "prototype"
                |> NetRuntime.normalizeForwardedHeapValue
            if isObjectLikeValueBitsLocal protoBits then
                let current =
                    NetRuntime.getNamedProperty protoBits methodName
                    |> NetRuntime.normalizeForwardedHeapValue
                if current <> methodBits then
                    defineProperty protoBits { Name = methodName; Value = methodBits; Flags = PropertyFlags.method_ }
        | _ -> ()
    // Keep collection constructors on the canonical shared-runtime surface after
    // bridge/prelude runs. This avoids drifting onto prelude-local polyfills
    // whose semantics diverge from the managed constructors defined here.
    relinkCollectionCtor "Map" "__MapCtor"
    relinkCollectionCtor "Set" "__SetCtor"
    relinkCollectionCtor "WeakMap" "__WeakMapCtor"
    relinkCollectionCtor "WeakSet" "__WeakSetCtor"
    relinkCollectionCtor "Symbol" "__SymbolCtor"
    relinkCollectionCtor "Promise" "__PromiseCtor"
    relinkCtorStaticMethod "Symbol" "__SymbolCtor" "iterator"
    relinkCtorStaticMethod "Symbol" "__SymbolCtor" "toPrimitive"
    relinkCtorStaticMethod "Symbol" "__SymbolCtor" "toStringTag"
    relinkCtorStaticMethod "Symbol" "__SymbolCtor" "hasInstance"
    relinkCtorStaticMethod "Symbol" "__SymbolCtor" "for"
    relinkCtorStaticMethod "Symbol" "__SymbolCtor" "keyFor"
    relinkCtorStaticMethod "Promise" "__PromiseCtor" "resolve"
    relinkCtorStaticMethod "Promise" "__PromiseCtor" "reject"
    relinkCtorStaticMethod "Promise" "__PromiseCtor" "all"
    relinkCtorStaticMethod "Promise" "__PromiseCtor" "race"
    relinkCtorStaticMethod "Promise" "__PromiseCtor" "allSettled"
    relinkCtorStaticMethod "Promise" "__PromiseCtor" "any"
    relinkPrototypeMethod "__WeakMapCtor" "set" "__WeakMapSetFn"
    relinkPrototypeMethod "__WeakMapCtor" "get" "__WeakMapGetFn"
    relinkPrototypeMethod "__WeakMapCtor" "has" "__WeakMapHasFn"

let publishGlobal (name: string) (valueBits: int64) =
    NetRuntime.setGlobal name valueBits
    NetRuntime.setGlobalProperty name valueBits

let publishContext (offset: int64) (valueBits: int64) =
    writeCtx64 (int offset) valueBits

let stringValue (value: string) =
    syncHeapFromContext ()
    let bits = int64 (Heap.allocStringValue value).Bits
    syncAllocPtrToContext ()
    bits

let private numberPrimitiveBits (bits: int64) =
    let bits = Js.Runtime.NetRuntime.normalizeForwardedHeapValue bits
    let value = JsValue.FromBits(int32 bits)
    if value.IsNumber then
        bits
    else
        Compile.domFloat System.Double.NaN

let private isObjectLikeValueBits (bits: int64) =
    let bits = Js.Runtime.NetRuntime.normalizeForwardedHeapValue bits
    let value = JsValue.FromBits(int32 bits)
    value.IsObject || value.IsArray || value.IsFunction

let private setHiddenObjectFlag
    (objBits: int64)
    (slot: Js.Runtime.NetRuntime.HiddenSlot)
    (flagBits: int64)
    =
    if isObjectLikeValueBits objBits then
        Js.Runtime.NetRuntime.setHiddenSlot objBits slot flagBits

let private getHiddenObjectFlag (objBits: int64) (slot: Js.Runtime.NetRuntime.HiddenSlot) =
    if isObjectLikeValueBits objBits then
        Js.Runtime.NetRuntime.tryGetHiddenSlot objBits slot
        |> Js.Runtime.NetRuntime.normalizeForwardedHeapValue
    else
        int64 jsUndefined

let propertyNameValue (name: string) =
    match propertyNameValueCache.TryGetValue name with
    | true, bits -> bits
    | _ ->
        syncHeapFromContext ()
        let bits = int64 (int32 (Heap.get().AllocPermanentString(name)))
        syncAllocPtrToContext ()
        propertyNameValueCache.[name] <- bits
        bits

let arrayValue (items: int64 array) =
    let rootStart = Js.Runtime.NetRuntime.pushTemporaryRoots items
    syncHeapFromContext ()
    try
        let heap = Heap.get()
        let heapBase = heap.FromSpaceBase()
        let len = items.Length
        let ptr = heap.AllocRaw(8 + len * 4)
        let rootedItems = Js.Runtime.NetRuntime.readTemporaryRoots rootStart len
        let header = 4 ||| (0x42 <<< 8) ||| (len <<< 16)
        Marshal.WriteInt32(ptr, header)
        Marshal.WriteInt32(ptr + 4n, 0)
        let mutable i = 0
        while i < len do
            Marshal.WriteInt32(ptr + nativeint (8 + i * 4), int32 rootedItems.[i])
            i <- i + 1
        let bits = int64 (int32 (int64 ptr - int64 heapBase))
        syncAllocPtrToContext ()
        bits
    finally
        Js.Runtime.NetRuntime.popTemporaryRoots rootStart

let private objectEntryPairsArray (objBits: int64) (keys: int64 array) (readValue: int64 -> int64 -> int64) =
    let mutable liveObjBits = Js.Runtime.NetRuntime.normalizeForwardedHeapValue objBits
    let entries = ResizeArray<int64>()
    let traceEntries = System.Environment.GetEnvironmentVariable("JS_TRACE_OBJECT_ENTRIES") = "1"
    for keyBits0 in keys do
        let keyBits = Js.Runtime.NetRuntime.normalizeForwardedHeapValue keyBits0
        let preReadStart = Js.Runtime.NetRuntime.pushTemporaryRoots [| liveObjBits; keyBits |]
        let valueBits =
            try
                let rooted = Js.Runtime.NetRuntime.readTemporaryRoots preReadStart 2
                liveObjBits <- rooted[0] |> Js.Runtime.NetRuntime.normalizeForwardedHeapValue
                readValue liveObjBits rooted[1] |> Js.Runtime.NetRuntime.normalizeForwardedHeapValue
            finally
                Js.Runtime.NetRuntime.popTemporaryRoots preReadStart
        let roots =
            Array.concat [|
                [| liveObjBits; keyBits; valueBits |]
                entries.ToArray()
            |]
        let rootStart = Js.Runtime.NetRuntime.pushTemporaryRoots roots
        try
            let rooted = Js.Runtime.NetRuntime.readTemporaryRoots rootStart roots.Length
            let pairBits = arrayValue [| rooted[1]; rooted[2] |]
            let refreshed = Js.Runtime.NetRuntime.readTemporaryRoots rootStart roots.Length
            liveObjBits <- refreshed[0] |> Js.Runtime.NetRuntime.normalizeForwardedHeapValue
            entries.Clear()
            for i = 3 to refreshed.Length - 1 do
                entries.Add(refreshed[i] |> Js.Runtime.NetRuntime.normalizeForwardedHeapValue)
            entries.Add(pairBits |> Js.Runtime.NetRuntime.normalizeForwardedHeapValue)
            if traceEntries then
                let lastBits = entries.[entries.Count - 1] |> Js.Runtime.NetRuntime.normalizeForwardedHeapValue
                if lastBits = int64 jsUndefined then
                    eprintfn "[object-entries-undefined-pair] key=%d value=%d count=%d target=%d"
                        keyBits valueBits entries.Count liveObjBits
        finally
            Js.Runtime.NetRuntime.popTemporaryRoots rootStart
    if traceEntries then
        let tail =
            entries
            |> Seq.skip (max 0 (entries.Count - 5))
            |> Seq.mapi (fun i bits -> sprintf "%d:%d" (entries.Count - min entries.Count 5 + i) bits)
            |> String.concat ","
        eprintfn "[object-entries-final] target=%d keys=%d entries=%d tail=[%s]"
            liveObjBits keys.Length entries.Count tail
    arrayValue (entries.ToArray())

let arrayPushValue (arrBits: int64) (valueBits: int64) =
    let tracePush = System.Environment.GetEnvironmentVariable("JS_BASELINE_RUNTIME_EXEC_TRACE_PUSH") = "1"
    if tracePush then
        eprintfn "[bre-push] arr=%d value=%d" arrBits valueBits
    syncHeapFromContext ()
    let heap = Heap.get()
    let mutable arrPtr = objectPtrFromVal arrBits |> resolveForwardedPtr
    let headerTag = int64 (Marshal.ReadInt32(arrPtr)) &&& 0xFFL
    if headerTag <> int64 HeapTag.Array then
        invalidArg "arrBits" "arrayPushValue requires an array value"

    let oldHeader = Marshal.ReadInt32(arrPtr)
    let oldLen = (oldHeader >>> 16) &&& 0xFFFF
    let newLen = oldLen + 1
    let writePos = arrPtr + nativeint (8 + oldLen * 4)
    let alignedEnd = nativeint ((int64 writePos + 4L + 7L) &&& -8L)
    let cur = heap.FreePtr()
    let allocEnd = heap.FromSpaceLimit()
    if tracePush then
        eprintfn "[bre-push-detail] arr=%d ptr=0x%X header=0x%X oldLen=%d newLen=%d write=0x%X cur=0x%X limit=0x%X inPlace=%b"
            arrBits arrPtr oldHeader oldLen newLen writePos cur allocEnd (writePos >= cur && alignedEnd <= allocEnd)

    if writePos < cur || alignedEnd > allocEnd then
        let newCap = if oldLen < 4 then 8 else oldLen * 2
        let newPtr = heap.AllocRaw(8 + newCap * 4)
        let companion = Marshal.ReadInt32(arrPtr + 4n)
        let newHeader = (oldHeader &&& 0xFFFF) ||| (newLen <<< 16)
        Marshal.WriteInt32(newPtr, newHeader)
        Marshal.WriteInt32(newPtr + 4n, companion)
        for i = 0 to oldLen - 1 do
            let value = Marshal.ReadInt32(arrPtr + nativeint (8 + i * 4))
            Marshal.WriteInt32(newPtr + nativeint (8 + i * 4), value)
        Marshal.WriteInt32(newPtr + nativeint (8 + oldLen * 4), int32 valueBits)
        Marshal.WriteInt32(arrPtr, 7)
        let newOffset = int32 (int64 newPtr - int64 (heap.FromSpaceBase()))
        Marshal.WriteInt32(arrPtr + 4n, newOffset)
        if tracePush then
            eprintfn "[bre-push-move] arr=%d oldPtr=0x%X newPtr=0x%X newOff=%d cap=%d"
                arrBits arrPtr newPtr newOffset newCap
    else
        Marshal.WriteInt32(writePos, int32 valueBits)
        Marshal.WriteInt32(arrPtr, (oldHeader &&& 0xFFFF) ||| (newLen <<< 16))
        heap.SyncWithJitAllocPtr(alignedEnd)
        if tracePush then
            eprintfn "[bre-push-inplace] arr=%d ptr=0x%X end=0x%X" arrBits arrPtr alignedEnd

    syncAllocPtrToContext ()
    int64 (mkSmi newLen)

let arrayPopValue (arrBits: int64) =
    syncHeapFromContext ()
    let arrPtr = objectPtrFromVal arrBits |> resolveForwardedPtr
    let headerTag = int64 (Marshal.ReadInt32(arrPtr)) &&& 0xFFL
    if headerTag <> int64 HeapTag.Array then
        invalidArg "arrBits" "arrayPopValue requires an array value"
    let oldHeader = Marshal.ReadInt32(arrPtr)
    let oldLen = (oldHeader >>> 16) &&& 0xFFFF
    if oldLen <= 0 then
        int64 jsUndefined
    else
        let lastIndex = oldLen - 1
        let valueBits = int64 (Marshal.ReadInt32(arrPtr + nativeint (8 + lastIndex * 4)))
        Marshal.WriteInt32(arrPtr, (oldHeader &&& 0xFFFF) ||| (lastIndex <<< 16))
        syncAllocPtrToContext ()
        valueBits

let arrayShiftValue (arrBits: int64) =
    syncHeapFromContext ()
    let arrPtr = objectPtrFromVal arrBits |> resolveForwardedPtr
    let headerTag = int64 (Marshal.ReadInt32(arrPtr)) &&& 0xFFL
    if headerTag <> int64 HeapTag.Array then
        invalidArg "arrBits" "arrayShiftValue requires an array value"
    let oldHeader = Marshal.ReadInt32(arrPtr)
    let oldLen = (oldHeader >>> 16) &&& 0xFFFF
    if oldLen <= 0 then
        int64 jsUndefined
    else
        let firstBits = int64 (Marshal.ReadInt32(arrPtr + 8n))
        for i = 0 to oldLen - 2 do
            let nextValue = Marshal.ReadInt32(arrPtr + nativeint (12 + i * 4))
            Marshal.WriteInt32(arrPtr + nativeint (8 + i * 4), nextValue)
        Marshal.WriteInt32(arrPtr, (oldHeader &&& 0xFFFF) ||| ((oldLen - 1) <<< 16))
        syncAllocPtrToContext ()
        firstBits

let arrayUnshiftValue (arrBits: int64) (valueBits: int64) =
    // Reuse push growth/forwarding logic, then shift existing elements in-place.
    let newLenBits = arrayPushValue arrBits (int64 jsUndefined)
    syncHeapFromContext ()
    let arrPtr = objectPtrFromVal arrBits |> resolveForwardedPtr
    let oldHeader = Marshal.ReadInt32(arrPtr)
    let newLen = (oldHeader >>> 16) &&& 0xFFFF
    for i = newLen - 1 downto 1 do
        let prevValue = Marshal.ReadInt32(arrPtr + nativeint (8 + (i - 1) * 4))
        Marshal.WriteInt32(arrPtr + nativeint (8 + i * 4), prevValue)
    Marshal.WriteInt32(arrPtr + 8n, int32 valueBits)
    syncAllocPtrToContext ()
    newLenBits

let private tryGetRegexState (regexBits: int64) =
    try
        let liveBits = Js.Runtime.NetRuntime.normalizeForwardedHeapValue regexBits
        let raw = int32 liveBits
        if not (Js.Value.Tagged.isHeap raw) then
            None
        else
            let ptr = objectPtrFromVal liveBits |> resolveForwardedPtr
            let heapTag = int64 (Marshal.ReadByte ptr)
            if heapTag <> int64 HeapTag.RegExp then
                None
            else
                let flags = int (Marshal.ReadByte(ptr + 1n))
                let sourceBits = int64 (Marshal.ReadInt32(ptr + 12n))
                let sourceVal = JsValue.FromBits(int32 sourceBits)
                let source = Js.Runtime.NetRuntime.valueToString sourceVal
                if System.Environment.GetEnvironmentVariable("JS_TRACE_REGEX_STATE") = "1" then
                    eprintfn "[regex-state] bits=%d live=%d ptr=%d tag=%d flags=%d sourceBits=%d source=%s"
                        regexBits
                        liveBits
                        (int64 ptr - int64 Js.Value.Tagged.heapBase)
                        heapTag
                        flags
                        sourceBits
                        source
                Some(ptr, source, flags)
    with _ ->
        None

let private regexOptionsOfFlags (flags: int) =
    let mutable options = RegexOptions.ECMAScript
    if (flags &&& 2) <> 0 then options <- options ||| RegexOptions.IgnoreCase
    if (flags &&& 4) <> 0 then options <- options ||| RegexOptions.Multiline
    if (flags &&& 8) <> 0 then options <- options ||| RegexOptions.Singleline
    options

let private regexFlagsToString (flags: int) =
    let sb = System.Text.StringBuilder()
    if (flags &&& 1) <> 0 then sb.Append('g') |> ignore
    if (flags &&& 2) <> 0 then sb.Append('i') |> ignore
    if (flags &&& 4) <> 0 then sb.Append('m') |> ignore
    if (flags &&& 8) <> 0 then sb.Append('s') |> ignore
    sb.ToString()

let private createRegexWithOptions (source: string) (options: RegexOptions) =
    try
        Regex(source, options)
    with
    | :? RegexParseException ->
        // Temporary bring-up hardening:
        // malformed patterns can surface from partially-converged RegExp state
        // during YouTube bootstrap. Never tear down the process on parser
        // exceptions; fall back to literal matching behavior.
        try
            Regex(Regex.Escape(source), options)
        with _ ->
            Regex("(?:)", options)
    | _ ->
        Regex("(?:)", options)

let private createRegexForFlags (source: string) (flags: int) =
    createRegexWithOptions source (regexOptionsOfFlags flags)

let private regexFlagsText (flags: int) =
    let sb = System.Text.StringBuilder()
    if (flags &&& 1) <> 0 then sb.Append('g') |> ignore
    if (flags &&& 2) <> 0 then sb.Append('i') |> ignore
    if (flags &&& 4) <> 0 then sb.Append('m') |> ignore
    if (flags &&& 8) <> 0 then sb.Append('s') |> ignore
    sb.ToString()

let private buildRegexMatchArray (input: string) (m: Match) =
    let items =
        Array.init m.Groups.Count (fun i ->
            let g = m.Groups.[i]
            if g.Success then stringValue g.Value else int64 jsUndefined)
    let resultBits = arrayValue items
    defineProperty resultBits { Name = "index"; Value = int64 (mkSmi m.Index); Flags = PropertyFlags.data }
    defineProperty resultBits { Name = "input"; Value = stringValue input; Flags = PropertyFlags.data }
    resultBits

let invokeMethod (jit: Js.Asm.Jit.JitCompiler) (fnBits: int64) (thisBits: int64) (args: int64 array) =
    let argsArrayBits = arrayValue args
    Compile.invokeFnApplyManaged jit fnBits thisBits argsArrayBits

let getRuntimeInternalSymbol (jit: Js.Asm.Jit.JitCompiler) (name: string) : int64 =
    let symbolCtorBits = NetRuntime.getGlobalProperty "Symbol" |> NetRuntime.normalizeForwardedHeapValue
    let symbolCtorVal = JsValue.FromBits(int32 symbolCtorBits)
    if symbolCtorVal.IsFunction then
        let symbolForBits =
            NetRuntime.getNamedProperty symbolCtorBits "for"
            |> NetRuntime.normalizeForwardedHeapValue
        let symbolForVal = JsValue.FromBits(int32 symbolForBits)
        if symbolForVal.IsFunction then
            invokeMethod jit symbolForBits symbolCtorBits [| stringValue ("browser.rt." + name) |]
            |> NetRuntime.normalizeForwardedHeapValue
        else
            invokeMethod jit symbolCtorBits (int64 jsUndefined) [| stringValue ("browser.rt." + name) |]
            |> NetRuntime.normalizeForwardedHeapValue
    else
        int64 jsUndefined

type JsArgs(values: int64 array) =
    member _.Length = values.Length
    member _.Item
        with get (index: int) = values.[index]
    member _.Values = values
    member _.TryGet(index: int) =
        if index < 0 || index >= values.Length then None else Some values.[index]
    member _.Value(index: int) =
        if index < 0 || index >= values.Length then JsVal.Undefined
        else JsVal.FromBits values.[index]
    member _.TryGetString(index: int) =
        if index < 0 || index >= values.Length then
            None
        else
            let v = JsValue.FromBits(int32 values.[index])
            if v.IsString then Some (Js.Runtime.NetRuntime.valueToString v)
            else None
    member this.String(index: int) = this.TryGetString(index)
    member _.TryGetInt(index: int) =
        if index < 0 || index >= values.Length then
            None
        else
            let v = JsValue.FromBits(int32 values.[index])
            if v.IsInt32 then Some (v.ToInt32())
            elif v.IsSmi then Some (v.ToSmi())
            else None
    member this.Int(index: int) = this.TryGetInt(index)
    static member FromArray(values: int64 array) = JsArgs values

type JsArrayHandle(jit: Js.Asm.Jit.JitCompiler, bits: int64) =
    member _.Bits = bits
    member _.Push(valueBits: int64) =
        JsVal.FromBits (arrayPushValue bits valueBits)
    member this.Push(value: JsVal) = this.Push(value.Bits)
    member _.Pop() =
        JsVal.FromBits (arrayPopValue bits)
    member _.Shift() =
        JsVal.FromBits (arrayShiftValue bits)
    member _.Unshift(valueBits: int64) =
        JsVal.FromBits (arrayUnshiftValue bits valueBits)
    member this.Unshift(value: JsVal) = this.Unshift(value.Bits)
    member _.Length =
        let lenBits = Compile.invokeArrLenManaged jit bits
        let lenVal = JsValue.FromBits(int32 lenBits)
        if lenVal.IsInt32 then lenVal.ToInt32()
        elif lenVal.IsSmi then lenVal.ToSmi()
        else 0
    member _.Item(index: int) =
        JsVal.FromBits (Compile.invokeArrGetManaged jit bits index)
    member this.Peek() =
        if this.Length > 0 then this.Item(this.Length - 1)
        else JsVal.Undefined
    member this.PushAll(args: JsArgs) =
        let mutable result = JsVal.Int 0
        for valueBits in args.Values do
            result <- this.Push(valueBits)
        result
    member this.UnshiftAll(args: JsArgs) =
        let mutable result = JsVal.Int this.Length
        for i = args.Length - 1 downto 0 do
            result <- this.Unshift(args.[i])
        result

type JsReceiver(jit: Js.Asm.Jit.JitCompiler, bits: int64) =
    member _.Bits = bits
    member _.Value = JsValue.FromBits(int32 bits)
    member _.AsArray() = JsArrayHandle(jit, bits)
    member _.Apply(thisBits: int64, argsArrayBits: int64) =
        Compile.invokeFnApplyManaged jit bits thisBits argsArrayBits
    member _.HasOwnNamedProperty(name: string) = hasOwnNamedProperty bits name
    member this.HasOwn(name: string) = this.HasOwnNamedProperty(name)
    member _.Get(name: string) =
        JsVal.FromBits (Compile.invokeObjGetByNameManaged jit bits (propertyNameValue name))
    member _.Set(name: string, valueBits: int64) =
        Compile.invokeObjSetPropManaged jit bits (propertyNameValue name) valueBits |> ignore
        JsVal.FromBits valueBits
    member this.Set(name: string, value: JsVal) = this.Set(name, value.Bits)

type PrototypeDefiner internal (jit: Js.Asm.Jit.JitCompiler, targetBits: int64) =
    member _.Method(name: string, impl: JsReceiver -> JsArgs -> int64) =
        defineMethodProperty
            jit
            targetBits
            name
            PropertyFlags.method_
            (fun selfBits args ->
                impl (JsReceiver(jit, selfBits)) (JsArgs.FromArray args))
        |> ignore

    member _.MethodV(name: string, impl: JsReceiver -> JsArgs -> JsVal) =
        defineMethodProperty
            jit
            targetBits
            name
            PropertyFlags.method_
            (fun selfBits args ->
                (impl (JsReceiver(jit, selfBits)) (JsArgs.FromArray args)).Bits)
        |> ignore

    member _.CallMethod(name: string, ?flags: PropertyFlags) =
        defineMethodProperty
            jit
            targetBits
            name
            (defaultArg flags PropertyFlags.method_)
            (fun fnBits args ->
                let thisArg =
                    if args.Length > 0 then args.[0]
                    else int64 Js.Value.Tagged.jsUndefined
                let callArgs =
                    if args.Length <= 1 then [||]
                    else args.[1..]
                invokeMethod jit fnBits thisArg callArgs)
        |> ignore

    member _.SourceMethod(name: string, source: string, ?flags: PropertyFlags) =
        defineMethodPropertyFromSource
            jit
            targetBits
            name
            (defaultArg flags PropertyFlags.method_)
            source
        |> ignore

    member _.JsMethodCode(name: string, codeFactory: Js.Asm.Jit.JitCompiler -> int64, ?flags: PropertyFlags) =
        let codeAddr = codeFactory jit
        defineJsMethodPropertyCode
            targetBits
            name
            (defaultArg flags PropertyFlags.method_)
            codeAddr
        |> ignore

    member this.ObjectMethod(name: string, impl: JsReceiver -> JsArgs -> JsVal) =
        this.MethodV(name, impl)

    member this.ArrayMethod(name: string, impl: JsArrayHandle -> JsArgs -> JsVal) =
        this.MethodV(name, fun this args -> impl (this.AsArray()) args)

    member _.NativeMethod0(name: string, builtinAddr: int64, ?flags: PropertyFlags) =
        defineNativeMethodProperty0
            jit
            targetBits
            name
            (defaultArg flags PropertyFlags.method_)
            builtinAddr
        |> ignore

    member _.NativeMethod1(name: string, builtinAddr: int64, ?flags: PropertyFlags) =
        defineNativeMethodProperty1
            jit
            targetBits
            name
            (defaultArg flags PropertyFlags.method_)
            builtinAddr
        |> ignore

    member _.NativeMethod2(name: string, builtinAddr: int64, ?flags: PropertyFlags) =
        defineNativeMethodProperty2
            jit
            targetBits
            name
            (defaultArg flags PropertyFlags.method_)
            builtinAddr
        |> ignore

    member this.ArrayNativeMethod0(name: string, builtinAddr: int64, ?flags: PropertyFlags) =
        this.NativeMethod0(name, builtinAddr, ?flags = flags)

    member this.ArrayNativeMethod1(name: string, builtinAddr: int64, ?flags: PropertyFlags) =
        this.NativeMethod1(name, builtinAddr, ?flags = flags)

    member this.ArrayNativeMethod2(name: string, builtinAddr: int64, ?flags: PropertyFlags) =
        this.NativeMethod2(name, builtinAddr, ?flags = flags)

    member this.NativeBuiltinMethod(methodSpec: NativeBuiltinMethodSpec, ?flags: PropertyFlags) =
        let flags = defaultArg flags PropertyFlags.method_
        match methodSpec with
        | NativeBuiltin0(name, builtinName) -> this.NativeBuiltinMethod0(name, builtinName, flags)
        | NativeBuiltin1(name, builtinName) -> this.NativeBuiltinMethod1(name, builtinName, flags)
        | NativeBuiltin2(name, builtinName) -> this.NativeBuiltinMethod2(name, builtinName, flags)

    member _.NativeBuiltinMethod0(name: string, builtinName: string, ?flags: PropertyFlags) =
        defineNativeBuiltinMethodProperty0
            jit
            targetBits
            name
            (defaultArg flags PropertyFlags.method_)
            builtinName
        |> ignore

    member _.NativeBuiltinMethod1(name: string, builtinName: string, ?flags: PropertyFlags) =
        defineNativeBuiltinMethodProperty1
            jit
            targetBits
            name
            (defaultArg flags PropertyFlags.method_)
            builtinName
        |> ignore

    member _.NativeBuiltinMethod2(name: string, builtinName: string, ?flags: PropertyFlags) =
        defineNativeBuiltinMethodProperty2
            jit
            targetBits
            name
            (defaultArg flags PropertyFlags.method_)
            builtinName
        |> ignore

    member _.NativeBuiltinMethod3(name: string, builtinName: string, ?flags: PropertyFlags) =
        defineNativeBuiltinMethodProperty3
            jit
            targetBits
            name
            (defaultArg flags PropertyFlags.method_)
            builtinName
        |> ignore

    member _.NativeBuiltinFoldMethod1(name: string, builtinName: string, ?flags: PropertyFlags) =
        defineNativeBuiltinFoldMethodProperty1
            jit
            targetBits
            name
            (defaultArg flags PropertyFlags.method_)
            builtinName
        |> ignore

    member this.ArrayNativeBuiltinMethod0(name: string, builtinName: string, ?flags: PropertyFlags) =
        this.NativeBuiltinMethod0(name, builtinName, ?flags = flags)

    member this.ArrayNativeBuiltinMethod1(name: string, builtinName: string, ?flags: PropertyFlags) =
        this.NativeBuiltinMethod1(name, builtinName, ?flags = flags)

    member this.ArrayNativeBuiltinMethod2(name: string, builtinName: string, ?flags: PropertyFlags) =
        this.NativeBuiltinMethod2(name, builtinName, ?flags = flags)

    member this.ArrayNativeBuiltinMethod3(name: string, builtinName: string, ?flags: PropertyFlags) =
        this.NativeBuiltinMethod3(name, builtinName, ?flags = flags)

    member this.ArrayNativeBuiltinMethod(methodSpec: NativeBuiltinMethodSpec, ?flags: PropertyFlags) =
        this.NativeBuiltinMethod(methodSpec, ?flags = flags)

    member this.NativeBuiltinMethods(methods: NativeBuiltinMethodSpec list, ?flags: PropertyFlags) =
        let flags = defaultArg flags PropertyFlags.method_
        for methodSpec in methods do
            this.NativeBuiltinMethod(methodSpec, flags)

    member this.NativeBuiltinMethods0(methods: (string * string) list, ?flags: PropertyFlags) =
        let flags = defaultArg flags PropertyFlags.method_
        for (name, builtinName) in methods do
            this.NativeBuiltinMethod0(name, builtinName, flags)

    member this.NativeBuiltinMethods1(methods: (string * string) list, ?flags: PropertyFlags) =
        let flags = defaultArg flags PropertyFlags.method_
        for (name, builtinName) in methods do
            this.NativeBuiltinMethod1(name, builtinName, flags)

    member this.ArrayNativeBuiltinMethods0(methods: (string * string) list, ?flags: PropertyFlags) =
        this.NativeBuiltinMethods0(methods, ?flags = flags)

    member this.ArrayNativeBuiltinMethods1(methods: (string * string) list, ?flags: PropertyFlags) =
        this.NativeBuiltinMethods1(methods, ?flags = flags)

    member this.ArrayNativeBuiltinMethods(methods: NativeBuiltinMethodSpec list, ?flags: PropertyFlags) =
        this.NativeBuiltinMethods(methods, ?flags = flags)

    member _.QuotedMethod0(name: string, quotation: Expr<Val -> int64>, ?flags: PropertyFlags) =
        defineQuotedMethodProperty0
            jit
            targetBits
            name
            (defaultArg flags PropertyFlags.method_)
            quotation
        |> ignore

    member _.QuotedMethod1(name: string, quotation: Expr<Val -> Val -> int64>, ?flags: PropertyFlags) =
        defineQuotedMethodProperty1
            jit
            targetBits
            name
            (defaultArg flags PropertyFlags.method_)
            quotation
        |> ignore

    member _.QuotedMethod2(name: string, quotation: Expr<Val -> Val -> Val -> int64>, ?flags: PropertyFlags) =
        defineQuotedMethodProperty2
            jit
            targetBits
            name
            (defaultArg flags PropertyFlags.method_)
            quotation
        |> ignore

    member this.ArrayQuotedMethod0(name: string, quotation: Expr<Val -> int64>, ?flags: PropertyFlags) =
        this.QuotedMethod0(name, quotation, ?flags = flags)

    member this.ArrayQuotedMethod1(name: string, quotation: Expr<Val -> Val -> int64>, ?flags: PropertyFlags) =
        this.QuotedMethod1(name, quotation, ?flags = flags)

    member this.ArrayQuotedMethod2(name: string, quotation: Expr<Val -> Val -> Val -> int64>, ?flags: PropertyFlags) =
        this.QuotedMethod2(name, quotation, ?flags = flags)

    member this.QuotedMethod(methodSpec: QuotedMethodSpec, ?flags: PropertyFlags) =
        let flags = defaultArg flags PropertyFlags.method_
        match methodSpec with
        | Quoted0(name, quotation) -> this.QuotedMethod0(name, quotation, flags)
        | Quoted1(name, quotation) -> this.QuotedMethod1(name, quotation, flags)
        | Quoted2(name, quotation) -> this.QuotedMethod2(name, quotation, flags)

    member this.ArrayQuotedMethod(methodSpec: QuotedMethodSpec, ?flags: PropertyFlags) =
        this.QuotedMethod(methodSpec, ?flags = flags)

    member this.Native(name: string, body: NativeMethodBody, ?flags: PropertyFlags) =
        let flags = defaultArg flags PropertyFlags.method_
        match body with
        | Builtin0 builtinName -> this.NativeBuiltinMethod0(name, builtinName, flags)
        | Builtin1 builtinName -> this.NativeBuiltinMethod1(name, builtinName, flags)
        | Builtin2 builtinName -> this.NativeBuiltinMethod2(name, builtinName, flags)
        | Quote0 quotation -> this.QuotedMethod0(name, quotation, flags)
        | Quote1 quotation -> this.QuotedMethod1(name, quotation, flags)
        | Quote2 quotation -> this.QuotedMethod2(name, quotation, flags)

    member this.ArrayNative(name: string, body: NativeMethodBody, ?flags: PropertyFlags) =
        this.Native(name, body, ?flags = flags)

    member this.NativeGroup(methods: (string * NativeMethodBody) list, ?flags: PropertyFlags) =
        let flags = defaultArg flags PropertyFlags.method_
        for (name, body) in methods do
            this.Native(name, body, flags)

    member this.ArrayNativeGroup(methods: (string * NativeMethodBody) list, ?flags: PropertyFlags) =
        this.NativeGroup(methods, ?flags = flags)

    member this.QuotedMethods(methods: QuotedMethodSpec list, ?flags: PropertyFlags) =
        let flags = defaultArg flags PropertyFlags.method_
        for methodSpec in methods do
            this.QuotedMethod(methodSpec, flags)

    member this.QuotedMethods0(methods: (string * Expr<Val -> int64>) list, ?flags: PropertyFlags) =
        let flags = defaultArg flags PropertyFlags.method_
        for (name, quotation) in methods do
            this.QuotedMethod0(name, quotation, flags)

    member this.QuotedMethods1(methods: (string * Expr<Val -> Val -> int64>) list, ?flags: PropertyFlags) =
        let flags = defaultArg flags PropertyFlags.method_
        for (name, quotation) in methods do
            this.QuotedMethod1(name, quotation, flags)

    member this.ArrayQuotedMethods0(methods: (string * Expr<Val -> int64>) list, ?flags: PropertyFlags) =
        this.QuotedMethods0(methods, ?flags = flags)

    member this.ArrayQuotedMethods1(methods: (string * Expr<Val -> Val -> int64>) list, ?flags: PropertyFlags) =
        this.QuotedMethods1(methods, ?flags = flags)

    member this.ArrayQuotedMethods(methods: QuotedMethodSpec list, ?flags: PropertyFlags) =
        this.QuotedMethods(methods, ?flags = flags)

    member _.Data(name: string, valueBits: int64, ?flags: PropertyFlags) =
        defineProperty targetBits {
            Name = name
            Value = valueBits
            Flags = defaultArg flags PropertyFlags.data
        }

type PrototypeDirective = PrototypeDefiner -> unit

type PrototypeTarget =
    | ObjectPrototype
    | ArrayPrototype
    | FunctionPrototype
    | GlobalBinding of string

let private registeredPrototypes = Collections.Generic.Dictionary<PrototypeTarget, ResizeArray<PrototypeDirective>>()

let private resolvePrototypeTarget = function
    | ObjectPrototype -> readCtx64 (int ContextOffsets.ObjectProtoAddr)
    | ArrayPrototype -> readCtx64 (int ContextOffsets.ArrayProtoAddr)
    | FunctionPrototype -> readCtx64 (int ContextOffsets.FunctionProtoAddr)
    | GlobalBinding name ->
        let live = NetRuntime.getGlobalProperty name
        if live <> int64 Js.Value.Tagged.jsUndefined && live <> 0L then live
        else
            match NetRuntime.tryGetGlobal name with
            | Some bits -> bits
            | None -> live

type PrototypeDslBuilder() =
    member _.Yield(()) : PrototypeDirective list = []
    member _.Zero() : PrototypeDirective list = []
    member _.Delay(f: unit -> PrototypeDirective list) = f()
    member _.Combine(a: PrototypeDirective list, b: PrototypeDirective list) = a @ b
    member _.Run(directives: PrototypeDirective list) : PrototypeDirective =
        fun definer ->
            for directive in directives do
                directive definer

    [<CustomOperation("method_")>]
    member _.Method(directives: PrototypeDirective list, name: string, body: NativeMethodBody) =
        directives @ [ fun (definer: PrototypeDefiner) -> definer.Native(name, body) ]

    [<CustomOperation("data")>]
    member _.Data(directives: PrototypeDirective list, name: string, valueBits: int64) =
        directives @ [ fun (definer: PrototypeDefiner) -> definer.Data(name, valueBits) ]

let prototype = PrototypeDslBuilder()

let definePrototypeOn
    (jit: Js.Asm.Jit.JitCompiler)
    (targetBits: int64)
    (build: PrototypeDefiner -> unit)
    =
    let definer = PrototypeDefiner(jit, targetBits)
    build definer
    targetBits

let definePrototype
    (target: PrototypeTarget)
    (build: PrototypeDirective)
    =
    match registeredPrototypes.TryGetValue target with
    | true, directives -> directives.Add build
    | _ ->
        let directives = ResizeArray()
        directives.Add build
        registeredPrototypes.[target] <- directives

let installRegisteredPrototypes (jit: Js.Asm.Jit.JitCompiler) =
    for KeyValue(target, directives) in registeredPrototypes do
        let targetBits = resolvePrototypeTarget target
        let targetVal = JsValue.FromBits(int32 targetBits)
        if not targetVal.IsUndefined && targetBits <> 0L then
            for directive in directives do
                definePrototypeOn jit targetBits directive |> ignore

let private defineConstructorValueFromSource (jit: Js.Asm.Jit.JitCompiler) (source: string) =
    let ctorBits = defineMethodValueFromSource jit source
    let objectProtoBits =
        match NetRuntime.tryGetGlobal "__ObjectProto" with
        | Some bits when bits <> 0L && bits <> int64 jsUndefined -> bits
        | _ -> readCtx64 (int ContextOffsets.ObjectProtoAddr)
    let protoBits =
        defineObjectRaw {
            DebugName = Some "SharedSourceConstructor.prototype"
            Prototype = Some objectProtoBits
            SlotCapacity = Some 8
            Properties = []
        }
    // Shared-runtime constructor semantics:
    // source-defined constructors need the same linked `.prototype` surface as
    // managed/native constructors. Without this, inheritance helpers like
    // `Child.prototype = Object.create(Parent.prototype)` see `undefined` for
    // many source/runtime constructors on the baseline path.
    linkConstructorAndPrototype ctorBits protoBits
    ctorBits

let installSymbolRuntime (jit: Js.Asm.Jit.JitCompiler) =
    let functionProto = NetRuntime.tryGetGlobal "__FunctionProto" |> Option.defaultValue 0L
    let symbolProto =
        defineMethodValueFromSource jit
            "({ toString: function() { var d = this.description; if (d === undefined) return 'Symbol()'; return 'Symbol(' + d + ')'; }, valueOf: function() { return this; } })"
    publishGlobal "__SymbolProto" symbolProto
    let symbolRegistry = defineMethodValueFromSource jit "({})"
    publishGlobal "__SymbolRegistry" symbolRegistry
    let createSymbolBits (descriptionBits: int64) =
        syncHeapFromContext ()
        let heap = Heap.get()
        let ptr = heap.AllocRaw(512)
        Marshal.WriteInt32(ptr, int32 (5L ||| (0x42L <<< 8) ||| (126L <<< 16)))
        Marshal.WriteInt32(ptr + 4n, int32 (Js.Object.Shape.registry.ProtoBaseShape.Id))
        let mutable zi = 8n
        while zi < 512n do
            Marshal.WriteInt64(ptr + zi, 0L)
            zi <- zi + 8n
        Marshal.WriteInt32(ptr + 8n, int32 symbolProto)
        let bits = int64 (int64 ptr - int64 Js.Value.Tagged.heapBase)
        syncAllocPtrToContext ()
        let symKey = stringValue (sprintf "@@s%d" bits)
        Js.Runtime.NetRuntime.setHiddenSymbolKey bits symKey
        if descriptionBits <> int64 jsUndefined then
            let descValue = JsValue.FromBits(int32 descriptionBits)
            let descBits =
                if descValue.IsString then descriptionBits
                else stringValue (Js.Runtime.NetRuntime.valueToString descValue)
            defineProperty bits { Name = "description"; Value = descBits; Flags = PropertyFlags.frozen }
        bits
    let symbolCtorHandler (frame: nativeint) =
        let descriptionBits = Compile.MethodFrame.arg frame 0
        createSymbolBits descriptionBits
    let symbolCtorCode = Compile.registerJsCallTrampoline jit "bc_symbol_ctor" symbolCtorHandler
    let symbolCtor = int64 (BridgeClass.createFunction symbolCtorCode)
    ignore (ensureWritableTargetPtr symbolCtor)
    if functionProto <> 0L && functionProto <> int64 jsUndefined then
        setPrototypeBits symbolCtor functionProto
    linkConstructorAndPrototype symbolCtor symbolProto
    let symbolIterator = createSymbolBits (stringValue "Symbol.iterator")
    let symbolToPrimitive = createSymbolBits (stringValue "Symbol.toPrimitive")
    let symbolToStringTag = createSymbolBits (stringValue "Symbol.toStringTag")
    let symbolHasInstance = createSymbolBits (stringValue "Symbol.hasInstance")
    Js.Runtime.NetRuntime.setHiddenSymbolKey symbolIterator (stringValue "@@1")
    Js.Runtime.NetRuntime.setHiddenSymbolKey symbolToPrimitive (stringValue "@@2")
    Js.Runtime.NetRuntime.setHiddenSymbolKey symbolToStringTag (stringValue "@@3")
    Js.Runtime.NetRuntime.setHiddenSymbolKey symbolHasInstance (stringValue "@@4")
    publishGlobal "__SymbolIterator" symbolIterator
    publishGlobal "__SymbolToPrimitive" symbolToPrimitive
    publishGlobal "__SymbolToStringTag" symbolToStringTag
    publishGlobal "__SymbolHasInstance" symbolHasInstance
    defineProperty symbolCtor { Name = "iterator"; Value = symbolIterator; Flags = PropertyFlags.frozen }
    defineProperty symbolCtor { Name = "toPrimitive"; Value = symbolToPrimitive; Flags = PropertyFlags.frozen }
    defineProperty symbolCtor { Name = "toStringTag"; Value = symbolToStringTag; Flags = PropertyFlags.frozen }
    defineProperty symbolCtor { Name = "hasInstance"; Value = symbolHasInstance; Flags = PropertyFlags.frozen }
    let symbolForHandler (frame: nativeint) =
        let keyBits = Compile.MethodFrame.arg frame 0
        let keyStr =
            let keyVal = JsValue.FromBits(int32 keyBits)
            if keyVal.IsString then Js.Runtime.NetRuntime.valueToString keyVal
            elif keyVal.IsUndefined then "undefined"
            else Js.Runtime.NetRuntime.valueToString keyVal
        let existing = Js.Runtime.NetRuntime.getNamedProperty symbolRegistry keyStr
        if existing <> int64 jsUndefined then
            existing
        else
            let symBits = createSymbolBits (stringValue keyStr)
            Js.Runtime.NetRuntime.setNamedProperty symbolRegistry keyStr symBits
            symBits
    let symbolForCode = Compile.registerJsCallTrampoline jit "bc_symbol_for" symbolForHandler
    defineProperty symbolCtor { Name = "for"; Value = int64 (BridgeClass.createFunction symbolForCode); Flags = PropertyFlags.method_ }
    let symbolKeyForHandler (frame: nativeint) =
        let symBits = Compile.MethodFrame.arg frame 0
        let mutable found = int64 jsUndefined
        let keys = Js.Runtime.NetRuntime.enumerateEnumerableKeys symbolRegistry
        let mutable i = 0
        while i < keys.Length && found = int64 jsUndefined do
            let keyBits = keys.[i]
            let keyStr = Js.Runtime.NetRuntime.valueToString (JsValue.FromBits(int32 keyBits))
            let valueBits = Js.Runtime.NetRuntime.getNamedProperty symbolRegistry keyStr
            if valueBits = symBits then
                found <- keyBits
            i <- i + 1
        found
    let symbolKeyForCode = Compile.registerJsCallTrampoline jit "bc_symbol_keyFor" symbolKeyForHandler
    defineProperty symbolCtor { Name = "keyFor"; Value = int64 (BridgeClass.createFunction symbolKeyForCode); Flags = PropertyFlags.method_ }
    publishGlobal "__SymbolCtor" symbolCtor
    publishGlobal "Symbol" symbolCtor
    symbolCtor

let bootstrapCoreRuntime (jit: Js.Asm.Jit.JitCompiler) =
    let objectProto =
        definePrototypeRaw {
            DebugName = Some "Object.prototype"
            Prototype = None
            SlotCapacity = Some 64
            Properties = []
        }
    publishContext ContextOffsets.ObjectProtoAddr objectProto
    publishGlobal "__ObjectProto" objectProto

    let functionProto =
        definePrototypeRaw {
            DebugName = Some "Function.prototype"
            Prototype = Some objectProto
            SlotCapacity = Some 64
            Properties = []
        }
    publishContext ContextOffsets.FunctionProtoAddr functionProto
    publishGlobal "__FunctionProto" functionProto

    let arrayProto =
        definePrototypeRaw {
            DebugName = Some "Array.prototype"
            Prototype = Some objectProto
            SlotCapacity = Some 64
            Properties = []
        }
    publishContext ContextOffsets.ArrayProtoAddr arrayProto
    publishGlobal "__ArrayProto" arrayProto

    let stringProto =
        definePrototypeRaw {
            DebugName = Some "String.prototype"
            Prototype = Some objectProto
            SlotCapacity = Some 64
            Properties = []
        }
    publishContext ContextOffsets.StringProtoAddr stringProto
    publishGlobal "__StringProto" stringProto

    let numberProto =
        definePrototypeRaw {
            DebugName = Some "Number.prototype"
            Prototype = Some objectProto
            SlotCapacity = Some 32
            Properties = []
        }
    publishContext ContextOffsets.NumberProtoAddr numberProto
    publishGlobal "__NumberProto" numberProto

    let booleanProto =
        definePrototypeRaw {
            DebugName = Some "Boolean.prototype"
            Prototype = Some objectProto
            SlotCapacity = Some 32
            Properties = []
        }
    publishContext ContextOffsets.BooleanProtoAddr booleanProto
    publishGlobal "__BooleanProto" booleanProto

    let regexpProto =
        definePrototypeRaw {
            DebugName = Some "RegExp.prototype"
            Prototype = Some objectProto
            SlotCapacity = Some 32
            Properties = []
        }
    publishContext ContextOffsets.RegExpProtoAddr regexpProto
    publishGlobal "__RegExpProto" regexpProto

    let dateProto =
        definePrototypeRaw {
            DebugName = Some "Date.prototype"
            Prototype = Some objectProto
            SlotCapacity = Some 48
            Properties = []
        }
    publishGlobal "__DateProto" dateProto

    let objectCtor =
        defineConstructorValueFromSource jit "(function Object(value) { if (value === undefined || value === null) return {}; return value; })"
    setPrototypeBits objectCtor functionProto
    linkConstructorAndPrototype objectCtor objectProto
    // Temporary baseline/runtime-exec bring-up path:
    // keep Object static enumeration in managed runtime glue while the
    // optimizing-path enum lowering converges on shared key semantics.
    let objectKeysFn =
        defineMethodProperty jit objectCtor "keys" PropertyFlags.method_ (fun _this args ->
            let objBits = if args.Length > 0 then args[0] else int64 jsUndefined
            let keys =
                Js.Runtime.NetRuntime.enumerateEnumerableKeys objBits
                |> Array.map Js.Runtime.NetRuntime.normalizeForwardedHeapValue
            arrayValue keys)
    let objectValuesFn =
        defineMethodProperty jit objectCtor "values" PropertyFlags.method_ (fun _this args ->
            let objBits = if args.Length > 0 then args[0] else int64 jsUndefined
            let keys = Js.Runtime.NetRuntime.enumerateEnumerableKeys objBits
            let values =
                keys
                |> Array.map (fun keyBits ->
                    let keyNameBits = propertyKeyToInternalNameBits keyBits
                    let keyName = Js.Runtime.NetRuntime.valueToString (JsValue.FromBits(int32 keyNameBits))
                    Js.Runtime.NetRuntime.getNamedProperty objBits keyName)
            arrayValue values)
    let objectEntriesFn =
        defineMethodProperty jit objectCtor "entries" PropertyFlags.method_ (fun _this args ->
            let objBits = if args.Length > 0 then args[0] else int64 jsUndefined
            let keys = Js.Runtime.NetRuntime.enumerateEnumerableKeys objBits
            objectEntryPairsArray objBits keys (fun liveObjBits keyBits ->
                let keyNameBits = propertyKeyToInternalNameBits keyBits
                let keyName = Js.Runtime.NetRuntime.valueToString (JsValue.FromBits(int32 keyNameBits))
                Js.Runtime.NetRuntime.getNamedProperty liveObjBits keyName))
    let objectGetOwnPropertyNamesFn =
        defineMethodPropertyFromSource jit objectCtor "getOwnPropertyNames" PropertyFlags.method_
            "(function(obj) { if (obj === null || obj === undefined) throw new TypeError('Cannot convert undefined or null to object'); return Object.keys(obj); })"
    let objectSetPrototypeOfFn =
        defineObjectSetPrototypeOfMethod jit objectCtor
    let objectCreateFn =
        defineObjectCreateMethod jit objectCtor
    if System.Environment.GetEnvironmentVariable("JS_TRACE_OBJECT_BOOTSTRAP") = "1" then
        let rawPtr = objectPtrFromVal objectCtor |> resolveForwardedHeapPtr
        let companionRaw = Marshal.ReadInt32(rawPtr + 8n)
        let keysBits = Js.Runtime.NetRuntime.getNamedProperty objectCtor "keys"
        let valuesBits = Js.Runtime.NetRuntime.getNamedProperty objectCtor "values"
        let entriesBits = Js.Runtime.NetRuntime.getNamedProperty objectCtor "entries"
        eprintfn "[object-bootstrap] ctor=%d companionRaw=%d keys=%d values=%d entries=%d"
            objectCtor companionRaw keysBits valuesBits entriesBits
    publishGlobal "__ObjectKeysFn" objectKeysFn
    publishGlobal "__ObjectValuesFn" objectValuesFn
    publishGlobal "__ObjectEntriesFn" objectEntriesFn
    publishGlobal "__ObjectGetOwnPropertyNamesFn" objectGetOwnPropertyNamesFn
    publishGlobal "__ObjectSetPrototypeOfFn" objectSetPrototypeOfFn
    publishGlobal "__ObjectCreateFn" objectCreateFn
    publishGlobal "__ObjectCtor" objectCtor
    publishGlobal "Object" objectCtor
    let getPrototypeOfDirectBits =
        defineMethodValue jit "__getPrototypeOfDirect" (fun _this args ->
            let objBits = if args.Length > 0 then args[0] else int64 jsUndefined
            if objBits = int64 jsUndefined || objBits = int64 jsNull || objBits = 0L then
                int64 jsNull
            else
                let shadowBits =
                    Js.Runtime.NetRuntime.tryGetHiddenSlot objBits Js.Runtime.NetRuntime.HiddenSlot.ProtoShadow
                    |> Js.Runtime.NetRuntime.normalizeForwardedHeapValue
                if shadowBits <> 0L && shadowBits <> int64 jsUndefined && shadowBits <> int64 jsNull then
                    shadowBits
                else
                    tryGetDirectPrototypeBits objBits
                    |> Option.defaultValue (int64 jsNull))
    publishGlobal "__getPrototypeOfDirect" getPrototypeOfDirectBits
    let setPrototypeOfDirectBits =
        defineMethodValue jit "__setPrototypeOfDirect" (fun _this args ->
            let objBits = if args.Length > 0 then args[0] else int64 jsUndefined
            let protoBits = if args.Length > 1 then args[1] else int64 jsUndefined
            if objBits <> int64 jsUndefined && objBits <> int64 jsNull && objBits <> 0L then
                let currentProtoBits =
                    let shadowBits =
                        Js.Runtime.NetRuntime.tryGetHiddenSlot objBits Js.Runtime.NetRuntime.HiddenSlot.ProtoShadow
                        |> Js.Runtime.NetRuntime.normalizeForwardedHeapValue
                    if shadowBits <> 0L && shadowBits <> int64 jsUndefined && shadowBits <> int64 jsNull then
                        shadowBits
                    else
                        tryGetDirectPrototypeBits objBits |> Option.defaultValue (int64 jsNull)
                let hostHandleBits =
                    Js.Runtime.NetRuntime.tryGetHiddenSlot objBits Js.Runtime.NetRuntime.HiddenSlot.HostHandle
                    |> Js.Runtime.NetRuntime.normalizeForwardedHeapValue
                if currentProtoBits <> protoBits then
                    if hostHandleBits <> 0L && hostHandleBits <> int64 jsUndefined && hostHandleBits <> int64 jsNull then
                        Js.Runtime.NetRuntime.setHiddenSlot objBits Js.Runtime.NetRuntime.HiddenSlot.ProtoShadow protoBits
                    else
                        setPrototypeBits objBits protoBits
                let traceTargetBits =
                    match System.Environment.GetEnvironmentVariable("JS_TRACE_SETPROTO_BITS") with
                    | null
                    | "" -> 0L
                    | raw ->
                        match Int64.TryParse(raw) with
                        | true, bits -> bits
                        | _ -> 0L
                if traceTargetBits <> 0L && objBits = traceTargetBits && traceSetProtoCounter < 64 then
                    traceSetProtoCounter <- traceSetProtoCounter + 1
                    let shadowBits =
                        Js.Runtime.NetRuntime.tryGetHiddenSlot objBits Js.Runtime.NetRuntime.HiddenSlot.ProtoShadow
                        |> Js.Runtime.NetRuntime.normalizeForwardedHeapValue
                    let directBits =
                        Js.Runtime.NetRuntime.tryGetDirectPrototypeBits objBits
                        |> Option.defaultValue 0L
                        |> Js.Runtime.NetRuntime.normalizeForwardedHeapValue
                    eprintfn "[setproto-trace] n=%d obj=%d proto=%d current=%d host=%d shadow=%d direct=%d"
                        traceSetProtoCounter objBits protoBits currentProtoBits hostHandleBits shadowBits directBits
            objBits)
    publishGlobal "__setPrototypeOfDirect" setPrototypeOfDirectBits
    let definePropertyDirectBits =
        defineMethodValue jit "__definePropertyDirect" (fun _this args ->
            let targetBits = if args.Length > 0 then args[0] else int64 jsUndefined
            let keyBits = if args.Length > 1 then args[1] else int64 jsUndefined
            let descBits = if args.Length > 2 then args[2] else int64 jsUndefined
            applyDefinePropertyDirect targetBits keyBits descBits)
    publishGlobal "__definePropertyDirect" definePropertyDirectBits
    let getOwnPropertyDescriptorDirectBits =
        defineMethodValue jit "__getOwnPropertyDescriptorDirect" (fun _this args ->
            let targetBits = if args.Length > 0 then args[0] else int64 jsUndefined
            let keyBits = if args.Length > 1 then args[1] else int64 jsUndefined
            applyGetOwnPropertyDescriptorDirect objectProto targetBits keyBits)
    publishGlobal "__getOwnPropertyDescriptorDirect" getOwnPropertyDescriptorDirectBits
    // Keep prototype mutation semantics in shared runtime code instead of
    // relying on source-compiled "__proto__" helpers. Both optimized and
    // baseline-v2 paths need the same behavior here, including host-wrapper
    // shadow prototypes.
    ignore (
        defineMethodProperty jit objectCtor "getPrototypeOf" PropertyFlags.method_ (fun _this args ->
            let objBits = if args.Length > 0 then args[0] else int64 jsUndefined
            if objBits = int64 jsUndefined || objBits = int64 jsNull || objBits = 0L then
                int64 jsNull
            else
                let shadowBits =
                    Js.Runtime.NetRuntime.tryGetHiddenSlot objBits Js.Runtime.NetRuntime.HiddenSlot.ProtoShadow
                    |> Js.Runtime.NetRuntime.normalizeForwardedHeapValue
                if shadowBits <> 0L && shadowBits <> int64 jsUndefined && shadowBits <> int64 jsNull then
                    shadowBits
                else
                    tryGetDirectPrototypeBits objBits
                    |> Option.defaultValue (int64 jsNull)))
    ignore (
        defineMethodProperty jit objectCtor "setPrototypeOf" PropertyFlags.method_ (fun _this args ->
            let objBits = if args.Length > 0 then args[0] else int64 jsUndefined
            let protoBits = if args.Length > 1 then args[1] else int64 jsUndefined
            if objBits <> int64 jsUndefined && objBits <> int64 jsNull && objBits <> 0L then
                let hostHandleBits =
                    Js.Runtime.NetRuntime.tryGetHiddenSlot objBits Js.Runtime.NetRuntime.HiddenSlot.HostHandle
                    |> Js.Runtime.NetRuntime.normalizeForwardedHeapValue
                if hostHandleBits <> 0L && hostHandleBits <> int64 jsUndefined && hostHandleBits <> int64 jsNull then
                    Js.Runtime.NetRuntime.setHiddenSlot objBits Js.Runtime.NetRuntime.HiddenSlot.ProtoShadow protoBits
                else
                    setPrototypeBits objBits protoBits
            objBits))

    let arrayCtor =
        defineConstructorValueFromSource jit "(function Array() { var a = []; if (arguments.length === 1 && typeof arguments[0] === 'number') { a.length = arguments[0] >>> 0; } else { for (var i = 0; i < arguments.length; i++) a.push(arguments[i]); } return a; })"
    setPrototypeBits arrayCtor functionProto
    linkConstructorAndPrototype arrayCtor arrayProto
    publishGlobal "__ArrayCtor" arrayCtor
    publishGlobal "Array" arrayCtor
    ignore (
        defineMethodProperty jit arrayCtor "from" PropertyFlags.method_ (fun _this args ->
            let sourceBits =
                if args.Length > 0 then args[0] |> Js.Runtime.NetRuntime.normalizeForwardedHeapValue
                else int64 jsUndefined
            if sourceBits = int64 jsUndefined || sourceBits = int64 jsNull then
                raise (System.Exception("TypeError: object is not iterable"))

            let mapFnBits =
                if args.Length > 1 then args[1] |> Js.Runtime.NetRuntime.normalizeForwardedHeapValue
                else int64 jsUndefined
            let thisArgBits =
                if args.Length > 2 then args[2] |> Js.Runtime.NetRuntime.normalizeForwardedHeapValue
                else int64 jsUndefined
            let hasMapper =
                let v = JsValue.FromBits(int32 mapFnBits)
                mapFnBits <> int64 jsUndefined && mapFnBits <> int64 jsNull && v.IsFunction
            let baseRootStart = Js.Runtime.NetRuntime.pushTemporaryRoots [| sourceBits; mapFnBits; thisArgBits |]
            let valueRoots = ResizeArray<int>()
            let mutable iterRootStart = -1
            let mutable valuesRootStart = -1
            try
                let addValue valueBits idx =
                    let rootedBase = Js.Runtime.NetRuntime.readTemporaryRoots baseRootStart 3
                    let mappedBits =
                        if hasMapper then
                            invokeMethod jit rootedBase[1] rootedBase[2] [| valueBits; int64 (mkSmi idx) |]
                            |> Js.Runtime.NetRuntime.normalizeForwardedHeapValue
                        else
                            valueBits |> Js.Runtime.NetRuntime.normalizeForwardedHeapValue
                    let s = Js.Runtime.NetRuntime.pushTemporaryRoots [| mappedBits |]
                    if valuesRootStart < 0 then valuesRootStart <- s
                    valueRoots.Add(s)

                let sourceNow = Js.Runtime.NetRuntime.readTemporaryRoots baseRootStart 1 |> fun xs -> xs[0]
                let iterFnBits =
                    Js.Runtime.NetRuntime.getNamedProperty sourceNow "@@1"
                    |> Js.Runtime.NetRuntime.normalizeForwardedHeapValue
                if JsValue.FromBits(int32 iterFnBits).IsFunction then
                    let iterBits =
                        invokeMethod jit iterFnBits sourceNow [||]
                        |> Js.Runtime.NetRuntime.normalizeForwardedHeapValue
                    iterRootStart <- Js.Runtime.NetRuntime.pushTemporaryRoots [| iterBits |]
                    let mutable idx = 0
                    let mutable doneLoop = false
                    let mutable guard = 0
                    while not doneLoop && guard < 1000000 do
                        guard <- guard + 1
                        let iterNow = Js.Runtime.NetRuntime.readTemporaryRoots iterRootStart 1 |> fun xs -> xs[0]
                        let nextFnBits =
                            Js.Runtime.NetRuntime.getNamedProperty iterNow "next"
                            |> Js.Runtime.NetRuntime.normalizeForwardedHeapValue
                        if not (JsValue.FromBits(int32 nextFnBits).IsFunction) then
                            doneLoop <- true
                        else
                            let stepBits =
                                invokeMethod jit nextFnBits iterNow [||]
                                |> Js.Runtime.NetRuntime.normalizeForwardedHeapValue
                            let stepRootStart = Js.Runtime.NetRuntime.pushTemporaryRoots [| stepBits |]
                            try
                                let stepNow = Js.Runtime.NetRuntime.readTemporaryRoots stepRootStart 1 |> fun xs -> xs[0]
                                let doneBits =
                                    Js.Runtime.NetRuntime.getNamedProperty stepNow "done"
                                    |> Js.Runtime.NetRuntime.normalizeForwardedHeapValue
                                if doneBits <> int64 jsUndefined
                                   && doneBits <> int64 jsNull
                                   && doneBits <> int64 jsFalse
                                   && doneBits <> int64 (mkSmi 0) then
                                    doneLoop <- true
                                else
                                    let valueBits =
                                        Js.Runtime.NetRuntime.getNamedProperty stepNow "value"
                                        |> Js.Runtime.NetRuntime.normalizeForwardedHeapValue
                                    addValue valueBits idx
                                    idx <- idx + 1
                            finally
                                Js.Runtime.NetRuntime.popTemporaryRoots stepRootStart
                else
                    let sourceForLength = Js.Runtime.NetRuntime.readTemporaryRoots baseRootStart 1 |> fun xs -> xs[0]
                    let lenBits =
                        Js.Runtime.NetRuntime.getNamedProperty sourceForLength "length"
                        |> Js.Runtime.NetRuntime.normalizeForwardedHeapValue
                    let lenVal = JsValue.FromBits(int32 lenBits)
                    let len =
                        if lenVal.IsSmi then max 0 (int (lenBits >>> 3))
                        elif lenVal.IsInt32 then max 0 (lenVal.ToInt32())
                        else 0
                    for idx = 0 to len - 1 do
                        let sourceNow = Js.Runtime.NetRuntime.readTemporaryRoots baseRootStart 1 |> fun xs -> xs[0]
                        let valueBits =
                            Js.Runtime.Builtins.obj_get_by_val sourceNow (int64 (mkSmi idx))
                            |> Js.Runtime.NetRuntime.normalizeForwardedHeapValue
                        addValue valueBits idx

                let rootedValues =
                    valueRoots
                    |> Seq.map (fun s -> Js.Runtime.NetRuntime.readTemporaryRoots s 1 |> fun xs -> xs[0])
                    |> Seq.toArray
                arrayValue rootedValues
            finally
                if valuesRootStart >= 0 then
                    Js.Runtime.NetRuntime.popTemporaryRoots valuesRootStart
                if iterRootStart >= 0 then
                    Js.Runtime.NetRuntime.popTemporaryRoots iterRootStart
                Js.Runtime.NetRuntime.popTemporaryRoots baseRootStart))
    // Temporary bring-up override:
    // the current shared QuoteLang array mutator builtins are still corrupting
    // dense arrays under baseline runtime-exec (pop/shift/unshift observed
    // returning/mutating the wrong slots). Keep semantics on the shared runtime
    // surface by replacing the live Array.prototype entries with managed
    // implementations that use the shared dense array get/set/length primitives.
    let isFrozenArray bits =
        getHiddenObjectFlag bits Js.Runtime.NetRuntime.HiddenSlot.ObjectFrozen = int64 jsTrue
    ignore (defineNativeBuiltinMethodProperty1 jit arrayProto "push" PropertyFlags.method_ "method_arr_push")
    ignore (defineNativeBuiltinMethodProperty0 jit arrayProto "pop" PropertyFlags.method_ "method_arr_pop")
    ignore (defineNativeBuiltinMethodProperty0 jit arrayProto "shift" PropertyFlags.method_ "method_arr_shift")
    ignore (defineNativeBuiltinMethodProperty1 jit arrayProto "unshift" PropertyFlags.method_ "method_arr_unshift")

    let functionCtor =
        defineConstructorValueFromSource jit "(function Function() { var args = []; for (var i = 0; i < arguments.length; i++) args.push(arguments[i] !== undefined ? '' + arguments[i] : ''); if (args.length === 0) args.push(''); return __dynCompileNative(args); })"
    setPrototypeBits functionCtor functionProto
    linkConstructorAndPrototype functionCtor functionProto
    publishGlobal "__FunctionCtor" functionCtor
    publishGlobal "Function" functionCtor

    let stringCtor =
        defineConstructorValueFromSource jit "(function String(x) { if (arguments.length === 0) return ''; return '' + x; })"
    setPrototypeBits stringCtor functionProto
    linkConstructorAndPrototype stringCtor stringProto
    publishGlobal "__StringCtor" stringCtor
    publishGlobal "String" stringCtor

    let numberCtor =
        defineConstructorValueFromSource jit "(function Number(x) { if (arguments.length === 0) return 0; return +x; })"
    setPrototypeBits numberCtor functionProto
    linkConstructorAndPrototype numberCtor numberProto
    defineProperty numberCtor { Name = "NaN"; Value = Compile.domFloat System.Double.NaN; Flags = PropertyFlags.data }
    defineProperty numberCtor { Name = "POSITIVE_INFINITY"; Value = Compile.domFloat System.Double.PositiveInfinity; Flags = PropertyFlags.data }
    defineProperty numberCtor { Name = "NEGATIVE_INFINITY"; Value = Compile.domFloat System.Double.NegativeInfinity; Flags = PropertyFlags.data }
    defineProperty numberCtor { Name = "MAX_VALUE"; Value = Compile.domFloat System.Double.MaxValue; Flags = PropertyFlags.data }
    defineProperty numberCtor { Name = "MIN_VALUE"; Value = Compile.domFloat System.Double.Epsilon; Flags = PropertyFlags.data }
    defineProperty numberCtor { Name = "MAX_SAFE_INTEGER"; Value = Compile.domFloat 9007199254740991.0; Flags = PropertyFlags.data }
    defineProperty numberCtor { Name = "MIN_SAFE_INTEGER"; Value = Compile.domFloat -9007199254740991.0; Flags = PropertyFlags.data }
    defineProperty numberCtor { Name = "EPSILON"; Value = Compile.domFloat System.Double.Epsilon; Flags = PropertyFlags.data }
    ignore (defineMethodPropertyFromSource jit numberCtor "isNaN" PropertyFlags.method_ "(function(x) { return typeof x === 'number' && x !== x; })")
    ignore (defineMethodPropertyFromSource jit numberCtor "isFinite" PropertyFlags.method_ "(function(x) { return typeof x === 'number' && x !== Infinity && x !== -Infinity && x === x; })")
    ignore (defineMethodPropertyFromSource jit numberCtor "isInteger" PropertyFlags.method_ "(function(x) { return typeof x === 'number' && x === x && x !== Infinity && x !== -Infinity && Math.floor(x) === x; })")
    ignore (defineMethodPropertyFromSource jit numberCtor "isSafeInteger" PropertyFlags.method_ "(function(x) { return Number.isInteger(x) && Math.abs(x) <= Number.MAX_SAFE_INTEGER; })")
    publishGlobal "__NumberCtor" numberCtor
    publishGlobal "Number" numberCtor

    let booleanCtor =
        defineConstructorValueFromSource jit "(function Boolean(x) { return !!x; })"
    setPrototypeBits booleanCtor functionProto
    linkConstructorAndPrototype booleanCtor booleanProto
    publishGlobal "__BooleanCtor" booleanCtor
    publishGlobal "Boolean" booleanCtor

    let regexpCtor =
        defineMethodValue jit "RegExp" (fun _thisBits args ->
            let hasFlags = args.Length > 1 && args.[1] <> int64 jsUndefined
            let pattern, flags =
                let patternArg =
                    if args.Length > 0 then args.[0]
                    else stringValue ""
                match tryGetRegexState patternArg with
                | Some(_, source, regexFlags) ->
                    let sourceBits = stringValue source
                    let flagsBits =
                        if hasFlags then args.[1]
                        else stringValue (regexFlagsToString regexFlags)
                    sourceBits, flagsBits
                | None ->
                    let flagsBits =
                        if args.Length > 1 then args.[1]
                        else stringValue ""
                    patternArg, flagsBits
            let regexCompileBits = NetRuntime.getGlobalProperty "__regexCompile"
            invokeMethod jit regexCompileBits (int64 Js.Value.Tagged.jsUndefined) [| pattern; flags |])
    setPrototypeBits regexpCtor functionProto
    linkConstructorAndPrototype regexpCtor regexpProto
    publishGlobal "__RegExpCtor" regexpCtor
    publishGlobal "RegExp" regexpCtor

    let dateCtor =
        defineConstructorValueFromSource jit "(function Date(a, b, c, d, e, f, g) { if (!this || this.__proto__ !== __DateProto) { return (new Date(a, b, c, d, e, f, g)).toString(); } var obj = this; if (a === undefined) { obj.__ts = __dateNowNative(); } else if (typeof a === 'string') { obj.__ts = __dateNowNative(); } else if (b !== undefined) { var year = a; var month = b; var dy = c !== undefined ? c : 1; var hr = d !== undefined ? d : 0; var mn = e !== undefined ? e : 0; var sc = f !== undefined ? f : 0; var ms = g !== undefined ? g : 0; var days = 0; for (var yi = 1970; yi < year; yi++) { var isLeap = (yi % 4 === 0 && yi % 100 !== 0) || (yi % 400 === 0); days = days + (isLeap ? 366 : 365); } var isLeapY = (year % 4 === 0 && year % 100 !== 0) || (year % 400 === 0); var dim = [31, isLeapY ? 29 : 28, 31, 30, 31, 30, 31, 31, 30, 31, 30, 31]; for (var mi = 0; mi < month; mi++) days = days + dim[mi]; days = days + dy - 1; obj.__ts = days * 86400000 + hr * 3600000 + mn * 60000 + sc * 1000 + ms; } else { obj.__ts = a; } return obj; })"
    setPrototypeBits dateCtor functionProto
    linkConstructorAndPrototype dateCtor dateProto
    publishGlobal "__DateCtor" dateCtor
    publishGlobal "Date" dateCtor

    publishGlobal "__symbolAlloc" (defineBuiltinFunctionValue0 jit "symbol_alloc")
    publishGlobal "__symbolWellKnown" (defineBuiltinFunctionValue1 jit "symbol_wellknown")
    publishGlobal "__symbolToKey" (defineBuiltinFunctionValue1 jit "symbol_to_key")
    publishGlobal "__jsonStringifyNative" (defineBuiltinFunctionValue1 jit "json_stringify")
    publishGlobal "__microtaskEnqueue" (defineBuiltinFunctionValue1 jit "microtask_enqueue")
    publishGlobal "__dynCompileNative" (defineBuiltinFunctionValue1 jit "dyn_compile")
    publishGlobal "__regexCompile" (defineBuiltinFunctionValue2 jit "regex_compile")
    publishGlobal "__dateNowNative" (defineBuiltinFunctionValue0 jit "date_now")
    publishGlobal "__isRegex" (defineBuiltinFunctionValue1 jit "is_regex")
    publishGlobal "__regexIsGlobal" (defineBuiltinFunctionValue1 jit "regex_is_global")
    publishGlobal "__regexGetLastIndex" (defineBuiltinFunctionValue1 jit "regex_get_last_index")
    publishGlobal "__regexSetLastIndex" (defineBuiltinFunctionValue2 jit "regex_set_last_index")
    publishGlobal "__regexGetSource" (defineBuiltinFunctionValue1 jit "regex_get_source")
    publishGlobal "__regexGetFlagsBits" (defineBuiltinFunctionValue1 jit "regex_get_flags_bits")
    publishGlobal "__regexExecFrom" (defineBuiltinFunctionValue3 jit "regex_exec_from")
    publishGlobal "__RegExpTestMethod" (defineMethodValueFromSource jit "(function(str) { return __regexTest(this, str); })")
    publishGlobal "__strSearchRegex" (defineBuiltinFunctionValue2 jit "str_search_re")
    publishGlobal "__strMatchRegex" (defineBuiltinFunctionValue2 jit "str_match_re")
    publishGlobal "__toStringNative" (defineBuiltinFunctionValue1 jit "to_string")
    publishGlobal "__strCharAt" (defineBuiltinFunctionValue2 jit "method_str_charAt")
    publishGlobal "__strCharCodeAt" (defineBuiltinFunctionValue2 jit "method_str_charCodeAt")
    publishGlobal "__strSubstring" (defineBuiltinFunctionValue3 jit "method_str_substring")
    publishGlobal "__strSubstr" (defineBuiltinFunctionValue3 jit "method_str_substr")
    publishGlobal "__strSlice" (defineBuiltinFunctionValue3 jit "method_str_slice")
    publishGlobal "__strIndexOf" (defineBuiltinFunctionValue3 jit "method_str_indexOf")
    publishGlobal "__strLastIndexOf" (defineBuiltinFunctionValue2 jit "method_str_lastIndexOf")
    publishGlobal "__strToUpperCase" (defineBuiltinFunctionValue1 jit "method_str_toUpperCase")
    publishGlobal "__strToLowerCase" (defineBuiltinFunctionValue1 jit "method_str_toLowerCase")
    publishGlobal "__strTrim" (defineBuiltinFunctionValue1 jit "method_str_trim")
    publishGlobal "__strTrimStart" (defineBuiltinFunctionValue1 jit "method_str_trimStart")
    publishGlobal "__strTrimEnd" (defineBuiltinFunctionValue1 jit "method_str_trimEnd")
    publishGlobal "__strStartsWith" (defineBuiltinFunctionValue2 jit "method_str_startsWith")
    publishGlobal "__strEndsWith" (defineBuiltinFunctionValue2 jit "method_str_endsWith")
    publishGlobal "__strIncludes" (defineBuiltinFunctionValue2 jit "method_str_includes")
    publishGlobal "__strRepeat" (defineBuiltinFunctionValue2 jit "method_str_repeat")
    publishGlobal "__strPadStart" (defineBuiltinFunctionValue3 jit "method_str_padStart")
    publishGlobal "__strPadEnd" (defineBuiltinFunctionValue3 jit "method_str_padEnd")
    publishGlobal "__strReplace" (defineBuiltinFunctionValue3 jit "method_str_replace")
    let managedStringSplit (thisBits: int64) (args: int64 array) =
        let self = Js.Runtime.NetRuntime.valueToString (JsValue.FromBits(int32 thisBits))
        let limit =
            match args |> Array.tryItem 1 with
            | Some bits when bits <> int64 jsUndefined ->
                let n = Js.Value.Tagged.toNumber (int32 bits)
                if Double.IsNaN n || n <= 0.0 then 0
                elif n >= 2147483647.0 then Int32.MaxValue
                else int n
            | _ -> Int32.MaxValue
        let arrBits = arrayValue [||]
        if limit = 0 then
            arrBits
        else
            let pushString (s: string) =
                arrayPushValue arrBits (int64 (allocStringValue s).Bits) |> ignore
            match args |> Array.tryItem 0 with
            | None ->
                pushString self
                arrBits
            | Some bits when bits = int64 jsUndefined ->
                pushString self
                arrBits
            | Some sepBits ->
                let sep = Js.Runtime.NetRuntime.valueToString (JsValue.FromBits(int32 sepBits))
                if sep = "" then
                    let mutable i = 0
                    while i < self.Length && i < limit do
                        pushString (string self.[i])
                        i <- i + 1
                    arrBits
                else
                    let mutable start = 0
                    let mutable count = 0
                    let mutable found = self.IndexOf(sep, start, StringComparison.Ordinal)
                    while found >= 0 && count + 1 < limit do
                        pushString (self.Substring(start, found - start))
                        count <- count + 1
                        start <- found + sep.Length
                        found <- self.IndexOf(sep, start, StringComparison.Ordinal)
                    if count < limit then
                        pushString (self.Substring(start))
                    arrBits
    publishGlobal "__strSplit" (defineMethodValue jit "__strSplit" managedStringSplit)
    publishGlobal "__parseIntNative" (defineBuiltinFunctionValue1 jit "parseInt")
    publishGlobal "__parseIntRadixNative" (defineBuiltinFunctionValue2 jit "parseInt_radix")
    publishGlobal "__numberIsNaNNative" (defineBuiltinFunctionValue1 jit "number_isNaN")
    publishGlobal "__numberIsFiniteNative" (defineBuiltinFunctionValue1 jit "number_isFinite")
    publishGlobal "__fnApplyNative" (defineBuiltinFunctionValue3 jit "fn_apply")
    publishGlobal "__proxyCreateNative" (defineBuiltinFunctionValue5 jit "proxy_create")
    publishGlobal "__proxySetDeleteTrapNative" (defineBuiltinFunctionValue2 jit "proxy_set_delete_trap")
    publishGlobal "__dynamicImportNative" (defineBuiltinFunctionValue1 jit "dynamic_import")
    publishGlobal "__consoleVal" (defineBuiltinFunctionValue1 jit "console_log_val")
    publishGlobal "__consoleSpace" (defineBuiltinFunctionValue0 jit "console_log_space")
    publishGlobal "__consoleNewline" (defineBuiltinFunctionValue0 jit "console_log_newline")
    publishGlobal "__compiledCount" (defineBuiltinFunctionValue0 jit "lazy_compiled_count")
    publishGlobal "__mathAbs" (defineBuiltinFunctionValue1 jit "math_abs")
    publishGlobal "__mathFloor" (defineBuiltinFunctionValue1 jit "math_floor")
    publishGlobal "__mathCeil" (defineBuiltinFunctionValue1 jit "math_ceil")
    publishGlobal "__mathRound" (defineBuiltinFunctionValue1 jit "math_round")
    publishGlobal "__mathRandom" (defineBuiltinFunctionValue0 jit "math_random")
    publishGlobal "__mathPow" (defineBuiltinFunctionValue2 jit "math_pow")
    publishGlobal "__mathSqrt" (defineBuiltinFunctionValue1 jit "math_sqrt")
    publishGlobal "__mathLog" (defineBuiltinFunctionValue1 jit "math_log")
    publishGlobal "__mathLog2" (defineBuiltinFunctionValue1 jit "math_log2")
    publishGlobal "__mathLog10" (defineBuiltinFunctionValue1 jit "math_log10")
    publishGlobal "__mathExp" (defineBuiltinFunctionValue1 jit "math_exp")
    publishGlobal "__mathSin" (defineBuiltinFunctionValue1 jit "math_sin")
    publishGlobal "__mathCos" (defineBuiltinFunctionValue1 jit "math_cos")
    publishGlobal "__mathTan" (defineBuiltinFunctionValue1 jit "math_tan")
    publishGlobal "__mathCbrt" (defineBuiltinFunctionValue1 jit "math_cbrt")
    publishGlobal "__mathAtan2" (defineBuiltinFunctionValue2 jit "math_atan2")
    publishGlobal "__mathHypot" (defineBuiltinFunctionValue2 jit "math_hypot")
    publishGlobal "__mathAsin" (defineBuiltinFunctionValue1 jit "math_asin")
    publishGlobal "__mathAcos" (defineBuiltinFunctionValue1 jit "math_acos")
    publishGlobal "__mathAtan" (defineBuiltinFunctionValue1 jit "math_atan")
    publishGlobal "__mathSinh" (defineBuiltinFunctionValue1 jit "math_sinh")
    publishGlobal "__mathCosh" (defineBuiltinFunctionValue1 jit "math_cosh")
    publishGlobal "__mathTanh" (defineBuiltinFunctionValue1 jit "math_tanh")
    publishGlobal "__mathLog1p" (defineBuiltinFunctionValue1 jit "math_log1p")
    publishGlobal "__mathExpm1" (defineBuiltinFunctionValue1 jit "math_expm1")
    publishGlobal "__mathAsinh" (defineBuiltinFunctionValue1 jit "math_asinh")
    publishGlobal "__mathAcosh" (defineBuiltinFunctionValue1 jit "math_acosh")
    publishGlobal "__mathAtanh" (defineBuiltinFunctionValue1 jit "math_atanh")
    publishGlobal "__mathClz32" (defineBuiltinFunctionValue1 jit "math_clz32")
    publishGlobal "__mathImul" (defineBuiltinFunctionValue2 jit "math_imul")

    let asyncFunctionCtor =
        defineConstructorValueFromSource jit """((function() { var __AsyncFunctionProto = Object.create(Function.prototype); var AsyncFunction = function() { var args = []; for (var i = 0; i < arguments.length; i++) args.push(arguments[i] !== undefined ? '' + arguments[i] : ''); if (args.length === 0) args.push(''); var body = args[args.length - 1]; var params = []; for (var j = 0; j < args.length - 1; j++) params.push(args[j]); var src = '(async function(' + params.join(',') + ') { ' + body + ' })'; return __dynCompileNative([src]); }; AsyncFunction.prototype = __AsyncFunctionProto; __AsyncFunctionProto.constructor = AsyncFunction; this.__AsyncFunctionProto = __AsyncFunctionProto; return AsyncFunction; })())"""
    setPrototypeBits asyncFunctionCtor functionProto
    publishGlobal "AsyncFunction" asyncFunctionCtor

    let symbolCtor = installSymbolRuntime jit

    let jsonObj =
        defineMethodValueFromSource jit """((function() { return { stringify: function(x, replacer, space) { if (replacer === undefined && space === undefined && (x === null || (typeof x !== 'object' && typeof x !== 'function'))) return __jsonStringifyNative(x); var indent = ''; if (typeof space === 'number') { for (var si = 0; si < space; si++) indent = indent + ' '; } else if (typeof space === 'string') { indent = space; } var allowedKeys = null; if (Array.isArray(replacer)) { allowedKeys = {}; for (var ri = 0; ri < replacer.length; ri++) allowedKeys[replacer[ri]] = true; } var seen = []; function ser(key, val, depth) { if (val !== null && typeof val === 'object' && typeof val.toJSON === 'function') val = val.toJSON(key); if (typeof replacer === 'function') val = replacer(key, val); if (val === undefined || typeof val === 'function') return undefined; if (val === null) return 'null'; if (typeof val === 'boolean') return val ? 'true' : 'false'; if (typeof val === 'number') return '' + val; if (typeof val === 'string') return '\"' + val.replace(/\\\\/g, '\\\\\\\\').replace(/\"/g, '\\\\\"').replace(/\\n/g, '\\\\n').replace(/\\r/g, '\\\\r').replace(/\\t/g, '\\\\t') + '\"'; if (Array.isArray(val)) { for (var ci = 0; ci < seen.length; ci++) if (seen[ci] === val) throw new TypeError('Converting circular structure to JSON'); seen.push(val); if (val.length === 0) { seen.pop(); return '[]'; } var parts = []; for (var i = 0; i < val.length; i++) { var item = ser('' + i, val[i], depth + 1); parts.push(item === undefined ? 'null' : item); } seen.pop(); if (indent) { var pad = ''; for (var pi = 0; pi < depth + 1; pi++) pad = pad + indent; var pad0 = ''; for (var pj = 0; pj < depth; pj++) pad0 = pad0 + indent; return '[\\n' + pad + parts.join(',\\n' + pad) + '\\n' + pad0 + ']'; } return '[' + parts.join(',') + ']'; } if (typeof val === 'object') { for (var cj = 0; cj < seen.length; cj++) if (seen[cj] === val) throw new TypeError('Converting circular structure to JSON'); seen.push(val); var keys = allowedKeys !== null ? replacer : Object.keys(val); if (keys.length === 0) { seen.pop(); return '{}'; } var entries = []; for (var ki = 0; ki < keys.length; ki++) { if (!(keys[ki] in val)) continue; var v = ser(keys[ki], val[keys[ki]], depth + 1); if (v !== undefined) entries.push('\"' + keys[ki] + '\":' + (indent ? ' ' : '') + v); } seen.pop(); if (entries.length === 0) return '{}'; if (indent) { var pad2 = ''; for (var pk = 0; pk < depth + 1; pk++) pad2 = pad2 + indent; var pad3 = ''; for (var pl = 0; pl < depth; pl++) pad3 = pad3 + indent; return '{\\n' + pad2 + entries.join(',\\n' + pad2) + '\\n' + pad3 + '}'; } return '{' + entries.join(',') + '}'; } return undefined; } return ser('', x, 0); }, parse: function(s, reviver) { var pos = 0; var len = s.length; function skipWs() { while (pos < len) { var c = s.charCodeAt(pos); if (c === 32 || c === 9 || c === 10 || c === 13) pos = pos + 1; else return; } } function parseValue() { skipWs(); if (pos >= len) throw new SyntaxError('Unexpected end of JSON input'); var c = s.charCodeAt(pos); if (c === 123) return parseObject(); if (c === 91) return parseArray(); if (c === 34) return parseString(); if (c === 116 && s.substring(pos, pos + 4) === 'true') { pos = pos + 4; return true; } if (c === 102 && s.substring(pos, pos + 5) === 'false') { pos = pos + 5; return false; } if (c === 110 && s.substring(pos, pos + 4) === 'null') { pos = pos + 4; return null; } if (c === 45 || (c >= 48 && c <= 57)) return parseNumber(); throw new SyntaxError('Unexpected token ' + s.charAt(pos) + ' in JSON'); } function parseString() { pos = pos + 1; var result = ''; while (pos < len) { var c = s.charCodeAt(pos); if (c === 34) { pos = pos + 1; return result; } if (c === 92) { pos = pos + 1; var esc = s.charCodeAt(pos); if (esc === 110) result = result + '\\n'; else if (esc === 116) result = result + '\\t'; else if (esc === 114) result = result + '\\r'; else if (esc === 92) result = result + '\\\\'; else if (esc === 34) result = result + '\"'; else if (esc === 47) result = result + '/'; else if (esc === 117) { var hex = s.substring(pos + 1, pos + 5); result = result + String.fromCharCode(parseInt(hex, 16)); pos = pos + 4; } else result = result + s.charAt(pos); pos = pos + 1; } else { result = result + s.charAt(pos); pos = pos + 1; } } return result; } function parseNumber() { var neg = false; if (s.charCodeAt(pos) === 45) { neg = true; pos = pos + 1; } var intPart = 0; while (pos < len && s.charCodeAt(pos) >= 48 && s.charCodeAt(pos) <= 57) { intPart = intPart * 10 + (s.charCodeAt(pos) - 48); pos = pos + 1; } if (pos < len && s.charCodeAt(pos) === 46) { pos = pos + 1; var mantissa = intPart; var divisor = 1; while (pos < len && s.charCodeAt(pos) >= 48 && s.charCodeAt(pos) <= 57) { mantissa = mantissa * 10 + (s.charCodeAt(pos) - 48); divisor = divisor * 10; pos = pos + 1; } var result = mantissa / divisor; if (neg) result = 0 - result; return result; } if (neg) intPart = 0 - intPart; return intPart; } function parseArray() { pos = pos + 1; skipWs(); var arr = []; if (pos < len && s.charCodeAt(pos) === 93) { pos = pos + 1; return arr; } while (pos < len) { arr.push(parseValue()); skipWs(); if (pos < len && s.charCodeAt(pos) === 44) pos = pos + 1; else break; } skipWs(); if (pos < len && s.charCodeAt(pos) === 93) pos = pos + 1; return arr; } function parseObject() { pos = pos + 1; skipWs(); var obj = {}; if (pos < len && s.charCodeAt(pos) === 125) { pos = pos + 1; return obj; } while (pos < len) { skipWs(); var key = parseString(); skipWs(); if (pos < len && s.charCodeAt(pos) === 58) pos = pos + 1; obj[key] = parseValue(); skipWs(); if (pos < len && s.charCodeAt(pos) === 44) pos = pos + 1; else break; } skipWs(); if (pos < len && s.charCodeAt(pos) === 125) pos = pos + 1; return obj; } var result = parseValue(); if (typeof reviver === 'function') { function walk(holder, key) { var val = holder[key]; if (val !== null && typeof val === 'object') { if (Array.isArray(val)) { for (var wi = 0; wi < val.length; wi++) { var newVal = walk(val, '' + wi); if (newVal === undefined) delete val[wi]; else val[wi] = newVal; } } else { var wks = Object.keys(val); for (var wj = 0; wj < wks.length; wj++) { var nv = walk(val, wks[wj]); if (nv === undefined) delete val[wks[wj]]; else val[wks[wj]] = nv; } } } return reviver(key, val); } var wrapper = {'': result}; result = walk(wrapper, ''); } return result; } }; })())"""
    ignore (defineManagedJsonStringifyMethod jit jsonObj)
    publishGlobal "JSON" jsonObj

    let promiseCtor =
        defineConstructorValueFromSource jit """((function() { var _PromProto = {}; function _promRes(p, value) { if (p.__state !== 1) return; if (value !== null && value !== undefined && typeof value === 'object' && value.__state !== undefined) { if (value.__state === 0) { _promRes(p, value.__value); return; } if (value.__state === 2) { _promRej(p, value.__value); return; } if (value.__children === undefined) value.__children = []; p.__onFulfilled = undefined; p.__onRejected = undefined; value.__children.push(p); return; } p.__state = 0; p.__value = value; var children = p.__children; if (children !== undefined) { for (var ci = 0; ci < children.length; ci++) { var ch = children[ci]; var onF = ch.__onFulfilled; if (typeof onF === 'function') { try { _promRes(ch, onF(value)); } catch(e) { _promRej(ch, e); } } else _promRes(ch, value); } } } function _promRej(p, reason) { if (p.__state !== 1) return; p.__state = 2; p.__value = reason; var children = p.__children; if (children !== undefined) { for (var ci = 0; ci < children.length; ci++) { var ch = children[ci]; var onR = ch.__onRejected; if (typeof onR === 'function') { try { _promRes(ch, onR(reason)); } catch(e) { _promRej(ch, e); } } else _promRej(ch, reason); } } } _PromProto.then = function(onFulfilled, onRejected) { var self = this; var child = {__state: 1, __value: undefined, __children: undefined, __onFulfilled: onFulfilled, __onRejected: onRejected}; child.__proto__ = _PromProto; var state = self.__state; if (state === 0) { __microtaskEnqueue(function() { var val = self.__value; if (typeof onFulfilled === 'function') { try { _promRes(child, onFulfilled(val)); } catch(e) { _promRej(child, e); } } else _promRes(child, val); }); } if (state === 2) { __microtaskEnqueue(function() { var reason = self.__value; if (typeof onRejected === 'function') { try { _promRes(child, onRejected(reason)); } catch(e) { _promRej(child, e); } } else _promRej(child, reason); }); } if (state === 1) { if (self.__children === undefined) self.__children = []; self.__children.push(child); } return child; }; _PromProto.catch = function(onRejected) { return this.then(undefined, onRejected); }; _PromProto.finally = function(onFinally) { var self = this; return self.then(function(v) { if (typeof onFinally === 'function') onFinally(); return v; }, function(r) { if (typeof onFinally === 'function') onFinally(); throw r; }); }; var _makePromResolveCb = function(p) { return function(v) { _promRes(p, v); }; }; var _makePromRejectCb = function(p) { return function(r) { _promRej(p, r); }; }; var Promise = function Promise(executor) { var p = {__state: 1, __value: undefined, __children: undefined, __onFulfilled: undefined, __onRejected: undefined}; p.__proto__ = _PromProto; if (typeof executor === 'function') executor(_makePromResolveCb(p), _makePromRejectCb(p)); return p; }; Promise.resolve = function(value) { var p = {__state: 0, __value: value, __children: undefined, __onFulfilled: undefined, __onRejected: undefined}; p.__proto__ = _PromProto; return p; }; Promise.reject = function(reason) { var p = {__state: 2, __value: reason, __children: undefined, __onFulfilled: undefined, __onRejected: undefined}; p.__proto__ = _PromProto; return p; }; Promise.all = function(promises) { var results = []; var count = promises.length; var resolved = 0; var child = {__state: 1, __value: undefined, __children: undefined, __onFulfilled: undefined, __onRejected: undefined}; child.__proto__ = _PromProto; if (count === 0) { _promRes(child, results); return child; } for (var i = 0; i < count; i++) { var p = promises[i]; if (p !== null && p !== undefined && typeof p === 'object' && p.__state !== undefined) { if (p.__state === 0) { results.push(p.__value); resolved = resolved + 1; } else if (p.__state === 2) { _promRej(child, p.__value); return child; } else { results.push(undefined); if (p.__children === undefined) p.__children = []; p.__children.push(child); } } else { results.push(p); resolved = resolved + 1; } } if (resolved === count) _promRes(child, results); return child; }; Promise.race = function(promises) { var child = {__state: 1, __value: undefined, __children: undefined, __onFulfilled: undefined, __onRejected: undefined}; child.__proto__ = _PromProto; for (var i = 0; i < promises.length; i++) { var p = promises[i]; if (p !== null && p !== undefined && typeof p === 'object' && p.__state !== undefined) { if (p.__state === 0) { _promRes(child, p.__value); return child; } if (p.__state === 2) { _promRej(child, p.__value); return child; } if (p.__children === undefined) p.__children = []; p.__children.push(child); } else { _promRes(child, p); return child; } } return child; }; Promise.allSettled = function(promises) { var results = []; var count = promises.length; if (count === 0) return Promise.resolve(results); for (var i = 0; i < count; i++) { var p = promises[i]; if (p !== null && p !== undefined && typeof p === 'object' && p.__state !== undefined) { if (p.__state === 0) results.push({status: 'fulfilled', value: p.__value}); else if (p.__state === 2) results.push({status: 'rejected', reason: p.__value}); else results.push({status: 'pending'}); } else results.push({status: 'fulfilled', value: p}); } return Promise.resolve(results); }; Promise.any = function(promises) { var count = promises.length; if (count === 0) return Promise.reject(new TypeError('All promises were rejected')); for (var i = 0; i < count; i++) { var p = promises[i]; if (p !== null && p !== undefined && typeof p === 'object' && p.__state !== undefined) { if (p.__state === 0) return Promise.resolve(p.__value); } else return Promise.resolve(p); } return Promise.reject(new TypeError('All promises were rejected')); }; Promise.prototype = _PromProto; this._PromProto = _PromProto; this._promRes = _promRes; this._promRej = _promRej; this._promResolveCb = _makePromResolveCb; this._promRejectCb = _makePromRejectCb; this._pendingPromise = undefined; this.__awaitSync = function(v) { if (v !== null && v !== undefined && typeof v === 'object' && v.__state !== undefined) { if (v.__state === 0) return v.__value; if (v.__state === 2) throw v.__value; return undefined; } return v; }; return Promise; })())"""
    setPrototypeBits promiseCtor functionProto
    let promiseCtor =
        let promiseProto = NetRuntime.getGlobalProperty "_PromProto"
        let promResBits = NetRuntime.getGlobalProperty "_promRes"
        let promRejBits = NetRuntime.getGlobalProperty "_promRej"
        // Temporary bring-up repair: preserve the shared Promise prototype/statics,
        // but build per-instance resolve/reject callbacks as managed bridge functions.
        let ctor =
            defineMethodValue jit "Promise" (fun _thisBits args ->
                let promiseBits =
                    defineObjectRaw {
                        DebugName = Some "Promise.instance"
                        Prototype = Some promiseProto
                        SlotCapacity = Some 8
                        Properties = [
                            { Name = "__state"; Value = int64 (mkSmi 1); Flags = PropertyFlags.data }
                            { Name = "__value"; Value = int64 jsUndefined; Flags = PropertyFlags.data }
                            { Name = "__children"; Value = int64 jsUndefined; Flags = PropertyFlags.data }
                            { Name = "__onFulfilled"; Value = int64 jsUndefined; Flags = PropertyFlags.data }
                            { Name = "__onRejected"; Value = int64 jsUndefined; Flags = PropertyFlags.data }
                        ]
                    }
                match args |> Array.tryHead with
                | Some executorBits when JsValue.FromBits(int32 executorBits).IsFunction ->
                    let resolveBits =
                        defineMethodValue jit "Promise.resolveCb" (fun _ cbArgs ->
                            let valueBits = if cbArgs.Length > 0 then cbArgs.[0] else int64 jsUndefined
                            invokeMethod jit promResBits (int64 jsUndefined) [| promiseBits; valueBits |])
                    let rejectBits =
                        defineMethodValue jit "Promise.rejectCb" (fun _ cbArgs ->
                            let reasonBits = if cbArgs.Length > 0 then cbArgs.[0] else int64 jsUndefined
                            invokeMethod jit promRejBits (int64 jsUndefined) [| promiseBits; reasonBits |])
                    invokeMethod jit executorBits (int64 jsUndefined) [| resolveBits; rejectBits |] |> ignore
                    promiseBits
                | _ -> promiseBits)
        setPrototypeBits ctor functionProto
        linkConstructorAndPrototype ctor promiseProto
        for name in [ "resolve"; "reject"; "all"; "race"; "allSettled"; "any" ] do
            let valueBits = NetRuntime.getNamedProperty promiseCtor name
            if valueBits <> int64 jsUndefined then
                defineProperty ctor { Name = name; Value = valueBits; Flags = PropertyFlags.method_ }
            elif name = "resolve" then
                let resolveBits =
                    defineMethodValueFromSource jit
                        "(function(value) { var p = {__state: 0, __value: value, __children: undefined, __onFulfilled: undefined, __onRejected: undefined}; p.__proto__ = _PromProto; return p; })"
                defineProperty ctor { Name = "resolve"; Value = resolveBits; Flags = PropertyFlags.method_ }
            elif name = "reject" then
                let rejectBits =
                    defineMethodValueFromSource jit
                        "(function(reason) { var p = {__state: 2, __value: reason, __children: undefined, __onFulfilled: undefined, __onRejected: undefined}; p.__proto__ = _PromProto; return p; })"
                defineProperty ctor { Name = "reject"; Value = rejectBits; Flags = PropertyFlags.method_ }
        ctor
    let promiseProto = NetRuntime.getGlobalProperty "_PromProto"
    let promResBits = NetRuntime.getGlobalProperty "_promRes"
    let promRejBits = NetRuntime.getGlobalProperty "_promRej"
    let tryGetRuntimeThrowBits (ex: exn) =
        let ty = ex.GetType()
        let fullName = ty.FullName
        if fullName = "Js.Compile.BaselineRuntimeExec+RuntimeThrow" then
            let data0 = ty.GetProperty("Data0")
            if obj.ReferenceEquals(data0, null) then None
            else
                match data0.GetValue(ex, [||]) with
                | :? int64 as bits -> Some bits
                | _ -> None
        else
            None
    ignore (
        defineMethodProperty jit promiseProto "then" PropertyFlags.method_ (fun selfBits args ->
            let onFulfilledBits = if args.Length > 0 then args.[0] else int64 jsUndefined
            let onRejectedBits = if args.Length > 1 then args.[1] else int64 jsUndefined
            let childBits =
                defineObjectRaw {
                    DebugName = Some "Promise.then.child"
                    Prototype = Some promiseProto
                    SlotCapacity = Some 8
                    Properties = [
                        { Name = "__state"; Value = int64 (mkSmi 1); Flags = PropertyFlags.data }
                        { Name = "__value"; Value = int64 jsUndefined; Flags = PropertyFlags.data }
                        { Name = "__children"; Value = int64 jsUndefined; Flags = PropertyFlags.data }
                        { Name = "__onFulfilled"; Value = onFulfilledBits; Flags = PropertyFlags.data }
                        { Name = "__onRejected"; Value = onRejectedBits; Flags = PropertyFlags.data }
                    ]
                }
            let stateBits = NetRuntime.getNamedProperty selfBits "__state"
            let state =
                let raw = int32 stateBits
                if Js.Value.Tagged.isSmi raw then Js.Value.Tagged.smiValue raw else -1
            if state = 0 then
                let jobBits =
                    defineMethodValue jit "Promise.then.fulfilledJob" (fun _ _ ->
                        let valueBits = NetRuntime.getNamedProperty selfBits "__value"
                        if JsValue.FromBits(int32 onFulfilledBits).IsFunction then
                            try
                                let mapped = invokeMethod jit onFulfilledBits (int64 jsUndefined) [| valueBits |]
                                invokeMethod jit promResBits (int64 jsUndefined) [| childBits; mapped |]
                            with ex ->
                                match tryGetRuntimeThrowBits ex with
                                | Some thrownBits -> invokeMethod jit promRejBits (int64 jsUndefined) [| childBits; thrownBits |]
                                | None -> reraise()
                        else
                            invokeMethod jit promResBits (int64 jsUndefined) [| childBits; valueBits |])
                let enqueueBits = NetRuntime.getGlobalProperty "__microtaskEnqueue"
                invokeMethod jit enqueueBits (int64 jsUndefined) [| jobBits |] |> ignore
            elif state = 2 then
                let jobBits =
                    defineMethodValue jit "Promise.then.rejectedJob" (fun _ _ ->
                        let reasonBits = NetRuntime.getNamedProperty selfBits "__value"
                        if JsValue.FromBits(int32 onRejectedBits).IsFunction then
                            try
                                let mapped = invokeMethod jit onRejectedBits (int64 jsUndefined) [| reasonBits |]
                                invokeMethod jit promResBits (int64 jsUndefined) [| childBits; mapped |]
                            with ex ->
                                match tryGetRuntimeThrowBits ex with
                                | Some thrownBits -> invokeMethod jit promRejBits (int64 jsUndefined) [| childBits; thrownBits |]
                                | None -> reraise()
                        else
                            invokeMethod jit promRejBits (int64 jsUndefined) [| childBits; reasonBits |])
                let enqueueBits = NetRuntime.getGlobalProperty "__microtaskEnqueue"
                invokeMethod jit enqueueBits (int64 jsUndefined) [| jobBits |] |> ignore
            else
                let childrenBits = NetRuntime.getNamedProperty selfBits "__children"
                if childrenBits = int64 jsUndefined then
                    let arrBits = arrayValue [| childBits |]
                    defineProperty selfBits { Name = "__children"; Value = arrBits; Flags = PropertyFlags.data }
                else
                    Compile.invokeMethodArrPushManaged jit childrenBits childBits |> ignore
            childBits))
    ignore (
        defineMethodProperty jit promiseProto "finally" PropertyFlags.method_ (fun selfBits args ->
            let onFinallyBits = if args.Length > 0 then args.[0] else int64 jsUndefined
            let fulfilledBits =
                defineMethodValue jit "Promise.finally.fulfilled" (fun _ cbArgs ->
                    if JsValue.FromBits(int32 onFinallyBits).IsFunction then
                        invokeMethod jit onFinallyBits (int64 jsUndefined) [||] |> ignore
                    if cbArgs.Length > 0 then cbArgs.[0] else int64 jsUndefined)
            let rejectedBits =
                defineMethodValue jit "Promise.finally.rejected" (fun _ cbArgs ->
                    if JsValue.FromBits(int32 onFinallyBits).IsFunction then
                        invokeMethod jit onFinallyBits (int64 jsUndefined) [||] |> ignore
                    let reasonBits = if cbArgs.Length > 0 then cbArgs.[0] else int64 jsUndefined
                    let rejectBits = NetRuntime.getNamedProperty promiseCtor "reject"
                    invokeMethod jit rejectBits promiseCtor [| reasonBits |])
            let thenBits = NetRuntime.getNamedProperty selfBits "then"
            invokeMethod jit thenBits selfBits [| fulfilledBits; rejectedBits |]))
    ignore (
        defineMethodProperty jit promiseProto "catch" PropertyFlags.method_ (fun selfBits args ->
            let onRejectedBits = if args.Length > 0 then args.[0] else int64 jsUndefined
            let thenBits = NetRuntime.getNamedProperty selfBits "then"
            invokeMethod jit thenBits selfBits [| int64 jsUndefined; onRejectedBits |]))
    publishGlobal "__PromiseCtor" promiseCtor
    publishGlobal "Promise" promiseCtor

    ignore (defineConstructorValueFromSource jit """((function() { function Error(msg) { var self = (this instanceof Error) ? this : Object.create(Error.prototype); self.name = 'Error'; self.message = msg !== undefined ? msg : ''; self.stack = ''; return self; } function TypeError(msg) { var self = (this instanceof TypeError) ? this : Object.create(TypeError.prototype); self.name = 'TypeError'; self.message = msg !== undefined ? msg : ''; self.stack = ''; return self; } TypeError.prototype = Object.create(Error.prototype); TypeError.prototype.constructor = TypeError; function RangeError(msg) { var self = (this instanceof RangeError) ? this : Object.create(RangeError.prototype); self.name = 'RangeError'; self.message = msg !== undefined ? msg : ''; self.stack = ''; return self; } RangeError.prototype = Object.create(Error.prototype); RangeError.prototype.constructor = RangeError; function SyntaxError(msg) { var self = (this instanceof SyntaxError) ? this : Object.create(SyntaxError.prototype); self.name = 'SyntaxError'; self.message = msg !== undefined ? msg : ''; self.stack = ''; return self; } SyntaxError.prototype = Object.create(Error.prototype); SyntaxError.prototype.constructor = SyntaxError; function ReferenceError(msg) { var self = (this instanceof ReferenceError) ? this : Object.create(ReferenceError.prototype); self.name = 'ReferenceError'; self.message = msg !== undefined ? msg : ''; self.stack = ''; return self; } ReferenceError.prototype = Object.create(Error.prototype); ReferenceError.prototype.constructor = ReferenceError; function URIError(msg) { var self = (this instanceof URIError) ? this : Object.create(URIError.prototype); self.name = 'URIError'; self.message = msg !== undefined ? msg : ''; self.stack = ''; return self; } URIError.prototype = Object.create(Error.prototype); URIError.prototype.constructor = URIError; function EvalError(msg) { var self = (this instanceof EvalError) ? this : Object.create(EvalError.prototype); self.name = 'EvalError'; self.message = msg !== undefined ? msg : ''; self.stack = ''; return self; } EvalError.prototype = Object.create(Error.prototype); EvalError.prototype.constructor = EvalError; Error.prototype.toString = function() { var name = this.name !== undefined ? this.name : 'Error'; var msg = this.message !== undefined ? this.message : ''; if (name === '') return msg; if (msg === '') return name; return name + ': ' + msg; }; this.Error = Error; this.TypeError = TypeError; this.RangeError = RangeError; this.SyntaxError = SyntaxError; this.ReferenceError = ReferenceError; this.URIError = URIError; this.EvalError = EvalError; return Error; })())""")
    for name in [ "Error"; "TypeError"; "RangeError"; "SyntaxError"; "ReferenceError"; "URIError"; "EvalError" ] do
        let bits = NetRuntime.getGlobalProperty name
        if bits <> 0L && bits <> int64 jsUndefined then
            publishGlobal name bits
    for name in [ "Error"; "TypeError"; "RangeError"; "SyntaxError"; "ReferenceError"; "URIError"; "EvalError" ] do
        let bits = resolvePrototypeTarget (GlobalBinding name)
        if bits <> 0L then setPrototypeBits bits functionProto

    let iteratorResultObject (valueBits: int64) (doneBits: int64) =
        defineObjectRaw {
            DebugName = Some "IteratorResult"
            Prototype = Some objectProto
            SlotCapacity = Some 4
            Properties = [
                { Name = "value"; Value = valueBits; Flags = PropertyFlags.data }
                { Name = "done"; Value = doneBits; Flags = PropertyFlags.data }
            ]
        }

    let arrayLengthBits (arrBits: int64) =
        let arrPtr = objectPtrFromVal arrBits |> resolveForwardedPtr
        let headerTag = int64 (Marshal.ReadInt32(arrPtr)) &&& 0xFFL
        if headerTag = int64 HeapTag.Array then
            (Marshal.ReadInt32(arrPtr) >>> 16) &&& 0xFFFF
        else
            let lenBits = Js.Runtime.NetRuntime.getNamedProperty arrBits "length"
            let lenRaw = int32 lenBits
            if Js.Value.Tagged.isSmi lenRaw then lenRaw >>> 3 else 0

    let arrayIndexBits (arrBits: int64) (idx: int) =
        let arrPtr = objectPtrFromVal arrBits |> resolveForwardedPtr
        let headerTag = int64 (Marshal.ReadInt32(arrPtr)) &&& 0xFFL
        if headerTag = int64 HeapTag.Array then
            let len = (Marshal.ReadInt32(arrPtr) >>> 16) &&& 0xFFFF
            if idx >= 0 && idx < len then
                int64 (Marshal.ReadInt32(arrPtr + nativeint (8 + idx * 4)))
                |> Js.Runtime.NetRuntime.normalizeForwardedHeapValue
            else
                int64 jsUndefined
        else
            Js.Runtime.Builtins.obj_get_by_val arrBits (int64 (mkSmi idx))

    let arraySetIndexBits (arrBits: int64) (idx: int) (valueBits: int64) =
        let arrPtr = objectPtrFromVal arrBits |> resolveForwardedPtr
        let headerTag = int64 (Marshal.ReadInt32(arrPtr)) &&& 0xFFL
        if headerTag = int64 HeapTag.Array then
            let len = (Marshal.ReadInt32(arrPtr) >>> 16) &&& 0xFFFF
            if idx >= 0 && idx < len then
                Marshal.WriteInt32(arrPtr + nativeint (8 + idx * 4), int32 valueBits)
            else
                invalidArg "idx" "arraySetIndexBits requires an in-bounds index"
        else
            Js.Runtime.Builtins.obj_set_by_val arrBits (int64 (mkSmi idx)) valueBits |> ignore

    let arrayRemoveIndexBits (arrBits: int64) (idx: int) =
        let arrPtr = objectPtrFromVal arrBits |> resolveForwardedPtr
        let header = Marshal.ReadInt32(arrPtr)
        let headerTag = int64 header &&& 0xFFL
        if headerTag = int64 HeapTag.Array then
            let len = (header >>> 16) &&& 0xFFFF
            if idx >= 0 && idx < len then
                for j = idx to len - 2 do
                    let nextValue = Marshal.ReadInt32(arrPtr + nativeint (8 + (j + 1) * 4))
                    Marshal.WriteInt32(arrPtr + nativeint (8 + j * 4), nextValue)
                Marshal.WriteInt32(arrPtr + nativeint (8 + (len - 1) * 4), int32 jsUndefined)
                Marshal.WriteInt32(arrPtr, (header &&& 0x0000FFFF) ||| ((len - 1) <<< 16))
        else
            // Temporary shared-runtime fallback for non-packed array objects.
            // WeakMap storage is allocated as packed arrays by this runtime.
            Js.Runtime.Builtins.obj_set_by_val arrBits (int64 (mkSmi idx)) (int64 jsUndefined) |> ignore

    let sameValueZeroBits (leftBits: int64) (rightBits: int64) =
        let leftBits = Js.Runtime.NetRuntime.normalizeForwardedHeapValue leftBits
        let rightBits = Js.Runtime.NetRuntime.normalizeForwardedHeapValue rightBits
        if leftBits = rightBits then true
        else
            let left = JsValue.FromBits(int32 leftBits)
            let right = JsValue.FromBits(int32 rightBits)
            left.IsNumber && right.IsNumber && Double.IsNaN(left.AsDouble) && Double.IsNaN(right.AsDouble)

    let defineIteratorIdentityMethod (iterBitsRef: int64 ref) =
        defineMethodValue jit "iterator.@@1" (fun _ _ -> !iterBitsRef)

    let defineSetIteratorMethod (targetBits: int64) (name: string) (project: int64 -> int64) =
        defineMethodProperty jit targetBits name PropertyFlags.method_ (fun thisBits _ ->
            let sourceBits = Js.Runtime.NetRuntime.normalizeForwardedHeapValue thisBits
            let mutable idx = 0
            let iterBitsRef = ref 0L
            let nextBits =
                defineMethodValue jit (sprintf "Set.%s.next" name) (fun _ _ ->
                    let itemsBits =
                        Js.Runtime.NetRuntime.tryGetHiddenSlot sourceBits Js.Runtime.NetRuntime.HiddenSlot.SetItems
                        |> Js.Runtime.NetRuntime.normalizeForwardedHeapValue
                    let len = arrayLengthBits itemsBits
                    if idx < len then
                        let valueBits = arrayIndexBits itemsBits idx |> project
                        idx <- idx + 1
                        iteratorResultObject valueBits (int64 jsFalse)
                    else
                        iteratorResultObject (int64 jsUndefined) (int64 jsTrue))
            let iterBits =
                defineObjectRaw {
                    DebugName = Some (sprintf "Set.%s.Iterator" name)
                    Prototype = Some objectProto
                    SlotCapacity = Some 4
                    Properties = []
                }
            iterBitsRef := iterBits
            defineProperty iterBits { Name = "next"; Value = nextBits; Flags = PropertyFlags.method_ }
            defineProperty iterBits { Name = "@@1"; Value = defineIteratorIdentityMethod iterBitsRef; Flags = PropertyFlags.method_ }
            iterBits)

    let defineMapIteratorMethod (targetBits: int64) (name: string) (project: int64 -> int64 -> int64) =
        defineMethodProperty jit targetBits name PropertyFlags.method_ (fun thisBits _ ->
            let sourceBits = Js.Runtime.NetRuntime.normalizeForwardedHeapValue thisBits
            let mutable idx = 0
            let iterBitsRef = ref 0L
            let nextBits =
                defineMethodValue jit (sprintf "Map.%s.next" name) (fun _ _ ->
                    let keysBits =
                        Js.Runtime.NetRuntime.tryGetHiddenSlot sourceBits Js.Runtime.NetRuntime.HiddenSlot.MapKeys
                        |> Js.Runtime.NetRuntime.normalizeForwardedHeapValue
                    let valsBits =
                        Js.Runtime.NetRuntime.tryGetHiddenSlot sourceBits Js.Runtime.NetRuntime.HiddenSlot.MapValues
                        |> Js.Runtime.NetRuntime.normalizeForwardedHeapValue
                    let len = arrayLengthBits keysBits
                    if idx < len then
                        let keyBits = arrayIndexBits keysBits idx
                        let valueBits = arrayIndexBits valsBits idx
                        idx <- idx + 1
                        iteratorResultObject (project keyBits valueBits) (int64 jsFalse)
                    else
                        iteratorResultObject (int64 jsUndefined) (int64 jsTrue))
            let iterBits =
                defineObjectRaw {
                    DebugName = Some (sprintf "Map.%s.Iterator" name)
                    Prototype = Some objectProto
                    SlotCapacity = Some 4
                    Properties = []
                }
            iterBitsRef := iterBits
            defineProperty iterBits { Name = "next"; Value = nextBits; Flags = PropertyFlags.method_ }
            defineProperty iterBits { Name = "@@1"; Value = defineIteratorIdentityMethod iterBitsRef; Flags = PropertyFlags.method_ }
            iterBits)

    let arrayIteratorIdentityBits =
        defineMethodValue jit "Array.iterator.@@1" (fun thisBits _ ->
            Js.Runtime.NetRuntime.normalizeForwardedHeapValue thisBits)

    let arrayIteratorNextBits =
        defineMethodValue jit "Array.iterator.next" (fun thisBits _ ->
            let iterBits = Js.Runtime.NetRuntime.normalizeForwardedHeapValue thisBits
            let sourceBits =
                Js.Runtime.NetRuntime.tryGetHiddenSlot iterBits Js.Runtime.NetRuntime.HiddenSlot.IteratorSource
                |> Js.Runtime.NetRuntime.normalizeForwardedHeapValue
            let idxBits =
                Js.Runtime.NetRuntime.tryGetHiddenSlot iterBits Js.Runtime.NetRuntime.HiddenSlot.IteratorIndex
                |> Js.Runtime.NetRuntime.normalizeForwardedHeapValue
            let idx =
                let v = JsValue.FromBits(int32 idxBits)
                if v.IsSmi then int (idxBits >>> 3)
                elif v.IsInt32 then v.ToInt32()
                else 0
            let len = arrayLengthBits sourceBits
            if idx < len then
                let valueBits = arrayIndexBits sourceBits idx
                Js.Runtime.NetRuntime.setHiddenSlot iterBits Js.Runtime.NetRuntime.HiddenSlot.IteratorIndex (int64 (mkSmi (idx + 1)))
                iteratorResultObject valueBits (int64 jsFalse)
            else
                iteratorResultObject (int64 jsUndefined) (int64 jsTrue))

    let defineArrayValueIteratorMethod (targetBits: int64) (name: string) =
        defineMethodProperty jit targetBits name PropertyFlags.method_ (fun thisBits _ ->
            let sourceBits = Js.Runtime.NetRuntime.normalizeForwardedHeapValue thisBits
            let iterBits =
                defineObjectRaw {
                    DebugName = Some (sprintf "Array.%s.Iterator" name)
                    Prototype = Some objectProto
                    SlotCapacity = Some 4
                    Properties = []
                }
            Js.Runtime.NetRuntime.setHiddenSlot iterBits Js.Runtime.NetRuntime.HiddenSlot.IteratorSource sourceBits
            Js.Runtime.NetRuntime.setHiddenSlot iterBits Js.Runtime.NetRuntime.HiddenSlot.IteratorIndex (int64 (mkSmi 0))
            defineProperty iterBits { Name = "next"; Value = arrayIteratorNextBits; Flags = PropertyFlags.method_ }
            defineProperty iterBits { Name = "@@1"; Value = arrayIteratorIdentityBits; Flags = PropertyFlags.method_ }
            iterBits)
    // Provide the actual iterable protocol entry point on arrays. The older
    // registered prototype layer exposes array helpers, but without this live
    // shared-prototype iterator transpiled helpers fall back to array-like
    // wrappers under baseline runtime-exec.
    ignore (defineArrayValueIteratorMethod arrayProto "@@1")

    let mapProto =
        defineObjectRaw {
            DebugName = Some "Map.prototype"
            Prototype = Some objectProto
            SlotCapacity = Some 16
            Properties = []
        }

    let mutable mapCtorBits = 0L
    let mapCtor =
        defineMethodValue jit "Map" (fun thisBits args ->
            let raw = int32 thisBits
            let target =
                if Js.Value.Tagged.isHeap raw && int (Js.Value.Tagged.readHeapTagVal raw) <> int HeapTag.Function then
                    thisBits
                else
                    defineObjectRaw {
                        DebugName = Some "Map"
                        Prototype = Some mapProto
                        SlotCapacity = Some 8
                        Properties = []
                    }
            let keysBits = arrayValue [||]
            let valsBits = arrayValue [||]
            setPrototypeBits target mapProto
            Js.Runtime.NetRuntime.setHiddenSlot target Js.Runtime.NetRuntime.HiddenSlot.MapKeys keysBits
            Js.Runtime.NetRuntime.setHiddenSlot target Js.Runtime.NetRuntime.HiddenSlot.MapValues valsBits
            defineProperty target { Name = "size"; Value = int64 (mkSmi 0); Flags = PropertyFlags.data }
            if args.Length > 0 then
                let initBits = Js.Runtime.NetRuntime.normalizeForwardedHeapValue args[0]
                let initVal = JsValue.FromBits(int32 initBits)
                if initVal.IsArray then
                    let len = arrayLengthBits initBits
                    for i = 0 to len - 1 do
                        let entryBits = arrayIndexBits initBits i |> Js.Runtime.NetRuntime.normalizeForwardedHeapValue
                        if JsValue.FromBits(int32 entryBits).IsArray then
                            let keyBits = arrayIndexBits entryBits 0 |> Js.Runtime.NetRuntime.normalizeForwardedHeapValue
                            let valueBits = arrayIndexBits entryBits 1 |> Js.Runtime.NetRuntime.normalizeForwardedHeapValue
                            ignore (arrayPushValue keysBits keyBits)
                            ignore (arrayPushValue valsBits valueBits)
                    defineProperty target { Name = "size"; Value = int64 (mkSmi (arrayLengthBits keysBits)); Flags = PropertyFlags.data }
            target)
    mapCtorBits <- mapCtor
    publishGlobal "Map" mapCtor
    publishGlobal "__MapCtor" mapCtor
    setPrototypeBits mapCtor functionProto
    linkConstructorAndPrototype mapCtor mapProto
    ignore (defineMethodProperty jit mapProto "set" PropertyFlags.method_ (fun thisBits args ->
        let keyBits = if args.Length > 0 then args[0] |> Js.Runtime.NetRuntime.normalizeForwardedHeapValue else int64 jsUndefined
        let valueBits = if args.Length > 1 then args[1] |> Js.Runtime.NetRuntime.normalizeForwardedHeapValue else int64 jsUndefined
        let keysBits = Js.Runtime.NetRuntime.tryGetHiddenSlot thisBits Js.Runtime.NetRuntime.HiddenSlot.MapKeys |> Js.Runtime.NetRuntime.normalizeForwardedHeapValue
        let valsBits = Js.Runtime.NetRuntime.tryGetHiddenSlot thisBits Js.Runtime.NetRuntime.HiddenSlot.MapValues |> Js.Runtime.NetRuntime.normalizeForwardedHeapValue
        let len = arrayLengthBits keysBits
        let mutable found = false
        let mutable i = 0
        while i < len && not found do
            let existing = arrayIndexBits keysBits i
            if sameValueZeroBits existing keyBits then
                arraySetIndexBits valsBits i valueBits
                found <- true
            i <- i + 1
        if not found then
            ignore (arrayPushValue keysBits keyBits)
            ignore (arrayPushValue valsBits valueBits)
        defineProperty thisBits { Name = "size"; Value = int64 (mkSmi (arrayLengthBits keysBits)); Flags = PropertyFlags.data }
        thisBits))
    ignore (defineMethodProperty jit mapProto "get" PropertyFlags.method_ (fun thisBits args ->
        let keyBits = if args.Length > 0 then args[0] |> Js.Runtime.NetRuntime.normalizeForwardedHeapValue else int64 jsUndefined
        let keysBits = Js.Runtime.NetRuntime.tryGetHiddenSlot thisBits Js.Runtime.NetRuntime.HiddenSlot.MapKeys |> Js.Runtime.NetRuntime.normalizeForwardedHeapValue
        let valsBits = Js.Runtime.NetRuntime.tryGetHiddenSlot thisBits Js.Runtime.NetRuntime.HiddenSlot.MapValues |> Js.Runtime.NetRuntime.normalizeForwardedHeapValue
        let len = arrayLengthBits keysBits
        let mutable result = int64 jsUndefined
        let mutable i = 0
        let mutable found = false
        while i < len && not found do
            if sameValueZeroBits (arrayIndexBits keysBits i) keyBits then
                result <- arrayIndexBits valsBits i |> Js.Runtime.NetRuntime.normalizeForwardedHeapValue
                found <- true
            i <- i + 1
        result))
    ignore (defineMethodProperty jit mapProto "has" PropertyFlags.method_ (fun thisBits args ->
        let keyBits = if args.Length > 0 then args[0] |> Js.Runtime.NetRuntime.normalizeForwardedHeapValue else int64 jsUndefined
        let keysBits = Js.Runtime.NetRuntime.tryGetHiddenSlot thisBits Js.Runtime.NetRuntime.HiddenSlot.MapKeys |> Js.Runtime.NetRuntime.normalizeForwardedHeapValue
        let len = arrayLengthBits keysBits
        let mutable found = false
        let mutable i = 0
        while i < len && not found do
            if sameValueZeroBits (arrayIndexBits keysBits i) keyBits then found <- true
            i <- i + 1
        if found then int64 jsTrue else int64 jsFalse))
    ignore (defineMethodProperty jit mapProto "delete" PropertyFlags.method_ (fun thisBits args ->
        let keyBits = if args.Length > 0 then args[0] |> Js.Runtime.NetRuntime.normalizeForwardedHeapValue else int64 jsUndefined
        let keysBits = Js.Runtime.NetRuntime.tryGetHiddenSlot thisBits Js.Runtime.NetRuntime.HiddenSlot.MapKeys |> Js.Runtime.NetRuntime.normalizeForwardedHeapValue
        let valsBits = Js.Runtime.NetRuntime.tryGetHiddenSlot thisBits Js.Runtime.NetRuntime.HiddenSlot.MapValues |> Js.Runtime.NetRuntime.normalizeForwardedHeapValue
        let len = arrayLengthBits keysBits
        let mutable found = false
        let mutable i = 0
        while i < len && not found do
            if sameValueZeroBits (arrayIndexBits keysBits i) keyBits then
                arrayRemoveIndexBits keysBits i
                arrayRemoveIndexBits valsBits i
                found <- true
            i <- i + 1
        if found then
            defineProperty thisBits { Name = "size"; Value = int64 (mkSmi (arrayLengthBits keysBits)); Flags = PropertyFlags.data }
            int64 jsTrue
        else int64 jsFalse))
    ignore (defineMethodProperty jit mapProto "forEach" PropertyFlags.method_ (fun thisBits args ->
        let callbackBits = if args.Length > 0 then args[0] |> Js.Runtime.NetRuntime.normalizeForwardedHeapValue else int64 jsUndefined
        let thisArg = if args.Length > 1 then args[1] |> Js.Runtime.NetRuntime.normalizeForwardedHeapValue else int64 jsUndefined
        let keysBits = Js.Runtime.NetRuntime.tryGetHiddenSlot thisBits Js.Runtime.NetRuntime.HiddenSlot.MapKeys |> Js.Runtime.NetRuntime.normalizeForwardedHeapValue
        let valsBits = Js.Runtime.NetRuntime.tryGetHiddenSlot thisBits Js.Runtime.NetRuntime.HiddenSlot.MapValues |> Js.Runtime.NetRuntime.normalizeForwardedHeapValue
        let len = arrayLengthBits keysBits
        let callArgsBits = arrayValue [| int64 jsUndefined; int64 jsUndefined; thisBits |]
        for i = 0 to len - 1 do
            arraySetIndexBits callArgsBits 0 (arrayIndexBits valsBits i)
            arraySetIndexBits callArgsBits 1 (arrayIndexBits keysBits i)
            Js.Compile.Compile.invokeFnApplyManaged jit callbackBits thisArg callArgsBits |> ignore
        int64 jsUndefined))
    ignore (defineMapIteratorMethod mapProto "entries" (fun keyBits valueBits -> arrayValue [| keyBits; valueBits |]))
    ignore (defineMethodProperty jit mapProto "@@1" PropertyFlags.method_ (fun thisBits _ ->
        let entriesBits = Js.Runtime.NetRuntime.getNamedProperty thisBits "entries"
        let noArgs = arrayValue [||]
        Js.Compile.Compile.invokeFnApplyManaged jit entriesBits thisBits noArgs))
    ignore (defineMapIteratorMethod mapProto "keys" (fun keyBits _ -> keyBits))
    ignore (defineMapIteratorMethod mapProto "values" (fun _ valueBits -> valueBits))
    ignore (defineMethodProperty jit mapProto "clear" PropertyFlags.method_ (fun thisBits _ ->
        Js.Runtime.NetRuntime.setHiddenSlot thisBits Js.Runtime.NetRuntime.HiddenSlot.MapKeys (arrayValue [||])
        Js.Runtime.NetRuntime.setHiddenSlot thisBits Js.Runtime.NetRuntime.HiddenSlot.MapValues (arrayValue [||])
        defineProperty thisBits { Name = "size"; Value = int64 (mkSmi 0); Flags = PropertyFlags.data }
        int64 jsUndefined))

    let setProto =
        defineObjectRaw {
            DebugName = Some "Set.prototype"
            Prototype = Some objectProto
            SlotCapacity = Some 16
            Properties = []
        }

    let mutable setCtorBits = 0L
    let setCtor =
        defineMethodValue jit "Set" (fun thisBits args ->
            // TODO(shared-runtime):
            // Set constructor/prototype equivalence is not robust yet.
            // The intended model is:
            // - this constructor publishes one live prototype object
            // - prototype mutations below persist on that object
            // - constructed instances inherit those methods through the normal
            //   shared object/prototype path used by both baseline and optimized execution.
            // Current bridge-side Set repair exists only until this shared path
            // is made semantically robust.
            // Strategy note:
            // QuoteLang/runtime-defined constructors and prototypes here are the
            // canonical semantic surface both baseline-v2 and the optimizing
            // path should consume. Tighten callers against this layer instead of
            // cloning more semantics elsewhere.
            let raw = int32 thisBits
            let target =
                if Js.Value.Tagged.isHeap raw && int (Js.Value.Tagged.readHeapTagVal raw) <> int HeapTag.Function then
                    thisBits
                else
                    defineObjectRaw {
                        DebugName = Some "Set"
                        Prototype = Some setProto
                        SlotCapacity = Some 8
                        Properties = []
                    }
            let itemsBits = arrayValue [||]
            setPrototypeBits target setProto
            Js.Runtime.NetRuntime.setHiddenSlot target Js.Runtime.NetRuntime.HiddenSlot.SetItems itemsBits
            defineProperty target { Name = "size"; Value = int64 (mkSmi 0); Flags = PropertyFlags.data }
            if args.Length > 0 then
                let initBits = Js.Runtime.NetRuntime.normalizeForwardedHeapValue args[0]
                let initVal = JsValue.FromBits(int32 initBits)
                if initVal.IsArray then
                    let len = arrayLengthBits initBits
                    for i = 0 to len - 1 do
                        let valueBits = arrayIndexBits initBits i |> Js.Runtime.NetRuntime.normalizeForwardedHeapValue
                        ignore (arrayPushValue itemsBits valueBits)
                    defineProperty target { Name = "size"; Value = int64 (mkSmi (arrayLengthBits itemsBits)); Flags = PropertyFlags.data }
            target)
    setCtorBits <- setCtor
    publishGlobal "Set" setCtor
    publishGlobal "__SetCtor" setCtor
    setPrototypeBits setCtor functionProto
    linkConstructorAndPrototype setCtor setProto
    ignore (defineMethodProperty jit setProto "add" PropertyFlags.method_ (fun thisBits args ->
        let valueBits = if args.Length > 0 then args[0] |> Js.Runtime.NetRuntime.normalizeForwardedHeapValue else int64 jsUndefined
        let itemsBits = Js.Runtime.NetRuntime.tryGetHiddenSlot thisBits Js.Runtime.NetRuntime.HiddenSlot.SetItems |> Js.Runtime.NetRuntime.normalizeForwardedHeapValue
        let len = arrayLengthBits itemsBits
        let mutable found = false
        let mutable i = 0
        while i < len && not found do
            if sameValueZeroBits (arrayIndexBits itemsBits i) valueBits then found <- true
            i <- i + 1
        if not found then
            ignore (arrayPushValue itemsBits valueBits)
            defineProperty thisBits { Name = "size"; Value = int64 (mkSmi (arrayLengthBits itemsBits)); Flags = PropertyFlags.data }
        thisBits))
    ignore (defineMethodProperty jit setProto "has" PropertyFlags.method_ (fun thisBits args ->
        let valueBits = if args.Length > 0 then args[0] |> Js.Runtime.NetRuntime.normalizeForwardedHeapValue else int64 jsUndefined
        let itemsBits = Js.Runtime.NetRuntime.tryGetHiddenSlot thisBits Js.Runtime.NetRuntime.HiddenSlot.SetItems |> Js.Runtime.NetRuntime.normalizeForwardedHeapValue
        let len = arrayLengthBits itemsBits
        let mutable found = false
        let mutable i = 0
        while i < len && not found do
            if sameValueZeroBits (arrayIndexBits itemsBits i) valueBits then found <- true
            i <- i + 1
        if found then int64 jsTrue else int64 jsFalse))
    ignore (defineMethodProperty jit setProto "delete" PropertyFlags.method_ (fun thisBits args ->
        let valueBits = if args.Length > 0 then args[0] |> Js.Runtime.NetRuntime.normalizeForwardedHeapValue else int64 jsUndefined
        let itemsBits = Js.Runtime.NetRuntime.tryGetHiddenSlot thisBits Js.Runtime.NetRuntime.HiddenSlot.SetItems |> Js.Runtime.NetRuntime.normalizeForwardedHeapValue
        let len = arrayLengthBits itemsBits
        let mutable found = false
        let mutable i = 0
        while i < len && not found do
            if sameValueZeroBits (arrayIndexBits itemsBits i) valueBits then
                arrayRemoveIndexBits itemsBits i
                found <- true
            i <- i + 1
        if found then
            defineProperty thisBits { Name = "size"; Value = int64 (mkSmi (arrayLengthBits itemsBits)); Flags = PropertyFlags.data }
            int64 jsTrue
        else int64 jsFalse))
    ignore (defineMethodProperty jit setProto "forEach" PropertyFlags.method_ (fun thisBits args ->
        let callbackBits = if args.Length > 0 then args[0] |> Js.Runtime.NetRuntime.normalizeForwardedHeapValue else int64 jsUndefined
        let thisArg = if args.Length > 1 then args[1] |> Js.Runtime.NetRuntime.normalizeForwardedHeapValue else int64 jsUndefined
        let itemsBits = Js.Runtime.NetRuntime.tryGetHiddenSlot thisBits Js.Runtime.NetRuntime.HiddenSlot.SetItems |> Js.Runtime.NetRuntime.normalizeForwardedHeapValue
        let len = arrayLengthBits itemsBits
        let callArgsBits = arrayValue [| int64 jsUndefined; int64 jsUndefined; thisBits |]
        for i = 0 to len - 1 do
            let valueBits = arrayIndexBits itemsBits i
            arraySetIndexBits callArgsBits 0 valueBits
            arraySetIndexBits callArgsBits 1 valueBits
            Js.Compile.Compile.invokeFnApplyManaged jit callbackBits thisArg callArgsBits |> ignore
        int64 jsUndefined))
    ignore (defineSetIteratorMethod setProto "values" id)
    ignore (defineMethodProperty jit setProto "keys" PropertyFlags.method_ (fun thisBits _ ->
        let valuesBits = Js.Runtime.NetRuntime.getNamedProperty thisBits "values"
        let noArgs = arrayValue [||]
        Js.Compile.Compile.invokeFnApplyManaged jit valuesBits thisBits noArgs))
    ignore (defineSetIteratorMethod setProto "entries" (fun valueBits -> arrayValue [| valueBits; valueBits |]))
    ignore (defineMethodProperty jit setProto "@@1" PropertyFlags.method_ (fun thisBits _ ->
        let valuesBits = Js.Runtime.NetRuntime.getNamedProperty thisBits "values"
        let noArgs = arrayValue [||]
        Js.Compile.Compile.invokeFnApplyManaged jit valuesBits thisBits noArgs))
    ignore (defineMethodProperty jit setProto "clear" PropertyFlags.method_ (fun thisBits _ ->
        Js.Runtime.NetRuntime.setHiddenSlot thisBits Js.Runtime.NetRuntime.HiddenSlot.SetItems (arrayValue [||])
        defineProperty thisBits { Name = "size"; Value = int64 (mkSmi 0); Flags = PropertyFlags.data }
        int64 jsUndefined))

    let weakMapProto =
        defineObjectRaw {
            DebugName = Some "WeakMap.prototype"
            Prototype = Some objectProto
            SlotCapacity = Some 12
            Properties = []
        }

    let mutable weakMapCtorBits = 0L
    let weakMapCtor =
        defineMethodValue jit "WeakMap" (fun thisBits args ->
            let raw = int32 thisBits
            let target =
                if Js.Value.Tagged.isHeap raw && int (Js.Value.Tagged.readHeapTagVal raw) <> int HeapTag.Function then
                    thisBits
                else
                    defineObjectRaw {
                        DebugName = Some "WeakMap"
                        Prototype = Some weakMapProto
                        SlotCapacity = Some 8
                        Properties = []
                    }
            let keysBits = arrayValue [||]
            let valsBits = arrayValue [||]
            setPrototypeBits target weakMapProto
            Js.Runtime.NetRuntime.setHiddenSlot target Js.Runtime.NetRuntime.HiddenSlot.WeakMapKeys keysBits
            Js.Runtime.NetRuntime.setHiddenSlot target Js.Runtime.NetRuntime.HiddenSlot.WeakMapValues valsBits
            Js.Runtime.NetRuntime.initWeakMapNativeStore target
            if args.Length > 0 then
                let initBits = Js.Runtime.NetRuntime.normalizeForwardedHeapValue args[0]
                let initVal = JsValue.FromBits(int32 initBits)
                if initVal.IsArray then
                    let len = arrayLengthBits initBits
                    for i = 0 to len - 1 do
                        let entryBits = arrayIndexBits initBits i |> Js.Runtime.NetRuntime.normalizeForwardedHeapValue
                        if JsValue.FromBits(int32 entryBits).IsArray then
                            let keyBits = arrayIndexBits entryBits 0 |> Js.Runtime.NetRuntime.normalizeForwardedHeapValue
                            let valueBits = arrayIndexBits entryBits 1 |> Js.Runtime.NetRuntime.normalizeForwardedHeapValue
                            ignore (arrayPushValue keysBits keyBits)
                            ignore (arrayPushValue valsBits valueBits)
                            ignore (Js.Runtime.NetRuntime.tryWeakMapNativeSet target keyBits valueBits)
            target)
    weakMapCtorBits <- weakMapCtor
    publishGlobal "WeakMap" weakMapCtor
    publishGlobal "__WeakMapCtor" weakMapCtor
    setPrototypeBits weakMapCtor functionProto
    linkConstructorAndPrototype weakMapCtor weakMapProto
    let weakMapSetBits =
        defineMethodProperty jit weakMapProto "set" PropertyFlags.method_ (fun thisBits args ->
        let keyBits = if args.Length > 0 then args[0] |> Js.Runtime.NetRuntime.normalizeForwardedHeapValue else int64 jsUndefined
        let valueBits = if args.Length > 1 then args[1] |> Js.Runtime.NetRuntime.normalizeForwardedHeapValue else int64 jsUndefined
        let keysBits = Js.Runtime.NetRuntime.tryGetHiddenSlot thisBits Js.Runtime.NetRuntime.HiddenSlot.WeakMapKeys |> Js.Runtime.NetRuntime.normalizeForwardedHeapValue
        let valsBits = Js.Runtime.NetRuntime.tryGetHiddenSlot thisBits Js.Runtime.NetRuntime.HiddenSlot.WeakMapValues |> Js.Runtime.NetRuntime.normalizeForwardedHeapValue
        let traceWeakMap = System.Environment.GetEnvironmentVariable("JS_TRACE_WEAKMAP") = "1"
        match Js.Runtime.NetRuntime.tryWeakMapNativeSet thisBits keyBits valueBits with
        | true -> thisBits
        | false ->
            if traceWeakMap then
                eprintfn "[weakmap-set] this=%d keys=%d vals=%d beforeLen=%d key=%d value=%d"
                    thisBits keysBits valsBits (arrayLengthBits keysBits) keyBits valueBits
            let len = arrayLengthBits keysBits
            let mutable found = false
            let mutable i = 0
            while i < len && not found do
                let existingKey = arrayIndexBits keysBits i |> Js.Runtime.NetRuntime.normalizeForwardedHeapValue
                if existingKey = keyBits then
                    arraySetIndexBits valsBits i valueBits
                    found <- true
                i <- i + 1
            if not found then
                ignore (arrayPushValue keysBits keyBits)
                ignore (arrayPushValue valsBits valueBits)
            if traceWeakMap then
                eprintfn "[weakmap-set] afterLen=%d ret=%d"
                    (arrayLengthBits keysBits)
                    thisBits
            thisBits)
    let weakMapGetBits =
        defineMethodProperty jit weakMapProto "get" PropertyFlags.method_ (fun thisBits args ->
        let keyBits = if args.Length > 0 then args[0] |> Js.Runtime.NetRuntime.normalizeForwardedHeapValue else int64 jsUndefined
        let keysBits = Js.Runtime.NetRuntime.tryGetHiddenSlot thisBits Js.Runtime.NetRuntime.HiddenSlot.WeakMapKeys |> Js.Runtime.NetRuntime.normalizeForwardedHeapValue
        let valsBits = Js.Runtime.NetRuntime.tryGetHiddenSlot thisBits Js.Runtime.NetRuntime.HiddenSlot.WeakMapValues |> Js.Runtime.NetRuntime.normalizeForwardedHeapValue
        let traceWeakMap = System.Environment.GetEnvironmentVariable("JS_TRACE_WEAKMAP") = "1"
        match Js.Runtime.NetRuntime.tryWeakMapNativeGet thisBits keyBits with
        | Some resultBits -> resultBits
        | None ->
            let len = arrayLengthBits keysBits
            let mutable resultBits = int64 jsUndefined
            let mutable i = 0
            while i < len && resultBits = int64 jsUndefined do
                let existingKey = arrayIndexBits keysBits i |> Js.Runtime.NetRuntime.normalizeForwardedHeapValue
                if existingKey = keyBits then
                    resultBits <- arrayIndexBits valsBits i |> Js.Runtime.NetRuntime.normalizeForwardedHeapValue
                i <- i + 1
            if traceWeakMap then
                eprintfn "[weakmap-get] this=%d keys=%d len=%d key=%d result=%d"
                    thisBits keysBits len keyBits resultBits
            resultBits)
    let weakMapHasBits =
        defineMethodProperty jit weakMapProto "has" PropertyFlags.method_ (fun thisBits args ->
        let keyBits = if args.Length > 0 then args[0] |> Js.Runtime.NetRuntime.normalizeForwardedHeapValue else int64 jsUndefined
        let keysBits = Js.Runtime.NetRuntime.tryGetHiddenSlot thisBits Js.Runtime.NetRuntime.HiddenSlot.WeakMapKeys |> Js.Runtime.NetRuntime.normalizeForwardedHeapValue
        let traceWeakMap = System.Environment.GetEnvironmentVariable("JS_TRACE_WEAKMAP") = "1"
        match Js.Runtime.NetRuntime.tryWeakMapNativeHas thisBits keyBits with
        | Some found -> if found then int64 jsTrue else int64 jsFalse
        | None ->
            let len = arrayLengthBits keysBits
            let mutable found = false
            let mutable i = 0
            while i < len && not found do
                let existingKey = arrayIndexBits keysBits i |> Js.Runtime.NetRuntime.normalizeForwardedHeapValue
                if existingKey = keyBits then found <- true
                i <- i + 1
            if traceWeakMap then
                eprintfn "[weakmap-has] this=%d keys=%d len=%d key=%d found=%b"
                    thisBits keysBits len keyBits found
            if found then int64 jsTrue else int64 jsFalse)
    publishGlobal "__WeakMapSetFn" weakMapSetBits
    publishGlobal "__WeakMapGetFn" weakMapGetBits
    publishGlobal "__WeakMapHasFn" weakMapHasBits
    ignore (defineMethodProperty jit weakMapProto "delete" PropertyFlags.method_ (fun thisBits args ->
        let keyBits = if args.Length > 0 then args[0] |> Js.Runtime.NetRuntime.normalizeForwardedHeapValue else int64 jsUndefined
        match Js.Runtime.NetRuntime.tryWeakMapNativeDelete thisBits keyBits with
        | Some deleted -> if deleted then int64 jsTrue else int64 jsFalse
        | None ->
            let keysBits = Js.Runtime.NetRuntime.tryGetHiddenSlot thisBits Js.Runtime.NetRuntime.HiddenSlot.WeakMapKeys |> Js.Runtime.NetRuntime.normalizeForwardedHeapValue
            let valsBits = Js.Runtime.NetRuntime.tryGetHiddenSlot thisBits Js.Runtime.NetRuntime.HiddenSlot.WeakMapValues |> Js.Runtime.NetRuntime.normalizeForwardedHeapValue
            let len = arrayLengthBits keysBits
            let mutable found = false
            let mutable i = 0
            while i < len && not found do
                let existingKey = arrayIndexBits keysBits i |> Js.Runtime.NetRuntime.normalizeForwardedHeapValue
                if existingKey = keyBits then
                    arrayRemoveIndexBits keysBits i
                    arrayRemoveIndexBits valsBits i
                    found <- true
                i <- i + 1
            if found then int64 jsTrue else int64 jsFalse))

    let weakSetProto =
        defineObjectRaw {
            DebugName = Some "WeakSet.prototype"
            Prototype = Some objectProto
            SlotCapacity = Some 12
            Properties = []
        }

    let mutable weakSetCtorBits = 0L
    let weakSetCtor =
        defineMethodValue jit "WeakSet" (fun thisBits _args ->
            let raw = int32 thisBits
            let target =
                if Js.Value.Tagged.isHeap raw && int (Js.Value.Tagged.readHeapTagVal raw) <> int HeapTag.Function then
                    thisBits
                else
                    defineObjectRaw {
                        DebugName = Some "WeakSet"
                        Prototype = Some weakSetProto
                        SlotCapacity = Some 8
                        Properties = []
                    }
            setPrototypeBits target weakSetProto
            Js.Runtime.NetRuntime.setHiddenSlot target Js.Runtime.NetRuntime.HiddenSlot.WeakSetItems (arrayValue [||])
            let addBits =
                defineMethodValue jit "WeakSet.add" (fun _ callArgs ->
                    let valueBits = if callArgs.Length > 0 then callArgs[0] |> Js.Runtime.NetRuntime.normalizeForwardedHeapValue else int64 jsUndefined
                    let itemsBits = Js.Runtime.NetRuntime.tryGetHiddenSlot target Js.Runtime.NetRuntime.HiddenSlot.WeakSetItems |> Js.Runtime.NetRuntime.normalizeForwardedHeapValue
                    let len = arrayLengthBits itemsBits
                    let mutable found = false
                    let mutable i = 0
                    while i < len && not found do
                        let existing = arrayIndexBits itemsBits i |> Js.Runtime.NetRuntime.normalizeForwardedHeapValue
                        if existing = valueBits then found <- true
                        i <- i + 1
                    if not found then ignore (arrayPushValue itemsBits valueBits)
                    target)
            let hasBits =
                defineMethodValue jit "WeakSet.has" (fun _ callArgs ->
                    let valueBits = if callArgs.Length > 0 then callArgs[0] |> Js.Runtime.NetRuntime.normalizeForwardedHeapValue else int64 jsUndefined
                    let itemsBits = Js.Runtime.NetRuntime.tryGetHiddenSlot target Js.Runtime.NetRuntime.HiddenSlot.WeakSetItems |> Js.Runtime.NetRuntime.normalizeForwardedHeapValue
                    let len = arrayLengthBits itemsBits
                    let mutable found = false
                    let mutable i = 0
                    while i < len && not found do
                        let existing = arrayIndexBits itemsBits i |> Js.Runtime.NetRuntime.normalizeForwardedHeapValue
                        if existing = valueBits then found <- true
                        i <- i + 1
                    if found then int64 jsTrue else int64 jsFalse)
            defineProperty target { Name = "add"; Value = addBits; Flags = PropertyFlags.method_ }
            defineProperty target { Name = "has"; Value = hasBits; Flags = PropertyFlags.method_ }
            target)
    weakSetCtorBits <- weakSetCtor
    publishGlobal "WeakSet" weakSetCtor
    publishGlobal "__WeakSetCtor" weakSetCtor
    setPrototypeBits weakSetCtor functionProto
    linkConstructorAndPrototype weakSetCtor weakSetProto
    ignore (defineMethodProperty jit weakSetProto "add" PropertyFlags.method_ (fun thisBits args ->
        let valueBits = if args.Length > 0 then args[0] |> Js.Runtime.NetRuntime.normalizeForwardedHeapValue else int64 jsUndefined
        let itemsBits = Js.Runtime.NetRuntime.tryGetHiddenSlot thisBits Js.Runtime.NetRuntime.HiddenSlot.WeakSetItems |> Js.Runtime.NetRuntime.normalizeForwardedHeapValue
        let len = arrayLengthBits itemsBits
        let mutable found = false
        let mutable i = 0
        while i < len && not found do
            let existing = arrayIndexBits itemsBits i |> Js.Runtime.NetRuntime.normalizeForwardedHeapValue
            if existing = valueBits then found <- true
            i <- i + 1
        if not found then ignore (arrayPushValue itemsBits valueBits)
        thisBits))
    ignore (defineMethodProperty jit weakSetProto "has" PropertyFlags.method_ (fun thisBits args ->
        let valueBits = if args.Length > 0 then args[0] |> Js.Runtime.NetRuntime.normalizeForwardedHeapValue else int64 jsUndefined
        let itemsBits = Js.Runtime.NetRuntime.tryGetHiddenSlot thisBits Js.Runtime.NetRuntime.HiddenSlot.WeakSetItems |> Js.Runtime.NetRuntime.normalizeForwardedHeapValue
        let len = arrayLengthBits itemsBits
        let mutable found = false
        let mutable i = 0
        while i < len && not found do
            let existing = arrayIndexBits itemsBits i |> Js.Runtime.NetRuntime.normalizeForwardedHeapValue
            if existing = valueBits then found <- true
            i <- i + 1
        if found then int64 jsTrue else int64 jsFalse))
    ignore (defineMethodProperty jit weakSetProto "delete" PropertyFlags.method_ (fun thisBits args ->
        let valueBits = if args.Length > 0 then args[0] |> Js.Runtime.NetRuntime.normalizeForwardedHeapValue else int64 jsUndefined
        let itemsBits = Js.Runtime.NetRuntime.tryGetHiddenSlot thisBits Js.Runtime.NetRuntime.HiddenSlot.WeakSetItems |> Js.Runtime.NetRuntime.normalizeForwardedHeapValue
        let len = arrayLengthBits itemsBits
        let mutable found = false
        let mutable i = 0
        while i < len && not found do
            let existing = arrayIndexBits itemsBits i |> Js.Runtime.NetRuntime.normalizeForwardedHeapValue
            if existing = valueBits then
                arrayRemoveIndexBits itemsBits i
                found <- true
            i <- i + 1
        if found then int64 jsTrue else int64 jsFalse))

    let proxyCtor =
        defineConstructorValueFromSource jit """((function() { var Proxy = function(target, handler) { if (target === undefined || target === null) throw new TypeError('Cannot create proxy with a non-object as target'); if (handler === undefined || handler === null) throw new TypeError('Cannot create proxy with a non-object as handler'); var getTrap = typeof handler.get === 'function' ? handler.get : function(t, p) { return t[p]; }; var setTrap = typeof handler.set === 'function' ? handler.set : function(t, p, v) { t[p] = v; return true; }; var hasTrap = typeof handler.has === 'function' ? handler.has : function(t, p) { return p in t; }; var proxy = __proxyCreateNative(target, handler, getTrap, setTrap, hasTrap); if (typeof handler.deleteProperty === 'function') __proxySetDeleteTrapNative(proxy, handler.deleteProperty); return proxy; }; return Proxy; })())"""
    setPrototypeBits proxyCtor functionProto
    publishGlobal "Proxy" proxyCtor

    // Keep Reflect methods as standalone shared-runtime functions. The previous
    // single source blob returned an object literal full of nested closures, and
    // baseline-v2 hit a FuncTable/ABI mismatch on one of those nested methods
    // (ftIdx=194 in reduced Kevlar). Defining methods one-by-one keeps Reflect on
    // the shared runtime surface while avoiding that bad clustered registration path.
    let reflectObj = defineMethodValueFromSource jit "({})"
    ignore (defineMethodPropertyFromSource jit reflectObj "get" PropertyFlags.method_ "(function(target, prop, receiver) { if (receiver === undefined) receiver = target; return target[prop]; })")
    ignore (defineMethodPropertyFromSource jit reflectObj "set" PropertyFlags.method_ "(function(target, prop, value, receiver) { target[prop] = value; return true; })")
    ignore (defineMethodPropertyFromSource jit reflectObj "has" PropertyFlags.method_ "(function(target, prop) { return prop in target; })")
    ignore (defineMethodPropertyFromSource jit reflectObj "deleteProperty" PropertyFlags.method_ "(function(target, prop) { delete target[prop]; return true; })")
    ignore (defineMethodPropertyFromSource jit reflectObj "ownKeys" PropertyFlags.method_ "(function(target) { return Object.getOwnPropertyNames(target); })")
    ignore (defineMethodPropertyFromSource jit reflectObj "apply" PropertyFlags.method_ "(function(target, thisArg, args) { return __fnApplyNative(target, thisArg, args); })")
    ignore (
        defineMethodProperty jit reflectObj "construct" PropertyFlags.method_ (fun _ args ->
            let normalizeBits (bits: int64) =
                Js.Runtime.NetRuntime.normalizeForwardedHeapValue bits
            let isObjectLike (bits: int64) =
                let bits = normalizeBits bits
                let value = JsValue.FromBits(int32 bits)
                value.IsObject || value.IsFunction || value.IsArray
            let targetBits =
                match args |> Array.tryItem 0 with
                | Some bits -> normalizeBits bits
                | None -> int64 jsUndefined
            let argsArrayBits =
                match args |> Array.tryItem 1 with
                | Some bits when JsValue.FromBits(int32 bits).IsArray -> normalizeBits bits
                | _ -> Compile.invokeArrAllocManaged jit 0
            let newTargetBits =
                match args |> Array.tryItem 2 with
                | Some bits when bits <> int64 jsUndefined -> normalizeBits bits
                | _ -> targetBits
            let defaultProto = readCtx64 (int ContextOffsets.ObjectProtoAddr) |> normalizeBits
            let protoBits =
                try
                    let bits = Js.Runtime.NetRuntime.tryGetNamedPropertyNoAlloc newTargetBits "prototype" |> normalizeBits
                    if isObjectLike bits then bits else defaultProto
                with _ ->
                    defaultProto
            let thisObjBits =
                defineObjectRaw {
                    DebugName = Some "Reflect.construct.result"
                    Prototype = Some protoBits
                    SlotCapacity = Some 8
                    Properties = []
                }
                |> normalizeBits
            let resultBits = Compile.invokeFnApplyManaged jit targetBits thisObjBits argsArrayBits |> normalizeBits
            if resultBits <> int64 jsNull && resultBits <> int64 jsUndefined && isObjectLike resultBits then
                resultBits
            else
                thisObjBits
        )
    )
    ignore (defineMethodPropertyFromSource jit reflectObj "getPrototypeOf" PropertyFlags.method_ "(function(target) { return target.__proto__; })")
    ignore (
        defineMethodProperty jit reflectObj "setPrototypeOf" PropertyFlags.method_ (fun _ args ->
            let objBits = if args.Length > 0 then args[0] else int64 jsUndefined
            let protoBits = if args.Length > 1 then args[1] else int64 jsUndefined
            if objBits <> int64 jsUndefined && objBits <> int64 jsNull && objBits <> 0L then
                let hostHandleBits =
                    Js.Runtime.NetRuntime.tryGetHiddenSlot objBits Js.Runtime.NetRuntime.HiddenSlot.HostHandle
                    |> Js.Runtime.NetRuntime.normalizeForwardedHeapValue
                if hostHandleBits <> 0L && hostHandleBits <> int64 jsUndefined && hostHandleBits <> int64 jsNull then
                    Js.Runtime.NetRuntime.setHiddenSlot objBits Js.Runtime.NetRuntime.HiddenSlot.ProtoShadow protoBits
                else
                    setPrototypeBits objBits protoBits
            int64 jsTrue
        )
    )
    ignore (defineMethodPropertyFromSource jit reflectObj "defineProperty" PropertyFlags.method_ "(function(target, prop, desc) { Object.defineProperty(target, prop, desc); return true; })")
    ignore (defineMethodPropertyFromSource jit reflectObj "getOwnPropertyDescriptor" PropertyFlags.method_ "(function(target, prop) { return Object.getOwnPropertyDescriptor(target, prop); })")
    ignore (defineMethodPropertyFromSource jit reflectObj "isExtensible" PropertyFlags.method_ "(function(target) { return Object.isExtensible(target); })")
    ignore (defineMethodPropertyFromSource jit reflectObj "preventExtensions" PropertyFlags.method_ "(function(target) { Object.preventExtensions(target); return true; })")
    publishGlobal "Reflect" reflectObj

    let parseFloatFn =
        defineMethodValueFromSource jit """(function(s) { if (typeof s === 'number') return s; if (typeof s !== 'string') return 0/0; var i = 0; var len = s.length; while (i < len && (s.charAt(i) === ' ' || s.charAt(i) === '\t')) i++; if (i >= len) return 0/0; var neg = false; if (s.charAt(i) === '-') { neg = true; i++; } else if (s.charAt(i) === '+') i++; var mantissa = 0; var divisor = 1; var valid = false; var hasDot = false; while (i < len) { var c = s.charCodeAt(i); if (c >= 48 && c <= 57) { mantissa = mantissa * 10 + (c - 48); if (hasDot) divisor = divisor * 10; valid = true; i++; } else if (c === 46 && !hasDot) { hasDot = true; i++; } else break; } if (!valid) return 0/0; var result = hasDot ? mantissa / divisor : mantissa; if (i < len && (s.charAt(i) === 'e' || s.charAt(i) === 'E')) { i++; var expNeg = false; if (i < len && s.charAt(i) === '-') { expNeg = true; i++; } else if (i < len && s.charAt(i) === '+') i++; var exp = 0; var expValid = false; while (i < len) { var ec = s.charCodeAt(i); if (ec >= 48 && ec <= 57) { exp = exp * 10 + (ec - 48); expValid = true; i++; } else break; } if (expValid) { var mul = 1; for (var ei = 0; ei < exp; ei++) mul = mul * 10; result = expNeg ? result / mul : result * mul; } } if (neg) result = 0 - result; return result; })"""
    publishGlobal "parseFloat" parseFloatFn

    let parseIntFn =
        defineConstructorValueFromSource jit "(function(s, radix) { return radix === undefined ? __parseIntNative(s) : __parseIntRadixNative(s, radix); })"
    publishGlobal "parseInt" parseIntFn
    let isNaNFn =
        defineConstructorValueFromSource jit "(function(x) { if (x === undefined) return true; if (typeof x === 'number') return __numberIsNaNNative(x); return __numberIsNaNNative(Number(x)); })"
    publishGlobal "isNaN" isNaNFn
    let isFiniteFn =
        defineConstructorValueFromSource jit "(function(x) { return __numberIsFiniteNative(x); })"
    publishGlobal "isFinite" isFiniteFn
    let queueMicrotaskFn =
        defineConstructorValueFromSource jit "(function(cb) { if (typeof cb === 'function') __microtaskEnqueue(cb); })"
    publishGlobal "queueMicrotask" queueMicrotaskFn

    let consoleObj =
        defineMethodValueFromSource jit """((function() { return { log: function() { for (var i = 0; i < arguments.length; i++) { if (i > 0) __consoleSpace(); var v = arguments[i]; if (typeof v === 'number') __consoleVal('' + v); else __consoleVal(v); } __consoleNewline(); }, warn: function() { for (var i = 0; i < arguments.length; i++) { if (i > 0) __consoleSpace(); var v = arguments[i]; if (typeof v === 'number') __consoleVal('' + v); else __consoleVal(v); } __consoleNewline(); }, error: function() { for (var i = 0; i < arguments.length; i++) { if (i > 0) __consoleSpace(); var v = arguments[i]; if (typeof v === 'number') __consoleVal('' + v); else __consoleVal(v); } __consoleNewline(); } }; })())"""
    publishGlobal "console" consoleObj

    let jsInstanceOfHandler (frame: nativeint) =
        let objBits = Compile.MethodFrame.arg frame 0
        let ctorBits = Compile.MethodFrame.arg frame 1
        let normalizeBits (bits: int64) =
            Js.Runtime.NetRuntime.normalizeForwardedHeapValue bits
        let traceTargetBits =
            match System.Environment.GetEnvironmentVariable("JS_TRACE_INSTANCEOF_BITS") with
            | null
            | "" -> 0L
            | raw ->
                match Int64.TryParse(raw) with
                | true, bits -> bits
                | _ -> 0L
        let sameGlobalCtor (names: string list) =
            names
            |> List.exists (fun name ->
                match NetRuntime.tryGetGlobal name with
                | Some bits -> normalizeBits bits = ctorBits
                | None -> false)
        let objBits = normalizeBits objBits
        let ctorBits = normalizeBits ctorBits
        let objVal = JsValue.FromBits(int32 objBits)
        let ctorVal = JsValue.FromBits(int32 ctorBits)
        let isObjectLike (bits: int64) =
            let bits = normalizeBits bits
            let value = JsValue.FromBits(int32 bits)
            value.IsObject || value.IsFunction || value.IsArray
        let hasBreClosureId (bits: int64) =
            let bits = normalizeBits bits
            if not (isObjectLike bits) then
                false
            else
                let marker =
                    Js.Runtime.NetRuntime.tryGetHiddenSlot bits Js.Runtime.NetRuntime.HiddenSlot.ClosureId
                    |> normalizeBits
                marker <> 0L && marker <> int64 jsUndefined && marker <> int64 jsNull
        let getProtoBits (bits: int64) =
            let bits = normalizeBits bits
            let shadow = Js.Runtime.NetRuntime.tryGetHiddenSlot bits Js.Runtime.NetRuntime.HiddenSlot.ProtoShadow |> normalizeBits
            if isObjectLike shadow then
                shadow
            else
                match Js.Runtime.NetRuntime.tryGetDirectPrototypeBits bits with
                | Some protoBits when isObjectLike protoBits -> protoBits
                | _ ->
                    let direct = Js.Runtime.NetRuntime.getNamedProperty bits "__proto__" |> normalizeBits
                    if isObjectLike direct then direct else int64 jsNull
        if objBits = int64 jsNull || objBits = int64 jsUndefined then
            int64 jsFalse
        elif not (objVal.IsObject || objVal.IsFunction || objVal.IsArray) then
            int64 jsFalse
        elif ctorBits = int64 jsNull || ctorBits = int64 jsUndefined then
            int64 jsFalse
        elif not (ctorVal.IsObject || ctorVal.IsFunction || ctorVal.IsArray) then
            int64 jsFalse
        // Shared-runtime fast paths:
        // raw heap arrays/functions do not always expose a fully materialized
        // prototype chain, but `instanceof` against the built-in constructors
        // still needs to honor their shared runtime tags.
        elif objVal.IsArray && sameGlobalCtor [ "__ArrayCtor"; "Array" ] then
            int64 jsTrue
        elif objVal.IsFunction && sameGlobalCtor [ "__FunctionCtor"; "Function" ] then
            int64 jsTrue
        elif (objVal.IsObject || objVal.IsFunction || objVal.IsArray)
             && sameGlobalCtor [ "__ObjectCtor"; "Object" ] then
            int64 jsTrue
        else
            let ctorProto = Js.Runtime.NetRuntime.getNamedProperty ctorBits "prototype" |> normalizeBits
            let traceBreClosure =
                System.Environment.GetEnvironmentVariable("JS_TRACE_INSTANCEOF_BRECLOSURE") = "1"
            if traceInstanceOfCounter < 128
               && ((traceTargetBits <> 0L && objBits = traceTargetBits)
                   || (traceBreClosure && hasBreClosureId ctorBits)) then
                traceInstanceOfCounter <- traceInstanceOfCounter + 1
                let shadowBits = Js.Runtime.NetRuntime.tryGetHiddenSlot objBits Js.Runtime.NetRuntime.HiddenSlot.ProtoShadow |> normalizeBits
                let directBits =
                    Js.Runtime.NetRuntime.tryGetDirectPrototypeBits objBits
                    |> Option.defaultValue 0L
                    |> normalizeBits
                let mutable chain = ResizeArray<int64>()
                let mutable curTrace = getProtoBits objBits
                let mutable guardTrace = 0
                while curTrace <> int64 jsNull && curTrace <> int64 jsUndefined && curTrace <> 0L && guardTrace < 8 do
                    chain.Add(curTrace)
                    curTrace <- getProtoBits curTrace
                    guardTrace <- guardTrace + 1
                let chainStr = String.Join(">", chain)
                eprintfn "[instanceof-trace] n=%d obj=%d ctor=%d ctorProto=%d shadow=%d direct=%d chain=%s"
                    traceInstanceOfCounter objBits ctorBits ctorProto shadowBits directBits chainStr
            if ctorProto = int64 jsNull || ctorProto = int64 jsUndefined || not (isObjectLike ctorProto) then
                int64 jsFalse
            else
                let mutable cur = getProtoBits objBits
                let mutable found = false
                let mutable guard = 0
                while not found && cur <> int64 jsNull && cur <> int64 jsUndefined && guard < 1024 do
                    if cur = ctorProto then
                        found <- true
                    else
                        cur <- getProtoBits cur
                        guard <- guard + 1
                if found then int64 jsTrue else int64 jsFalse
    let jsInstanceOfCode = Compile.registerJsCallTrampoline jit "bc_js_instanceof" jsInstanceOfHandler
    publishGlobal "__js_instanceof" (int64 (BridgeClass.createFunction jsInstanceOfCode))
    let jsInHandler (frame: nativeint) =
        let propBits = Compile.MethodFrame.arg frame 0
        let objBits = Compile.MethodFrame.arg frame 1
        let objVal = JsValue.FromBits(int32 objBits)
        if objBits = int64 jsNull || objBits = int64 jsUndefined then
            int64 jsFalse
        elif not (objVal.IsObject || objVal.IsFunction || objVal.IsArray) then
            int64 jsFalse
        elif hasPropertyByKey objBits propBits then
            int64 jsTrue
        else
            int64 jsFalse
    let jsInCode = Compile.registerJsCallTrampoline jit "bc_js_in" jsInHandler
    publishGlobal "__js_in" (int64 (BridgeClass.createFunction jsInCode))
    let objDeleteByNameFn =
        defineConstructorValueFromSource jit "(function(obj, name) { return delete obj[name]; })"
    publishGlobal "__obj_delete_by_name" objDeleteByNameFn
    let objDeleteByKeyFn =
        defineConstructorValueFromSource jit "(function(obj, key) { return delete obj[key]; })"
    publishGlobal "__obj_delete_by_key" objDeleteByKeyFn

    let forOfFn =
        defineConstructorValueFromSource jit "(function(iterable) { if (iterable === null || iterable === undefined) throw new TypeError('Cannot iterate over ' + iterable); if (Array.isArray(iterable)) return iterable; if (typeof iterable === 'string') { var chars = []; for (var si = 0; si < iterable.length; si++) chars.push(iterable[si]); return chars; } var iterFn = iterable[Symbol.iterator]; if (typeof iterFn === 'function') { var iter = iterFn.call(iterable); var result = []; var next = iter.next(); while (!next.done) { result.push(next.value); next = iter.next(); } return result; } if (typeof iterable.length === 'number') { var arr = []; for (var ai = 0; ai < iterable.length; ai++) arr.push(iterable[ai]); return arr; } throw new TypeError('object is not iterable'); })"
    publishGlobal "__forOf" forOfFn

    let encodeDecodeUriBits =
        defineMethodValueFromSource jit """((function() { var __hexChars = '0123456789ABCDEF'; function __byteToHex(b) { return '%' + __hexChars.charAt((b >> 4) & 15) + __hexChars.charAt(b & 15); } function __hexVal(c) { if (c >= 48 && c <= 57) return c - 48; if (c >= 65 && c <= 70) return c - 55; if (c >= 97 && c <= 102) return c - 87; return -1; } var encodeURIComponent = function(str) { str = '' + str; var result = ''; for (var i = 0; i < str.length; i++) { var c = str.charCodeAt(i); if ((c >= 65 && c <= 90) || (c >= 97 && c <= 122) || (c >= 48 && c <= 57) || c === 45 || c === 95 || c === 46 || c === 33 || c === 126 || c === 42 || c === 39 || c === 40 || c === 41) result = result + str.charAt(i); else if (c < 128) result = result + __byteToHex(c); else if (c < 2048) result = result + __byteToHex(192 | (c >> 6)) + __byteToHex(128 | (c & 63)); else result = result + __byteToHex(224 | (c >> 12)) + __byteToHex(128 | ((c >> 6) & 63)) + __byteToHex(128 | (c & 63)); } return result; }; var decodeURIComponent = function(str) { str = '' + str; var result = ''; var i = 0; while (i < str.length) { if (str.charAt(i) === '%' && i + 2 < str.length) { var h1 = __hexVal(str.charCodeAt(i + 1)); var h2 = __hexVal(str.charCodeAt(i + 2)); if (h1 >= 0 && h2 >= 0) { var b = h1 * 16 + h2; if (b < 128) { result = result + String.fromCharCode(b); i = i + 3; } else if ((b & 224) === 192 && i + 5 < str.length) { var b2 = __hexVal(str.charCodeAt(i + 4)) * 16 + __hexVal(str.charCodeAt(i + 5)); result = result + String.fromCharCode(((b & 31) << 6) | (b2 & 63)); i = i + 6; } else if ((b & 240) === 224 && i + 8 < str.length) { var b2b = __hexVal(str.charCodeAt(i + 4)) * 16 + __hexVal(str.charCodeAt(i + 5)); var b3 = __hexVal(str.charCodeAt(i + 7)) * 16 + __hexVal(str.charCodeAt(i + 8)); result = result + String.fromCharCode(((b & 15) << 12) | ((b2b & 63) << 6) | (b3 & 63)); i = i + 9; } else { result = result + String.fromCharCode(b); i = i + 3; } } else { result = result + '%'; i = i + 1; } } else { result = result + str.charAt(i); i = i + 1; } } return result; }; var __uriReserved = ';/?:@&=+$,#'; var encodeURI = function(str) { str = '' + str; var result = ''; for (var i = 0; i < str.length; i++) { var ch = str.charAt(i); if (__uriReserved.indexOf(ch) >= 0) result = result + ch; else result = result + encodeURIComponent(ch); } return result; }; this.encodeURIComponent = encodeURIComponent; this.decodeURIComponent = decodeURIComponent; this.encodeURI = encodeURI; this.decodeURI = decodeURIComponent; return 0; })())"""
    ignore encodeDecodeUriBits

    let typeErrorNullObj =
        defineMethodValueFromSource jit "({ name: 'TypeError', message: 'Cannot read properties of null' })"
    publishGlobal "__TypeErrorNullObj" typeErrorNullObj
    let typeErrorUndefinedObj =
        defineMethodValueFromSource jit "({ name: 'TypeError', message: 'Cannot read properties of undefined' })"
    publishGlobal "__TypeErrorUndefinedObj" typeErrorUndefinedObj

    let mathObj =
        defineMethodValueFromSource jit """((function() { return { PI: 3.141592653589793, E: 2.718281828459045, LN2: 0.6931471805599453, LN10: 2.302585092994046, LOG2E: 1.4426950408889634, LOG10E: 0.4342944819032518, SQRT2: 1.4142135623730951, SQRT1_2: 0.7071067811865476, abs: function(x) { return __mathAbs(x); }, floor: function(x) { return __mathFloor(x); }, ceil: function(x) { return __mathCeil(x); }, round: function(x) { return __mathRound(x); }, max: function() { if (arguments.length === 0) return -1/0; var result = arguments[0]; for (var i = 1; i < arguments.length; i++) if (arguments[i] > result) result = arguments[i]; return result; }, min: function() { if (arguments.length === 0) return 1/0; var result = arguments[0]; for (var i = 1; i < arguments.length; i++) if (arguments[i] < result) result = arguments[i]; return result; }, trunc: function(x) { return x > 0 ? __mathFloor(x) : __mathCeil(x); }, sign: function(x) { return x > 0 ? 1 : (x < 0 ? -1 : 0); }, random: function() { return __mathRandom(); }, pow: function(x, y) { return __mathPow(x, y); }, sqrt: function(x) { return __mathSqrt(x); }, log: function(x) { return __mathLog(x); }, log2: function(x) { return __mathLog2(x); }, log10: function(x) { return __mathLog10(x); }, exp: function(x) { return __mathExp(x); }, sin: function(x) { return __mathSin(x); }, cos: function(x) { return __mathCos(x); }, tan: function(x) { return __mathTan(x); }, cbrt: function(x) { return __mathCbrt(x); }, atan2: function(y, x) { return __mathAtan2(y, x); }, hypot: function(a, b) { return __mathHypot(a, b); }, asin: function(x) { return __mathAsin(x); }, acos: function(x) { return __mathAcos(x); }, atan: function(x) { return __mathAtan(x); }, sinh: function(x) { return __mathSinh(x); }, cosh: function(x) { return __mathCosh(x); }, tanh: function(x) { return __mathTanh(x); }, log1p: function(x) { return __mathLog1p(x); }, expm1: function(x) { return __mathExpm1(x); }, asinh: function(x) { return __mathAsinh(x); }, acosh: function(x) { return __mathAcosh(x); }, atanh: function(x) { return __mathAtanh(x); }, fround: function(x) { return +x; }, clz32: function(x) { return __mathClz32(x); }, imul: function(a, b) { return __mathImul(a, b); } }; })())"""
    publishGlobal "Math" mathObj

    let forInKeysFn =
        defineBuiltinFunctionValue1 jit "obj_keys_enum"
    publishGlobal "__forin_keys" forInKeysFn

    let dynamicImportFn =
        defineConstructorValueFromSource jit "(function(specifier) { return Promise.resolve(__dynamicImportNative(specifier)); })"
    publishGlobal "__dynamicImport" dynamicImportFn

    let esmCacheObj =
        defineMethodValueFromSource jit "({})"
    publishGlobal "__esmCache" esmCacheObj

    let messageChannelCtor =
        defineConstructorValueFromSource jit "(function MessageChannel() { var port1 = { onmessage: null }; var port2 = { onmessage: null }; port1.postMessage = function(data) { queueMicrotask(function() { if (port2.onmessage) port2.onmessage({ data: data }); }); }; port2.postMessage = function(data) { queueMicrotask(function() { if (port1.onmessage) port1.onmessage({ data: data }); }); }; port1.close = function() {}; port2.close = function() {}; this.port1 = port1; this.port2 = port2; })"
    publishGlobal "MessageChannel" messageChannelCtor

    let performanceObj =
        defineMethodValueFromSource jit "((function() { var p = { now: function() { return Date.now(); } }; p.timing = {}; p.timing.navigationStart = __dateNowNative(); return p; })())"
    publishGlobal "performance" performanceObj

    let requestAnimationFrameFn =
        defineConstructorValueFromSource jit "(function(cb) { var id = Date.now(); queueMicrotask(function() { cb(Date.now()); }); return id; })"
    publishGlobal "requestAnimationFrame" requestAnimationFrameFn
    let cancelAnimationFrameFn =
        defineConstructorValueFromSource jit "(function(_id) {})"
    publishGlobal "cancelAnimationFrame" cancelAnimationFrameFn
    let requestIdleCallbackFn =
        defineConstructorValueFromSource jit "(function(cb) { var id = Date.now(); queueMicrotask(function() { cb({ didTimeout: false, timeRemaining: function() { return 50; } }); }); return id; })"
    publishGlobal "requestIdleCallback" requestIdleCallbackFn
    let cancelIdleCallbackFn =
        defineConstructorValueFromSource jit "(function(_id) {})"
    publishGlobal "cancelIdleCallback" cancelIdleCallbackFn
    let reportErrorFn =
        defineConstructorValueFromSource jit "(function(err) { try { if (typeof console !== 'undefined' && console && typeof console.error === 'function') console.error(err); } catch (_e) {} return undefined; })"
    publishGlobal "reportError" reportErrorFn

    let globalThisBits = Context.readCtx64 (int ContextOffsets.GlobalThis)
    publishGlobal "globalThis" globalThisBits
    publishGlobal "self" globalThisBits
    publishGlobal "global" globalThisBits
    publishGlobal "NaN" (defineMethodValueFromSource jit "(0/0)")
    publishGlobal "Infinity" (defineMethodValueFromSource jit "(1/0)")


let installArrayPushOverride (jit: Js.Asm.Jit.JitCompiler) =
    let arrayProtoBits = readCtx64 (int ContextOffsets.ArrayProtoAddr)
    defineMethodProperty
        jit
        arrayProtoBits
        "push"
        PropertyFlags.method_
        (fun selfBits args ->
            let mutable resultBits = int64 (mkSmi 0)
            for value in args do
                resultBits <- Compile.invokeMethodArrPushManaged jit selfBits value
            resultBits)
    |> ignore

let installArrayCallbackOverrides (jit: Js.Asm.Jit.JitCompiler) =
    let arrayProtoBits = readCtx64 (int ContextOffsets.ArrayProtoAddr)
    let invokeManagedCallbackWithArgsArray (callbackBits: int64) (thisArgBits: int64) (argsArrayBits: int64) =
        Compile.invokeFnApplyManaged jit callbackBits thisArgBits argsArrayBits
        |> Js.Runtime.NetRuntime.normalizeForwardedHeapValue
    let allocReusableArgsArray (items: int64 array) =
        arrayValue items |> Js.Runtime.NetRuntime.normalizeForwardedHeapValue
    let setReusableArg (argsArrayBits: int64) (idx: int) (valueBits: int64) =
        Compile.invokeObjSetByValManaged jit argsArrayBits (int64 (mkSmi idx)) valueBits |> ignore
    let invokeManagedCallback3
        (callbackBits: int64)
        (thisArgBits: int64)
        (argsArrayBits: int64)
        (arg0: int64)
        (arg1: int64)
        (arg2: int64)
        =
        setReusableArg argsArrayBits 0 arg0
        setReusableArg argsArrayBits 1 arg1
        setReusableArg argsArrayBits 2 arg2
        invokeManagedCallbackWithArgsArray callbackBits thisArgBits argsArrayBits
    let invokeManagedCallback4
        (callbackBits: int64)
        (thisArgBits: int64)
        (argsArrayBits: int64)
        (arg0: int64)
        (arg1: int64)
        (arg2: int64)
        (arg3: int64)
        =
        setReusableArg argsArrayBits 0 arg0
        setReusableArg argsArrayBits 1 arg1
        setReusableArg argsArrayBits 2 arg2
        setReusableArg argsArrayBits 3 arg3
        invokeManagedCallbackWithArgsArray callbackBits thisArgBits argsArrayBits
    let callbackBitsOf (args: JsArgs) =
        if args.Length > 0 then args.[0] |> Js.Runtime.NetRuntime.normalizeForwardedHeapValue
        else int64 jsUndefined
    let callbackThisOf (args: JsArgs) =
        if args.Length > 1 then args.[1] |> Js.Runtime.NetRuntime.normalizeForwardedHeapValue
        else int64 jsUndefined
    let clampArrayLikeIndex (len: int) (rawIndexBits: int64) (fallbackValue: int) =
        let rawIndexBits = rawIndexBits |> Js.Runtime.NetRuntime.normalizeForwardedHeapValue
        let rawValue = JsValue.FromBits(int32 rawIndexBits)
        let mutable idx =
            if rawIndexBits = int64 jsUndefined || rawIndexBits = int64 jsNull then
                fallbackValue
            elif rawValue.IsSmi then
                rawValue.ToSmi()
            elif rawValue.IsInt32 then
                rawValue.ToInt32()
            elif rawValue.IsNumber then
                int rawValue.AsDouble
            else
                fallbackValue
        if idx < 0 then idx <- max 0 (len + idx)
        else idx <- min idx len
        idx
    let arrayLikeLengthOf (thisBits: int64) =
        let thisBits = thisBits |> Js.Runtime.NetRuntime.normalizeForwardedHeapValue
        let raw = int32 thisBits
        if raw <> 0 && Js.Value.Tagged.isHeap raw then
            let ptr = objectPtrFromVal thisBits |> resolveForwardedPtr
            let headerTag = int64 (Marshal.ReadInt32(ptr)) &&& 0xFFL
            if headerTag = int64 HeapTag.Array then
                (Marshal.ReadInt32(ptr) >>> 16) &&& 0xFFFF
            else
                let lenBits = Js.Runtime.NetRuntime.getNamedProperty thisBits "length" |> Js.Runtime.NetRuntime.normalizeForwardedHeapValue
                let lenValue = JsValue.FromBits(int32 lenBits)
                if lenBits = int64 jsUndefined || lenBits = int64 jsNull then 0
                elif lenValue.IsSmi then max 0 (lenValue.ToSmi())
                elif lenValue.IsInt32 then max 0 (lenValue.ToInt32())
                elif lenValue.IsNumber then max 0 (int (lenValue.AsDouble))
                else 0
        else
            0
    let arrayLikeIndexBits (thisBits: int64) (idx: int) =
        let thisBits = thisBits |> Js.Runtime.NetRuntime.normalizeForwardedHeapValue
        let raw = int32 thisBits
        if raw <> 0 && Js.Value.Tagged.isHeap raw then
            let ptr = objectPtrFromVal thisBits |> resolveForwardedPtr
            let headerTag = int64 (Marshal.ReadInt32(ptr)) &&& 0xFFL
            if headerTag = int64 HeapTag.Array then
                let len = (Marshal.ReadInt32(ptr) >>> 16) &&& 0xFFFF
                if idx >= 0 && idx < len then
                    int64 (Marshal.ReadInt32(ptr + nativeint (8 + idx * 4)))
                    |> Js.Runtime.NetRuntime.normalizeForwardedHeapValue
                else
                    int64 jsUndefined
            else
                Js.Runtime.Builtins.obj_get_by_val thisBits (int64 (mkSmi idx)) |> Js.Runtime.NetRuntime.normalizeForwardedHeapValue
        else
            int64 jsUndefined

    definePrototypeOn jit arrayProtoBits (fun p ->
        // Shared-runtime override for callback-heavy Array methods.
        // The source-defined variants currently skip callback invocation under
        // baseline runtime-exec, which breaks generic initialization flows.
        p.ArrayMethod("forEach", fun arr args ->
            let callbackBits = callbackBitsOf args
            let thisArgBits = callbackThisOf args
            let selfBits = arr.Bits |> Js.Runtime.NetRuntime.normalizeForwardedHeapValue
            let callArgsBits =
                allocReusableArgsArray [| int64 jsUndefined; int64 jsUndefined; int64 jsUndefined |]
            for i = 0 to arr.Length - 1 do
                invokeManagedCallback3 callbackBits thisArgBits callArgsBits (arr.Item(i).Bits) (int64 (mkSmi i)) selfBits |> ignore
            JsVal.Undefined)
        p.ArrayMethod("map", fun arr args ->
            let callbackBits = callbackBitsOf args
            let thisArgBits = callbackThisOf args
            let selfBits = arr.Bits |> Js.Runtime.NetRuntime.normalizeForwardedHeapValue
            let resultBits = arrayValue [||]
            let callArgsBits =
                allocReusableArgsArray [| int64 jsUndefined; int64 jsUndefined; int64 jsUndefined |]
            for i = 0 to arr.Length - 1 do
                let mappedBits = invokeManagedCallback3 callbackBits thisArgBits callArgsBits (arr.Item(i).Bits) (int64 (mkSmi i)) selfBits
                arrayPushValue resultBits mappedBits |> ignore
            JsVal.FromBits resultBits)
        p.ArrayMethod("filter", fun arr args ->
            let callbackBits = callbackBitsOf args
            let thisArgBits = callbackThisOf args
            let selfBits = arr.Bits |> Js.Runtime.NetRuntime.normalizeForwardedHeapValue
            let resultBits = arrayValue [||]
            let callArgsBits =
                allocReusableArgsArray [| int64 jsUndefined; int64 jsUndefined; int64 jsUndefined |]
            for i = 0 to arr.Length - 1 do
                let valueBits = arr.Item(i).Bits
                let keepBits = invokeManagedCallback3 callbackBits thisArgBits callArgsBits valueBits (int64 (mkSmi i)) selfBits
                if JsValue.FromBits(int32 keepBits).IsTruthy then
                    arrayPushValue resultBits valueBits |> ignore
            JsVal.FromBits resultBits)
        p.ArrayMethod("reduce", fun arr args ->
            let callbackBits = callbackBitsOf args
            let selfBits = arr.Bits |> Js.Runtime.NetRuntime.normalizeForwardedHeapValue
            let callArgsBits =
                allocReusableArgsArray [| int64 jsUndefined; int64 jsUndefined; int64 jsUndefined; int64 jsUndefined |]
            let mutable idx = 0
            let mutable hasAcc = args.Length > 1
            let mutable accBits =
                if hasAcc then args.[1] |> Js.Runtime.NetRuntime.normalizeForwardedHeapValue
                else int64 jsUndefined
            while idx < arr.Length && not hasAcc do
                accBits <- arr.Item(idx).Bits |> Js.Runtime.NetRuntime.normalizeForwardedHeapValue
                hasAcc <- true
                idx <- idx + 1
            if not hasAcc then
                raise (System.Exception("TypeError: Reduce of empty array with no initial value"))
            while idx < arr.Length do
                let valueBits = arr.Item(idx).Bits
                accBits <- invokeManagedCallback4 callbackBits (int64 jsUndefined) callArgsBits accBits valueBits (int64 (mkSmi idx)) selfBits
                idx <- idx + 1
            JsVal.FromBits accBits)
        p.ArrayMethod("find", fun arr args ->
            let callbackBits = callbackBitsOf args
            let thisArgBits = callbackThisOf args
            let selfBits = arr.Bits |> Js.Runtime.NetRuntime.normalizeForwardedHeapValue
            let callArgsBits =
                allocReusableArgsArray [| int64 jsUndefined; int64 jsUndefined; int64 jsUndefined |]
            let mutable foundBits = int64 jsUndefined
            let mutable found = false
            let mutable i = 0
            while i < arr.Length && not found do
                let valueBits = arr.Item(i).Bits
                let keepBits = invokeManagedCallback3 callbackBits thisArgBits callArgsBits valueBits (int64 (mkSmi i)) selfBits
                if JsValue.FromBits(int32 keepBits).IsTruthy then
                    found <- true
                    foundBits <- valueBits
                i <- i + 1
            JsVal.FromBits foundBits)
        p.ArrayMethod("findIndex", fun arr args ->
            let callbackBits = callbackBitsOf args
            let thisArgBits = callbackThisOf args
            let selfBits = arr.Bits |> Js.Runtime.NetRuntime.normalizeForwardedHeapValue
            let mutable foundIdx = -1
            let callArgsBits =
                allocReusableArgsArray [| int64 jsUndefined; int64 jsUndefined; int64 jsUndefined |]
            let mutable i = 0
            while i < arr.Length && foundIdx < 0 do
                let keepBits = invokeManagedCallback3 callbackBits thisArgBits callArgsBits (arr.Item(i).Bits) (int64 (mkSmi i)) selfBits
                if JsValue.FromBits(int32 keepBits).IsTruthy then
                    foundIdx <- i
                i <- i + 1
            JsVal.Int foundIdx)
        p.ArrayMethod("every", fun arr args ->
            let callbackBits = callbackBitsOf args
            let thisArgBits = callbackThisOf args
            let selfBits = arr.Bits |> Js.Runtime.NetRuntime.normalizeForwardedHeapValue
            let mutable all = true
            let callArgsBits =
                allocReusableArgsArray [| int64 jsUndefined; int64 jsUndefined; int64 jsUndefined |]
            let mutable i = 0
            while i < arr.Length && all do
                let keepBits = invokeManagedCallback3 callbackBits thisArgBits callArgsBits (arr.Item(i).Bits) (int64 (mkSmi i)) selfBits
                all <- JsValue.FromBits(int32 keepBits).IsTruthy
                i <- i + 1
            JsVal.Bool all)
        p.ArrayMethod("some", fun arr args ->
            let callbackBits = callbackBitsOf args
            let thisArgBits = callbackThisOf args
            let selfBits = arr.Bits |> Js.Runtime.NetRuntime.normalizeForwardedHeapValue
            let mutable any = false
            let callArgsBits =
                allocReusableArgsArray [| int64 jsUndefined; int64 jsUndefined; int64 jsUndefined |]
            let mutable i = 0
            while i < arr.Length && not any do
                let keepBits = invokeManagedCallback3 callbackBits thisArgBits callArgsBits (arr.Item(i).Bits) (int64 (mkSmi i)) selfBits
                any <- JsValue.FromBits(int32 keepBits).IsTruthy
                i <- i + 1
            JsVal.Bool any))
    |> ignore
    defineMethodProperty
        jit
        arrayProtoBits
        "slice"
        PropertyFlags.method_
        (fun thisBits args ->
            let thisBits = thisBits |> Js.Runtime.NetRuntime.normalizeForwardedHeapValue
            let len = arrayLikeLengthOf thisBits
            let startBits = if args.Length > 0 then args.[0] else int64 jsUndefined
            let endBits = if args.Length > 1 then args.[1] else int64 jsUndefined
            let startIdx = clampArrayLikeIndex len startBits 0
            let endIdx = clampArrayLikeIndex len endBits len
            let count = max 0 (endIdx - startIdx)
            let resultBits = arrayValue (Array.zeroCreate count)
            let resultPtr = objectPtrFromVal resultBits |> resolveForwardedPtr
            let mutable srcIdx = startIdx
            let mutable dstIdx = 0
            while srcIdx < endIdx do
                Marshal.WriteInt32(resultPtr + nativeint (8 + dstIdx * 4), int32 (arrayLikeIndexBits thisBits srcIdx))
                srcIdx <- srcIdx + 1
                dstIdx <- dstIdx + 1
            resultBits)
    |> ignore

let installErgonomicPrototypeExperiment (jit: Js.Asm.Jit.JitCompiler) =
    let objectProtoBits = readCtx64 (int ContextOffsets.ObjectProtoAddr)
    let arrayProtoBits = readCtx64 (int ContextOffsets.ArrayProtoAddr)

    definePrototypeOn jit objectProtoBits (fun p ->
        p.ObjectMethod("hasOwnNative2", fun this args ->
            match args.String(0) with
            | Some key -> JsVal.Bool (this.HasOwn key)
            | None -> JsVal.False)
        p.ObjectMethod("getNamedNative2", fun this args ->
            match args.String(0) with
            | Some key -> this.Get(key)
            | None -> JsVal.Undefined)
        p.ObjectMethod("setNamedNative2", fun this args ->
            match args.String(0), args.TryGet 1 with
            | Some key, Some valueBits -> this.Set(key, valueBits)
            | _ -> JsVal.Undefined))
    |> ignore

    definePrototypeOn jit arrayProtoBits (fun p ->
        p.ArrayMethod("pushNative2", fun arr args -> arr.PushAll args)
        p.ArrayMethod("popNative2", fun arr _ -> arr.Pop())
        p.ArrayMethod("shiftNative2", fun arr _ -> arr.Shift())
        p.ArrayMethod("unshiftNative2", fun arr args -> arr.UnshiftAll args)
        p.ArrayMethod("peekNative2", fun arr _ -> arr.Peek()))
    |> ignore

let mutable private nativePrototypeExperimentRegistered = false

let registerNativePrototypeExperiment () =
    if not nativePrototypeExperimentRegistered then
        nativePrototypeExperimentRegistered <- true
        definePrototype ArrayPrototype <|
        prototype {
            method_ "pushNativeQ" (Builtin1 "method_arr_push")
            method_ "popNativeQ" (Builtin0 "method_arr_pop")
            method_ "shiftNativeQ" (Builtin0 "method_arr_shift")
            method_ "unshiftNativeQ" (Builtin1 "method_arr_unshift")
            method_ "peekNativeQ"
                (Quote0
                    <@
                        fun (arr: Val) ->
                            let lastIndex len = len - 1L
                            let a = Arr.open_ arr
                            let len = Arr.length a
                            if len > 0L then
                                load32i (a + 8L + (lastIndex len) * 4L)
                            else
                                3
                @>)
        }

let mutable private corePrototypeOverridesRegistered = false

let registerCorePrototypeOverrides () =
    if not corePrototypeOverridesRegistered then
        corePrototypeOverridesRegistered <- true

        definePrototype (GlobalBinding "Array") <|
            fun p ->
                p.NativeBuiltinMethod1("isArray", "js_array_is_array")
                // Array.from is installed on the live Array constructor during
                // object initialization as a managed shared-runtime method. Do
                // not overwrite it with the older QuoteLang builtin here; that
                // path currently loses iterator results under baseline exec.
                p.SourceMethod(
                    "of",
                    "(function() { var a = []; for (var i = 0; i < arguments.length; i++) a.push(arguments[i]); return a; })")

        definePrototype ArrayPrototype <|
            fun p ->
                // Keep the public mutators on the shared builtin ABI rather than
                // source-method or JS-call trampoline wrappers. Temporary bring-up
                // note: the old trampoline path was still double-invoking mutators
                // under baseline runtime-exec.
                p.ArrayNativeBuiltinMethod1("push", "method_arr_push")
                p.ArrayNativeBuiltinMethod0("pop", "method_arr_pop")
                p.ArrayNativeBuiltinMethod0("shift", "method_arr_shift")
                p.ArrayNativeBuiltinMethod1("unshift", "method_arr_unshift")
                p.ArrayNativeBuiltinMethod2("splice", "method_arr_splice")

        definePrototype ArrayPrototype <|
            fun p ->
                p.NativeBuiltinMethod2("indexOf", "js_array_index_of")
                p.NativeBuiltinMethod1("join", "method_arr_join")
                p.SourceMethod(
                    "includes",
                    "(function(searchElement) { return this.indexOf(searchElement) !== -1; })")
                p.SourceMethod(
                    "forEach",
                    "(function(callback, thisArg) { var self = this; var len = self.length >>> 0; var useThis = arguments.length > 1; for (var i = 0; i < len; i++) { if (useThis) callback.call(thisArg, self[i], i, self); else callback(self[i], i, self); } })")
                p.SourceMethod(
                    "map",
                    "(function(callback, thisArg) { var self = this; var len = self.length >>> 0; var result = new Array(len); var useThis = arguments.length > 1; for (var i = 0; i < len; i++) { result[i] = useThis ? callback.call(thisArg, self[i], i, self) : callback(self[i], i, self); } return result; })")
                p.SourceMethod(
                    "filter",
                    "(function(callback, thisArg) { var self = this; var len = self.length >>> 0; var result = []; var useThis = arguments.length > 1; for (var i = 0; i < len; i++) { var value = self[i]; if (useThis ? callback.call(thisArg, value, i, self) : callback(value, i, self)) result.push(value); } return result; })")
                p.SourceMethod(
                    "reduce",
                    "(function(callback, initialValue) { var self = this; var len = self.length >>> 0; var i = 0; var acc; if (arguments.length > 1) acc = initialValue; else { while (i < len && !(i in self)) i++; if (i >= len) throw new TypeError('Reduce of empty array with no initial value'); acc = self[i++]; } while (i < len) { if (i in self) acc = callback(acc, self[i], i, self); i++; } return acc; })")
                p.SourceMethod(
                    "find",
                    "(function(callback, thisArg) { var self = this; var len = self.length >>> 0; var useThis = arguments.length > 1; for (var i = 0; i < len; i++) { var value = self[i]; if (useThis ? callback.call(thisArg, value, i, self) : callback(value, i, self)) return value; } return undefined; })")
                p.SourceMethod(
                    "findIndex",
                    "(function(callback, thisArg) { var self = this; var len = self.length >>> 0; var useThis = arguments.length > 1; for (var i = 0; i < len; i++) { if (useThis ? callback.call(thisArg, self[i], i, self) : callback(self[i], i, self)) return i; } return -1; })")
                p.SourceMethod(
                    "every",
                    "(function(callback, thisArg) { var self = this; var len = self.length >>> 0; var useThis = arguments.length > 1; for (var i = 0; i < len; i++) { if (!(useThis ? callback.call(thisArg, self[i], i, self) : callback(self[i], i, self))) return false; } return true; })")
                p.SourceMethod(
                    "some",
                    "(function(callback, thisArg) { var self = this; var len = self.length >>> 0; var useThis = arguments.length > 1; for (var i = 0; i < len; i++) { if (useThis ? callback.call(thisArg, self[i], i, self) : callback(self[i], i, self)) return true; } return false; })")
                p.SourceMethod(
                    "slice",
                    "(function(start, end) { var self = this; var len = self.length >>> 0; var s = start == null ? 0 : start | 0; if (s < 0) s = Math.max(len + s, 0); else s = Math.min(s, len); var e = end == null ? len : end | 0; if (e < 0) e = Math.max(len + e, 0); else e = Math.min(e, len); var result = []; for (var i = s; i < e; i++) result.push(self[i]); return result; })")
                p.SourceMethod(
                    "concat",
                    "(function() { var self = this; var result = []; for (var i = 0; i < self.length; i++) result.push(self[i]); for (var ai = 0; ai < arguments.length; ai++) { var arg = arguments[ai]; if (Array.isArray(arg)) { for (var j = 0; j < arg.length; j++) result.push(arg[j]); } else result.push(arg); } return result; })")
                p.SourceMethod(
                    "reverse",
                    "(function() { var self = this; var len = self.length >>> 0; for (var i = 0, j = len - 1; i < j; i++, j--) { var tmp = self[i]; self[i] = self[j]; self[j] = tmp; } return self; })")

        definePrototype ObjectPrototype <|
            fun p ->
                p.Method(
                    "hasOwnProperty",
                    fun self args ->
                        if args.Length = 0 then
                            int64 Js.Value.Tagged.jsFalse
                        else
                            let keyVal = Js.Value.Tagged.JsValue.FromBits(int32 args.[0])
                            let key = Js.Runtime.NetRuntime.valueToString keyVal
                            if key = "length" then
                                let selfVal = self.Value
                                if selfVal.IsArray || selfVal.IsString then int64 Js.Value.Tagged.jsTrue
                                elif self.HasOwn(key) then int64 Js.Value.Tagged.jsTrue
                                else int64 Js.Value.Tagged.jsFalse
                            else
                                if self.HasOwn(key) then int64 Js.Value.Tagged.jsTrue
                                else int64 Js.Value.Tagged.jsFalse)
                p.SourceMethod(
                    "toString",
                    "(function() { if (this === undefined) return '[object Undefined]'; if (this === null) return '[object Null]'; if (Array.isArray(this)) return '[object Array]'; if (typeof this === 'function') return '[object Function]'; if (typeof this === 'string' || this instanceof String) return '[object String]'; if (typeof this === 'number' || this instanceof Number) return '[object Number]'; if (typeof this === 'boolean' || this instanceof Boolean) return '[object Boolean]'; if (__isRegex(this)) return '[object RegExp]'; return '[object Object]'; })")

        definePrototype FunctionPrototype <|
            fun p ->
                p.CallMethod("call")
                p.Method(
                    "apply",
                    (fun self args ->
                        let thisArg =
                            if args.Length > 0 then args.[0]
                            else int64 Js.Value.Tagged.jsUndefined
                        let argsArrayBits =
                            if args.Length > 1 then args.[1]
                            else int64 Js.Value.Tagged.jsUndefined
                        self.Apply(thisArg, argsArrayBits)))
                p.SourceMethod(
                    "bind",
                    "(function(thisArg) { var fn = this; var boundArgs = []; for (var i = 1; i < arguments.length; i++) boundArgs.push(arguments[i]); return function() { var callArgs = []; for (var j = 0; j < boundArgs.length; j++) callArgs.push(boundArgs[j]); for (var k = 0; k < arguments.length; k++) callArgs.push(arguments[k]); return fn.apply(thisArg, callArgs); }; })")
                p.NativeBuiltinMethod0("toString", "to_string")

        definePrototype (GlobalBinding "__RegExpProto") <|
            fun p ->
                p.MethodV("toString", fun this _ ->
                    match tryGetRegexState this.Bits with
                    | Some(_, source, flags) ->
                        JsVal.FromBits (stringValue ("/" + source + "/" + regexFlagsText flags))
                    | None ->
                        JsVal.FromBits (stringValue "/(?:)/"))
                p.NativeBuiltinMethod1("test", "regex_test")
                p.MethodV("exec", fun this args ->
                    let input =
                        if args.Length > 0 then
                            Js.Runtime.NetRuntime.valueToString (JsValue.FromBits(int32 (Js.Runtime.NetRuntime.normalizeForwardedHeapValue args.[0])))
                        else
                            ""
                    match tryGetRegexState this.Bits with
                    | Some(ptr, source, flags) ->
                        let isGlobal = (flags &&& 1) <> 0
                        let fromPos = if isGlobal then max 0 (Marshal.ReadInt32(ptr + 4n)) else 0
                        let regex = createRegexForFlags source flags
                        let m = regex.Match(input, min fromPos input.Length)
                        if m.Success then
                            let resultBits = buildRegexMatchArray input m
                            if isGlobal then Marshal.WriteInt32(ptr + 4n, m.Index + m.Length)
                            JsVal.FromBits resultBits
                        else
                            if isGlobal then Marshal.WriteInt32(ptr + 4n, 0)
                            JsVal.FromBits (int64 jsNull)
                    | None ->
                        JsVal.FromBits (int64 jsNull))

        definePrototype (GlobalBinding "__DateProto") <|
            fun p ->
                p.SourceMethod("getTime", "(function() { return this.__ts; })")
                p.SourceMethod("valueOf", "(function() { return this.__ts; })")
                p.SourceMethod(
                    "getFullYear",
                    "(function() { var t = this.__ts; if (t < 0) return 1970; var days = Math.floor(t / 86400000); var y = 1970; while (true) { var isLeap = (y % 4 === 0 && y % 100 !== 0) || (y % 400 === 0); var diy = isLeap ? 366 : 365; if (days < diy) return y; days = days - diy; y = y + 1; } })")
                p.SourceMethod(
                    "getMonth",
                    "(function() { var t = this.__ts; if (t < 0) return 0; var days = Math.floor(t / 86400000); var y = 1970; while (true) { var isLeap = (y % 4 === 0 && y % 100 !== 0) || (y % 400 === 0); var diy = isLeap ? 366 : 365; if (days < diy) { var daysInMonth = [31, isLeap ? 29 : 28, 31, 30, 31, 30, 31, 31, 30, 31, 30, 31]; for (var mi = 0; mi < 12; mi++) { if (days < daysInMonth[mi]) return mi; days = days - daysInMonth[mi]; } return 11; } days = days - diy; y = y + 1; } })")
                p.SourceMethod(
                    "getDate",
                    "(function() { var t = this.__ts; if (t < 0) return 1; var days = Math.floor(t / 86400000); var y = 1970; while (true) { var isLeap = (y % 4 === 0 && y % 100 !== 0) || (y % 400 === 0); var diy = isLeap ? 366 : 365; if (days < diy) { var daysInMonth = [31, isLeap ? 29 : 28, 31, 30, 31, 30, 31, 31, 30, 31, 30, 31]; for (var mi = 0; mi < 12; mi++) { if (days < daysInMonth[mi]) return days + 1; days = days - daysInMonth[mi]; } return days + 1; } days = days - diy; y = y + 1; } })")
                p.SourceMethod("getHours", "(function() { return Math.floor(this.__ts / 3600000) % 24; })")
                p.SourceMethod("getMinutes", "(function() { return Math.floor(this.__ts / 60000) % 60; })")
                p.SourceMethod("getSeconds", "(function() { return Math.floor(this.__ts / 1000) % 60; })")
                p.SourceMethod("getMilliseconds", "(function() { return this.__ts % 1000; })")
                p.SourceMethod(
                    "toISOString",
                    "(function() { var d = this; var y = d.getFullYear(); var m = d.getMonth() + 1; var day = d.getDate(); var h = d.getHours(); var min = d.getMinutes(); var s = d.getSeconds(); var pad = function(n) { return n < 10 ? \"0\" + n : \"\" + n; }; return y + \"-\" + pad(m) + \"-\" + pad(day) + \"T\" + pad(h) + \":\" + pad(min) + \":\" + pad(s) + \".000Z\"; })")
                p.SourceMethod("toString", "(function() { return this.toISOString(); })")
                p.SourceMethod("toJSON", "(function() { return this.toISOString(); })")

        definePrototype (GlobalBinding "__StringProto") <|
            fun p ->
                p.NativeBuiltinMethod0("toString", "to_string")
                p.NativeBuiltinMethod0("valueOf", "to_string")
                p.NativeBuiltinMethod1("charAt", "method_str_charAt")
                p.NativeBuiltinMethod1("charCodeAt", "method_str_charCodeAt")
                p.NativeBuiltinMethod2("substring", "method_str_substring")
                p.NativeBuiltinMethod2("slice", "method_str_slice")
                p.NativeBuiltinMethod2("substr", "method_str_substr")
                p.NativeBuiltinMethod2("indexOf", "method_str_indexOf")
                p.NativeBuiltinMethod1("lastIndexOf", "method_str_lastIndexOf")
                p.NativeBuiltinMethod0("toUpperCase", "method_str_toUpperCase")
                p.NativeBuiltinMethod0("toLowerCase", "method_str_toLowerCase")
                p.NativeBuiltinMethod0("trim", "method_str_trim")
                p.NativeBuiltinMethod0("trimStart", "method_str_trimStart")
                p.NativeBuiltinMethod0("trimEnd", "method_str_trimEnd")
                p.NativeBuiltinMethod0("trimLeft", "method_str_trimStart")
                p.NativeBuiltinMethod0("trimRight", "method_str_trimEnd")
                p.SourceMethod("startsWith", "(function(prefix, position) { var self = __toStringNative(this); if (position !== undefined && position > 0) self = self.substring(position); return __strStartsWith(self, prefix); })")
                p.SourceMethod("endsWith", "(function(suffix, endPosition) { var self = __toStringNative(this); if (endPosition !== undefined) self = self.substring(0, endPosition); return __strEndsWith(self, suffix); })")
                p.SourceMethod("includes", "(function(search, fromIndex) { var self = __toStringNative(this); if (fromIndex !== undefined && fromIndex > 0) return self.indexOf(search, fromIndex) !== -1; return __strIncludes(self, search); })")
                p.NativeBuiltinMethod1("repeat", "method_str_repeat")
                p.NativeBuiltinMethod2("padStart", "method_str_padStart")
                p.NativeBuiltinMethod2("padEnd", "method_str_padEnd")
                p.MethodV("replace", fun this args ->
                    let self =
                        Js.Runtime.NetRuntime.valueToString
                            (JsValue.FromBits(int32 (Js.Runtime.NetRuntime.normalizeForwardedHeapValue this.Bits)))
                    let searchBits =
                        if args.Length > 0 then Js.Runtime.NetRuntime.normalizeForwardedHeapValue args.[0]
                        else stringValue "undefined"
                    let replacementBits =
                        if args.Length > 1 then Js.Runtime.NetRuntime.normalizeForwardedHeapValue args.[1]
                        else stringValue ""
                    let replacementVal = JsValue.FromBits(int32 replacementBits)
                    let mapReplacement (m: Match) =
                        // Temporary bring-up constraint: keep regex replacement on a
                        // managed shared path for string replacements. Function
                        // replacers can still fall back to the older source path later
                        // if needed, but they are not the active YouTube frontier.
                        let mutable text = Js.Runtime.NetRuntime.valueToString replacementVal
                        text <- text.Replace("$$", "$")
                        text <- text.Replace("$&", m.Value)
                        text <- text.Replace("$`", self.Substring(0, m.Index))
                        text <- text.Replace("$'", self.Substring(m.Index + m.Length))
                        for gi = m.Groups.Count - 1 downto 1 do
                            let g = m.Groups.[gi]
                            text <- text.Replace("$" + string gi, if g.Success then g.Value else "")
                        text
                    let resultVal =
                        match tryGetRegexState searchBits with
                        | Some(ptr, source, flags) ->
                            let regex = createRegexForFlags source flags
                            let evaluator = MatchEvaluator(fun m -> mapReplacement m)
                            let result =
                                if (flags &&& 1) <> 0 then
                                    Marshal.WriteInt32(ptr + 4n, 0)
                                    regex.Replace(self, evaluator)
                                else
                                    regex.Replace(self, evaluator, 1)
                            JsVal.FromBits (stringValue result)
                        | None ->
                            let replacementText = Js.Runtime.NetRuntime.valueToString replacementVal
                            let searchText = Js.Runtime.NetRuntime.valueToString (JsValue.FromBits(int32 searchBits))
                            let pos = self.IndexOf(searchText, StringComparison.Ordinal)
                            if pos < 0 then
                                JsVal.FromBits (stringValue self)
                            else
                                JsVal.FromBits (stringValue (self.Substring(0, pos) + replacementText + self.Substring(pos + searchText.Length)))
                    resultVal
                )
                p.MethodV("match", fun this args ->
                    let input =
                        Js.Runtime.NetRuntime.valueToString (JsValue.FromBits(int32 (Js.Runtime.NetRuntime.normalizeForwardedHeapValue this.Bits)))
                    let directPattern =
                        if args.Length > 0 then
                            let argBits = Js.Runtime.NetRuntime.normalizeForwardedHeapValue args.[0]
                            let argVal = JsValue.FromBits(int32 argBits)
                            if argVal.IsString then Some (Js.Runtime.NetRuntime.valueToString argVal, 0, None) else None
                        else
                            Some ("undefined", 0, None)
                    match directPattern with
                    | Some(source, flags, _) ->
                        let regex = createRegexForFlags source flags
                        let m = regex.Match(input)
                        if m.Success then JsVal.FromBits (buildRegexMatchArray input m) else JsVal.FromBits (int64 jsNull)
                    | None ->
                        match tryGetRegexState args.[0] with
                        | Some(ptr, source, flags) ->
                            let isGlobal = (flags &&& 1) <> 0
                            let regex = createRegexForFlags source flags
                            if isGlobal then
                                let ms = regex.Matches(input)
                                if ms.Count = 0 then
                                    JsVal.FromBits (int64 jsNull)
                                else
                                    let resultBits = arrayValue [||]
                                    for m in ms do
                                        ignore (arrayPushValue resultBits (stringValue m.Value))
                                    Marshal.WriteInt32(ptr + 4n, 0)
                                    JsVal.FromBits resultBits
                            else
                                let m = regex.Match(input)
                                if m.Success then JsVal.FromBits (buildRegexMatchArray input m) else JsVal.FromBits (int64 jsNull)
                        | None ->
                            JsVal.FromBits (int64 jsNull))
                p.MethodV("search", fun this args ->
                    let input =
                        Js.Runtime.NetRuntime.valueToString (JsValue.FromBits(int32 (Js.Runtime.NetRuntime.normalizeForwardedHeapValue this.Bits)))
                    let searchResult =
                        if args.Length = 0 then
                            let regex = createRegexWithOptions "undefined" RegexOptions.ECMAScript
                            let m = regex.Match(input)
                            if m.Success then m.Index else -1
                        else
                            let argBits = Js.Runtime.NetRuntime.normalizeForwardedHeapValue args.[0]
                            let argVal = JsValue.FromBits(int32 argBits)
                            if argVal.IsString then
                                let regex = createRegexWithOptions (Js.Runtime.NetRuntime.valueToString argVal) RegexOptions.ECMAScript
                                let m = regex.Match(input)
                                if m.Success then m.Index else -1
                            else
                                match tryGetRegexState argBits with
                                | Some(_, source, flags) ->
                                    let regex = createRegexForFlags source flags
                                    let m = regex.Match(input)
                                    if m.Success then m.Index else -1
                                | None -> -1
                    JsVal.FromBits (int64 (mkSmi searchResult)))
                p.SourceMethod("concat", "(function() { var self = __toStringNative(this); for (var i = 0; i < arguments.length; i++) self = self + arguments[i]; return self; })")

        definePrototype (GlobalBinding "__NumberProto") <|
            fun p ->
                p.MethodV("toString", fun this args ->
                    let nBits = numberPrimitiveBits this.Bits
                    let radix = args.Value(0)
                    // Temporary bring-up note:
                    // runtime-exec currently overflows through the source-compiled
                    // Number.prototype.toString path on primitive receivers
                    // (for example Number.MIN_SAFE_INTEGER.toString()). Keep this
                    // on a shared managed implementation for now and treat non-10
                    // radix arguments as base-10 until the generic primitive-call
                    // path is fixed.
                    if radix.IsUndefined then
                        JsVal.FromBits(stringValue (Js.Runtime.NetRuntime.valueToString (JsValue.FromBits(int32 nBits))))
                    else
                        let radixInt = radix.AsInt()
                        if radixInt = 10 then
                            JsVal.FromBits(stringValue (Js.Runtime.NetRuntime.valueToString (JsValue.FromBits(int32 nBits))))
                        else
                            JsVal.FromBits(stringValue (Js.Runtime.NetRuntime.valueToString (JsValue.FromBits(int32 nBits)))))
                p.MethodV("toLocaleString", fun this _ ->
                    let nBits = numberPrimitiveBits this.Bits
                    JsVal.FromBits(stringValue (Js.Runtime.NetRuntime.valueToString (JsValue.FromBits(int32 nBits)))))
                p.MethodV("valueOf", fun this _ ->
                    JsVal.FromBits(numberPrimitiveBits this.Bits))

        definePrototype (GlobalBinding "__BooleanProto") <|
            fun p ->
                p.SourceMethod("toString", "(function() { return this ? 'true' : 'false'; })")
                p.SourceMethod("valueOf", "(function() { return !!this; })")

        definePrototype (GlobalBinding "Object") <|
            fun p ->
                p.MethodV("keys", fun _this args ->
                    let objBits = args.Value(0).Bits
                    if objBits = int64 jsUndefined || objBits = int64 jsNull then
                        raise (System.Exception("TypeError: Cannot convert undefined or null to object"))
                    let keys =
                        Js.Runtime.NetRuntime.enumerateEnumerableKeys objBits
                        |> Array.map Js.Runtime.NetRuntime.normalizeForwardedHeapValue
                    JsVal.FromBits(arrayValue keys))
                p.MethodV("values", fun _this args ->
                    let objBits = args.Value(0).Bits
                    if objBits = int64 jsUndefined || objBits = int64 jsNull then
                        raise (System.Exception("TypeError: Cannot convert undefined or null to object"))
                    let keys = Js.Runtime.NetRuntime.enumerateEnumerableKeys objBits
                    let values =
                        keys
                        |> Array.map (fun keyBits ->
                            let keyNameBits = propertyKeyToInternalNameBits keyBits
                            let keyName = Js.Runtime.NetRuntime.valueToString (JsValue.FromBits(int32 keyNameBits))
                            Js.Runtime.NetRuntime.getNamedProperty objBits keyName)
                    JsVal.FromBits(arrayValue values))
                p.MethodV("entries", fun _this args ->
                    let objBits = args.Value(0).Bits
                    if objBits = int64 jsUndefined || objBits = int64 jsNull then
                        raise (System.Exception("TypeError: Cannot convert undefined or null to object"))
                    let keys = Js.Runtime.NetRuntime.enumerateEnumerableKeys objBits
                    JsVal.FromBits(
                        objectEntryPairsArray objBits keys (fun liveObjBits keyBits ->
                            let keyNameBits = propertyKeyToInternalNameBits keyBits
                            let keyName = Js.Runtime.NetRuntime.valueToString (JsValue.FromBits(int32 keyNameBits))
                            Js.Runtime.NetRuntime.getNamedProperty liveObjBits keyName)))
                p.SourceMethod(
                    "assign",
                    "(function(target) { if (target === null || target === undefined) throw new TypeError('Cannot convert undefined or null to object'); for (var i = 1; i < arguments.length; i++) { var src = arguments[i]; if (src !== null && src !== undefined) { for (var key in src) { if (Object.prototype.hasOwnProperty.call(src, key)) target[key] = src[key]; } } } return target; })")
                p.SourceMethod("defineProperty", "(function(obj, prop, desc) { return __definePropertyDirect(obj, prop, desc); })")
                p.MethodV("defineProperties", fun _this args ->
                    let objBits = args.Value(0).Bits
                    let propsBits = args.Value(1).Bits
                    JsVal.FromBits(
                        if objBits = int64 jsUndefined || objBits = int64 jsNull then
                            raise (System.Exception("TypeError: Cannot convert undefined or null to object"))
                        let propsVal = JsValue.FromBits(int32 propsBits)
                        if propsBits <> int64 jsUndefined && propsBits <> int64 jsNull && (propsVal.IsObject || propsVal.IsFunction) then
                            let rootStart = Js.Runtime.NetRuntime.pushTemporaryRoots [| objBits; propsBits |]
                            try
                                let rooted = Js.Runtime.NetRuntime.readTemporaryRoots rootStart 2
                                let liveTarget = rooted[0]
                                let liveProps = rooted[1]
                                let keys = Js.Runtime.NetRuntime.enumerateEnumerableKeys liveProps
                                for keyBits in keys do
                                    let liveKeyBits = Js.Runtime.NetRuntime.normalizeForwardedHeapValue keyBits
                                    let keyName = Js.Runtime.NetRuntime.valueToString (JsValue.FromBits(int32 liveKeyBits))
                                    let descBits =
                                        Js.Runtime.NetRuntime.getNamedProperty liveProps keyName
                                        |> Js.Runtime.NetRuntime.normalizeForwardedHeapValue
                                    applyDefinePropertyDirect liveTarget liveKeyBits descBits |> ignore
                            finally
                                Js.Runtime.NetRuntime.popTemporaryRoots rootStart
                        objBits))
                p.SourceMethod("getPrototypeOf", "(function(obj) { return __getPrototypeOfDirect(obj); })")
                p.MethodV("setPrototypeOf", fun _this args ->
                    JsVal.FromBits(applyObjectSetPrototypeOf (args.Value(0).Bits) (args.Value(1).Bits)))
                p.MethodV("create", fun _this args ->
                    JsVal.FromBits(applyObjectCreate (readCtx64 (int ContextOffsets.ObjectProtoAddr)) (args.Value(0).Bits) (args.Value(1).Bits)))
                p.SourceMethod("getOwnPropertyDescriptor", "(function(obj, prop) { return __getOwnPropertyDescriptorDirect(obj, prop); })")
                p.NativeBuiltinMethod1("getOwnPropertySymbols", "js_object_get_own_property_symbols")
                p.SourceMethod(
                    "getOwnPropertyNames",
                    "(function(obj) { if (obj === null || obj === undefined) throw new TypeError('Cannot convert undefined or null to object'); var src = obj; var out = []; for (var key in src) out.push(key); return out; })")
                p.MethodV("freeze", fun _this args ->
                    let objBits = args.Value(0).Bits
                    if isObjectLikeValueBits objBits then
                        setHiddenObjectFlag objBits Js.Runtime.NetRuntime.HiddenSlot.ObjectNonExtensible (int64 jsTrue)
                        setHiddenObjectFlag objBits Js.Runtime.NetRuntime.HiddenSlot.ObjectSealed (int64 jsTrue)
                        setHiddenObjectFlag objBits Js.Runtime.NetRuntime.HiddenSlot.ObjectFrozen (int64 jsTrue)
                    JsVal.FromBits(objBits))
                p.MethodV("seal", fun _this args ->
                    let objBits = args.Value(0).Bits
                    if isObjectLikeValueBits objBits then
                        setHiddenObjectFlag objBits Js.Runtime.NetRuntime.HiddenSlot.ObjectNonExtensible (int64 jsTrue)
                        setHiddenObjectFlag objBits Js.Runtime.NetRuntime.HiddenSlot.ObjectSealed (int64 jsTrue)
                    JsVal.FromBits(objBits))
                p.MethodV("isFrozen", fun _this args ->
                    let objBits = args.Value(0).Bits
                    let frozenBits = getHiddenObjectFlag objBits Js.Runtime.NetRuntime.HiddenSlot.ObjectFrozen
                    JsVal.FromBits(if frozenBits <> 0L && frozenBits <> int64 jsUndefined && frozenBits <> int64 jsFalse then int64 jsTrue else int64 jsFalse))
                p.MethodV("isSealed", fun _this args ->
                    let objBits = args.Value(0).Bits
                    let sealedBits = getHiddenObjectFlag objBits Js.Runtime.NetRuntime.HiddenSlot.ObjectSealed
                    JsVal.FromBits(if sealedBits <> 0L && sealedBits <> int64 jsUndefined && sealedBits <> int64 jsFalse then int64 jsTrue else int64 jsFalse))
                p.NativeBuiltinMethod1("fromEntries", "js_object_from_entries")
                p.NativeBuiltinMethod2("is", "js_same_value")
                p.MethodV("preventExtensions", fun _this args ->
                    let objBits = args.Value(0).Bits
                    if isObjectLikeValueBits objBits then
                        setHiddenObjectFlag objBits Js.Runtime.NetRuntime.HiddenSlot.ObjectNonExtensible (int64 jsTrue)
                    JsVal.FromBits(objBits))
                p.MethodV("isExtensible", fun _this args ->
                    let objBits = args.Value(0).Bits
                    let nonExtensibleBits = getHiddenObjectFlag objBits Js.Runtime.NetRuntime.HiddenSlot.ObjectNonExtensible
                    JsVal.FromBits(if nonExtensibleBits <> 0L && nonExtensibleBits <> int64 jsUndefined && nonExtensibleBits <> int64 jsFalse then int64 jsFalse else int64 jsTrue))
                p.NativeBuiltinMethod2("hasOwn", "js_object_has_own")

        definePrototype (GlobalBinding "Date") <|
            fun p ->
                p.SourceMethod("now", "(function() { return __dateNowNative(); })")
                p.SourceMethod("parse", "(function(_s) { return __dateNowNative(); })")
                p.SourceMethod("UTC", "(function(y, m, d, h, mn, s, ms) { return new Date(y, m, d || 1, h || 0, mn || 0, s || 0, ms || 0).getTime(); })")


let installSmokeObjects (methodBits: int64 option) =
    let extraProps =
        match methodBits with
        | Some bits -> [ { Name = "hasOwnNative"; Value = bits; Flags = PropertyFlags.method_ } ]
        | None -> []
    let proto =
        definePrototypeRaw {
            DebugName = Some "RuntimeDefinerProto"
            Prototype = Some (readCtx64 (int ContextOffsets.ObjectProtoAddr))
            SlotCapacity = Some 8
            Properties =
                [ { Name = "shared"; Value = int64 (mkSmi 41); Flags = PropertyFlags.method_ }
                  { Name = "kind"; Value = stringValue "proto"; Flags = PropertyFlags.data } ]
                @ extraProps
        }
    let obj =
        defineObjectRaw {
            DebugName = Some "RuntimeDefinerObj"
            Prototype = Some proto
            SlotCapacity = Some 8
            Properties =
                [ { Name = "own"; Value = int64 (mkSmi 7); Flags = PropertyFlags.data } ]
        }
    publishGlobal "__runtimeDefinerProto" proto
    publishGlobal "__runtimeDefinerObj" obj
    (proto, obj)
