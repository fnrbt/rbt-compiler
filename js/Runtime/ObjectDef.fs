/// Declarative runtime-side object/prototype builder.
///
/// This is a small managed API for defining JS objects, prototypes, and
/// constructor/prototype links without going through JS prelude code.
module Js.Runtime.ObjectDef

open System
open System.Collections.Generic
open System.Runtime.InteropServices
open System.Text.Json
open System.Text.RegularExpressions
open Microsoft.FSharp.Quotations
open Js.Value.Tagged
open Js.Runtime.Context
open Js.Runtime.Heap
open Js.Runtime.JsEntityDef
open Js.Compile
open Js.Object.JsObject
open Js.QuoteLang.TypedPtr
open Js.QuoteLang.QuoteLang

let private baselineV4Enabled () =
    Environment.GetEnvironmentVariable("JS_BASELINE_V4") = "1"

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
let mutable private createGeneratorIteratorObjectImpl : (int64 -> int64 -> int64 -> int64) option = None

let createGeneratorIteratorObject (genStateBits: int64) (bodyBits: int64) (thisBits: int64) =
    match createGeneratorIteratorObjectImpl with
    | Some impl -> impl genStateBits bodyBits thisBits
    | None -> int64 jsUndefined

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

let private isCallableBits (bits: int64) =
    let liveBits = Js.Runtime.NetRuntime.normalizeForwardedHeapValue bits
    let raw = int32 liveBits
    if Js.Value.Tagged.isHeap raw && raw <> 0 then
        let ptr = objectPtrFromVal liveBits |> resolveForwardedHeapPtr
        ptr <> 0n && (int64 (Marshal.ReadInt32(ptr)) &&& 0xFFL) = int64 HeapTag.Function
    else
        JsValue.FromBits(raw).IsFunction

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
    let nameSymbol = Js.Runtime.NameSymbols.internName propertyName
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
    let descriptorNameMatchesLocal (rawNameBits: int32) =
        if rawNameBits <> 0
           && Js.Value.Tagged.isHeap rawNameBits
           && Js.Value.Tagged.readHeapTagVal rawNameBits = HeapTag.String then
            try
                let actualName =
                    Js.Runtime.Heap.readString (nativeint (Js.Value.Tagged.heapAbsolute rawNameBits))
                actualName = propertyName
            with _ ->
                false
        else
            false

    let curShapeId = int64 (Marshal.ReadInt32(objPtr + 4n))
    let curTableIdx = curShapeId >>> 8
    let curBlockAddr = blockAddr curTableIdx
    let curPropCount = Marshal.ReadInt32(curBlockAddr)
    let traceHasOwn =
        System.Environment.GetEnvironmentVariable("JS_TRACE_HASOWN") = "1"
        && (propertyName = "a" || propertyName = "x")
    if traceHasOwn then
        let headerWord = Marshal.ReadInt32(objPtr)
        let shapeWord = Marshal.ReadInt32(objPtr + 4n)
        let slot0Word = Marshal.ReadInt32(objPtr + 8n)
        let slot1Word = Marshal.ReadInt32(objPtr + 12n)
        eprintfn "[hasOwn] obj=%d ptr=%d name=%s shape=0x%X props=%d"
            objBits
            (int64 objPtr - int64 Js.Value.Tagged.heapBase)
            propertyName
            curShapeId
            curPropCount
        eprintfn "[hasOwn-obj] header=0x%X shapeWord=0x%X slot0=0x%X slot1=0x%X"
            headerWord
            shapeWord
            slot0Word
            slot1Word

    let mutable found = false
    let mutable blkAddr = curBlockAddr
    let mutable bj = 0
    let mutable i = 0
    while i < curPropCount && not found do
        if bj >= maxPB then
            blkAddr <- nativeint (nextBlockAddrOf blkAddr)
            bj <- 0
        let pdAddr = propDescAddr blkAddr bj
        let nameHash = Marshal.ReadInt64(pdAddr)
        let rawNameBits = Marshal.ReadInt32(pdAddr + 12n)
        let descSymbol = Marshal.ReadInt32(pdAddr + 16n)
        let nameMatches = descriptorNameMatchesLocal rawNameBits
        if traceHasOwn then
            let rawNameText =
                if rawNameBits <> 0
                   && Js.Value.Tagged.isHeap rawNameBits
                   && Js.Value.Tagged.readHeapTagVal rawNameBits = HeapTag.String then
                    try
                        Js.Runtime.Heap.readString (nativeint (Js.Value.Tagged.heapAbsolute rawNameBits))
                    with _ ->
                        "<err>"
                else
                    "<non-string>"
            eprintfn "[hasOwn-desc] i=%d expectHash=0x%X hash=0x%X rawName=%d rawNameText=%s slotAndFlags=0x%X nameMatch=%b"
                i hash nameHash rawNameBits rawNameText (Marshal.ReadInt32(pdAddr + 8n)) nameMatches
        if (descSymbol <> Js.Runtime.NameSymbols.Invalid && descSymbol = nameSymbol)
           || nameHash = hash
           || nameMatches then
            let rawSlotAndFlags = Marshal.ReadInt32(pdAddr + 8n)
            let slotIdx = rawSlotAndFlags &&& 0xFFFF
            let slotVal = Marshal.ReadInt32(objPtr + nativeint (8 + slotIdx * 4))
            let rawFlags = (rawSlotAndFlags >>> 16) &&& 0xFF
            let effectiveFlags =
                if (rawFlags &&& 0x80) <> 0 then rawFlags &&& 0x7F
                else 7
            let hasAccessor = (effectiveFlags &&& 0x18) <> 0
            if traceHasOwn then
                eprintfn "[hasOwn-match] slot=%d slotVal=%d rawFlags=0x%X effective=0x%X accessor=%b"
                    slotIdx slotVal rawFlags effectiveFlags hasAccessor
            found <- int64 slotVal <> 7L || hasAccessor
        bj <- bj + 1
        i <- i + 1
    if traceHasOwn then
        eprintfn "[hasOwn-result] name=%s found=%b" propertyName found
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
        Js.Runtime.NetRuntime.setHiddenSlot objBits Js.Runtime.NetRuntime.HiddenSlot.ProtoShadow protoBits
        if heapTag = int64 HeapTag.Function then
            // Temporary bring-up note:
            // shared/source-compiled closures use +4 for funcIdx and +8 for
            // non-object metadata until a companion object exists. Mutating the
            // closure body as if it were a plain object corrupts the callable.
            // Keep function prototype state in the shared companion shadow path.
            let compPtr = ensureWritableTargetPtr objBits
            ()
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
                    Marshal.WriteInt32(dstPdAddr + 16n, Marshal.ReadInt32(srcPdAddr + 16n))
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
    let nameSymbol = Js.Runtime.NameSymbols.internName propertyName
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
    let descriptorNameMatchesLocal (rawNameBits: int32) =
        if rawNameBits <> 0
           && Js.Value.Tagged.isHeap rawNameBits
           && Js.Value.Tagged.readHeapTagVal rawNameBits = HeapTag.String then
            try
                let actualName =
                    Js.Runtime.Heap.readString (nativeint (Js.Value.Tagged.heapAbsolute rawNameBits))
                actualName = propertyName
            with _ ->
                false
        else
            false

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
        let rawNameBits0 = Marshal.ReadInt32(srcDesc0 + 12n)
        let nameHash0 = Marshal.ReadInt64(srcDesc0)
        let descSymbol0 = Marshal.ReadInt32(srcDesc0 + 16n)
        if (descSymbol0 <> Js.Runtime.NameSymbols.Invalid && descSymbol0 = nameSymbol)
           || nameHash0 = hash
           || descriptorNameMatchesLocal rawNameBits0 then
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
            let rawNameBits = Marshal.ReadInt32(srcDesc + 12n)
            let nameHash = Marshal.ReadInt64(srcDesc)
            let descSymbol = Marshal.ReadInt32(srcDesc + 16n)
            if (descSymbol <> Js.Runtime.NameSymbols.Invalid && descSymbol = nameSymbol)
               || nameHash = hash
               || descriptorNameMatchesLocal rawNameBits then
                (rawSI &&& 0xFFFF) ||| rawFlagBits
            else
                rawSI
        Marshal.WriteInt32(dstDesc + 8n, newSI)
        Marshal.WriteInt32(dstDesc + 12n, Marshal.ReadInt32(srcDesc + 12n))
        Marshal.WriteInt32(dstDesc + 16n, Marshal.ReadInt32(srcDesc + 16n))
        srcJ <- srcJ + 1
        dstJ <- dstJ + 1
        i <- i + 1

    Marshal.WriteInt32(objPtr + 4n, int32 newShapeId)

let private tryGetPropertyEffectiveFlagsNative (objBits: int64) (propertyName: string) =
    let objPtr = actualTargetPtr objBits
    let ctx = Context.contextPtr
    let hash = Js.Runtime.Builtins.hashPropertyName propertyName
    let nameSymbol = Js.Runtime.NameSymbols.internName propertyName
    let shapeTableBase = Marshal.ReadInt64(ctx + nativeint (int ContextOffsets.ShapeTableBase))
    let maxPB = MaxPropsPerBlock
    let shapeDescSize = int64 ShapeDescriptorSize
    let shapeHeaderSize = nativeint (Marshal.SizeOf<ShapeHeader>())
    let propDescSize = nativeint (Marshal.SizeOf<PropDescriptor>())
    let blockAddr (tableIndex: int64) = nativeint (shapeTableBase + tableIndex * shapeDescSize)
    let propCountOf (blkAddr: nativeint) = Marshal.ReadInt32(blkAddr)
    let nextBlockAddrOf (blkAddr: nativeint) =
        Marshal.ReadInt64(blkAddr + shapeHeaderSize + nativeint (MaxPropsPerBlock * int propDescSize))
    let propDescAddr (blkAddr: nativeint) (slotIndex: int) =
        blkAddr + shapeHeaderSize + nativeint (slotIndex * int propDescSize)
    let descriptorNameMatchesLocal (rawNameBits: int32) =
        if rawNameBits <> 0
           && Js.Value.Tagged.isHeap rawNameBits
           && Js.Value.Tagged.readHeapTagVal rawNameBits = HeapTag.String then
            try
                let actualName =
                    Js.Runtime.Heap.readString (nativeint (Js.Value.Tagged.heapAbsolute rawNameBits))
                actualName = propertyName
            with _ ->
                false
        else
            false
    let curShapeId = int64 (Marshal.ReadInt32(objPtr + 4n))
    let curTableIdx = curShapeId >>> 8
    let curBlockAddr = blockAddr curTableIdx
    let curPropCount = propCountOf curBlockAddr
    let mutable result = None
    let mutable blk = curBlockAddr
    let mutable j = 0
    let mutable i = 0
    while i < curPropCount && result.IsNone do
        if j >= maxPB then
            blk <- nativeint (nextBlockAddrOf blk)
            j <- 0
        let desc = propDescAddr blk j
        let rawNameBits = Marshal.ReadInt32(desc + 12n)
        let nameHash = Marshal.ReadInt64(desc)
        let descSymbol = Marshal.ReadInt32(desc + 16n)
        if (descSymbol <> Js.Runtime.NameSymbols.Invalid && descSymbol = nameSymbol)
           || nameHash = hash
           || descriptorNameMatchesLocal rawNameBits then
            let rawSlotAndFlags = Marshal.ReadInt32(desc + 8n)
            let rawFlags = (rawSlotAndFlags >>> 16) &&& 0xFF
            let effectiveFlags =
                if (rawFlags &&& 0x80) <> 0 then rawFlags &&& 0x7F
                else 7
            result <- Some effectiveFlags
        j <- j + 1
        i <- i + 1
    result

let private setPropertyFlagsNative (objBits: int64) (propertyName: string) (flags: PropertyFlags) =
    let rawFlags = (PropertyFlags.rawDescriptorBits flags >>> 16) &&& 0x7F
    setPropertyRawFlagsNative objBits propertyName rawFlags

let private defineObjectInternal (spec: ObjectSpec) =
    syncHeapFromContext ()
    let initialSlots =
        spec.SlotCapacity
        |> Option.defaultValue (max 8 (spec.Properties.Length + 2))
    let ptr = Heap.get().AllocObject(initialSlots)
    let bits = int64 (int32 (int64 ptr - int64 Js.Value.Tagged.heapBase))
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
            try
                setPropertyFlagsNative currentTargetBits prop.Name prop.Flags
            with
            | :? System.ArgumentException -> ()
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
        try
            setPropertyFlagsNative currentTargetBits property.Name property.Flags
        with
        | :? System.ArgumentException -> ()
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
        syncHeapFromContext ()
        if System.Environment.GetEnvironmentVariable("JS_TRACE_DEFINE_PROPERTY_ENTER") = "1" then
            eprintfn "[definePropertyDirect-enter] target=0x%X key=0x%X desc=0x%X"
                targetBits keyBits descBits
        let rootStart = Js.Runtime.NetRuntime.pushTemporaryRoots [| targetBits; keyBits; descBits |]
        try
            let currentTargetBits () =
                Js.Runtime.NetRuntime.readTemporaryRoots rootStart 1
                |> fun xs -> xs[0]
                |> Js.Runtime.NetRuntime.normalizeForwardedHeapValue
            let currentKeyBits () =
                Js.Runtime.NetRuntime.readTemporaryRoots (rootStart + 1) 1
                |> fun xs -> xs[0]
                |> Js.Runtime.NetRuntime.normalizeForwardedHeapValue
            let currentDescBits () =
                Js.Runtime.NetRuntime.readTemporaryRoots (rootStart + 2) 1
                |> fun xs -> xs[0]
                |> Js.Runtime.NetRuntime.normalizeForwardedHeapValue
            let normalizedKeyBits = propertyKeyToInternalNameBits (currentKeyBits ())
            let name = Js.Runtime.NetRuntime.valueToString (JsValue.FromBits(int32 normalizedKeyBits))
            let definePropertyResilient (valueBits: int64) (flags: PropertyFlags) =
                let liveTargetBits = currentTargetBits ()
                try
                    defineProperty liveTargetBits { Name = name; Value = valueBits; Flags = flags }
                with
                | :? System.ArgumentException ->
                    Js.Runtime.NetRuntime.setNamedPropertySafe liveTargetBits name valueBits
                | _ ->
                    Js.Runtime.NetRuntime.setNamedPropertySafe liveTargetBits name valueBits
            let liveDescBits = currentDescBits ()
            let valueBits = Js.Runtime.NetRuntime.getOwnNamedPropertyDirect liveDescBits "value" |> Js.Runtime.NetRuntime.normalizeForwardedHeapValue
            let writableBits = Js.Runtime.NetRuntime.getOwnNamedPropertyDirect liveDescBits "writable" |> Js.Runtime.NetRuntime.normalizeForwardedHeapValue
            let enumerableBits = Js.Runtime.NetRuntime.getOwnNamedPropertyDirect liveDescBits "enumerable" |> Js.Runtime.NetRuntime.normalizeForwardedHeapValue
            let configurableBits = Js.Runtime.NetRuntime.getOwnNamedPropertyDirect liveDescBits "configurable" |> Js.Runtime.NetRuntime.normalizeForwardedHeapValue
            let getterBits = Js.Runtime.NetRuntime.getOwnNamedPropertyDirect liveDescBits "get" |> Js.Runtime.NetRuntime.normalizeForwardedHeapValue
            let setterBits = Js.Runtime.NetRuntime.getOwnNamedPropertyDirect liveDescBits "set" |> Js.Runtime.NetRuntime.normalizeForwardedHeapValue
            if System.Environment.GetEnvironmentVariable("JS_TRACE_DEFINE_PROPERTY_ENTER") = "1" then
                eprintfn "[definePropertyDirect-decoded] target=0x%X name=%s desc=0x%X value=0x%X writable=0x%X enumerable=0x%X configurable=0x%X get=0x%X set=0x%X"
                    (currentTargetBits ()) name liveDescBits valueBits writableBits enumerableBits configurableBits getterBits setterBits
            let flagValue bits =
                bits <> 0L
                && bits <> int64 jsUndefined
                && bits <> int64 jsNull
                && bits <> int64 jsFalse
            let hasGetterValue = getterBits <> int64 jsUndefined && getterBits <> int64 jsNull
            let hasSetterValue = setterBits <> int64 jsUndefined && setterBits <> int64 jsNull
            let getterIsCallable = isCallableBits getterBits
            let setterIsCallable = isCallableBits setterBits
            let getterLooksCallable = getterIsCallable || (getterBits &&& 7L) = 0L
            let setterLooksCallable = setterIsCallable || (setterBits &&& 7L) = 0L
            if hasGetterValue && not getterLooksCallable then
                let getterText =
                    try JsValue.FromBits(int32 getterBits).ToString()
                    with _ -> sprintf "bits=%d" getterBits
                raise (System.Exception(sprintf "TypeError: Getter must be a function (prop=%s getter=%s bits=%d desc=%d)" name getterText getterBits liveDescBits))
            if hasSetterValue && not setterLooksCallable then
                let setterText =
                    try JsValue.FromBits(int32 setterBits).ToString()
                    with _ -> sprintf "bits=%d" setterBits
                raise (System.Exception(sprintf "TypeError: Setter must be a function (prop=%s setter=%s bits=%d desc=%d)" name setterText setterBits liveDescBits))
            let hasGetter = hasGetterValue && getterLooksCallable
            let hasSetter = hasSetterValue && setterLooksCallable
            let writable = flagValue writableBits
            let enumerable = flagValue enumerableBits
            let configurable = flagValue configurableBits
            if hasGetter || hasSetter then
                let baseValue =
                    if hasGetter then getterBits
                    elif hasSetter then setterBits
                    else int64 jsUndefined
                let liveTargetBits = currentTargetBits ()
                Js.Runtime.NetRuntime.setNamedPropertySafe liveTargetBits name baseValue
                definePropertyResilient baseValue (PropertyFlags.create false enumerable configurable)
                let liveTargetBits = currentTargetBits ()
                if hasGetter && hasSetter then
                    Js.Runtime.NetRuntime.setNamedPropertySafe liveTargetBits ("__set_" + name) setterBits
                if hasGetter then
                    Js.Runtime.NetRuntime.setHiddenAccessorGetter liveTargetBits name getterBits
                if hasSetter then
                    Js.Runtime.NetRuntime.setHiddenAccessorSetter liveTargetBits name setterBits
                let mutable rawFlags = 0
                if writable then rawFlags <- rawFlags ||| 1
                if enumerable then rawFlags <- rawFlags ||| 2
                if configurable then rawFlags <- rawFlags ||| 4
                if hasGetter then rawFlags <- rawFlags ||| 8
                if hasSetter then rawFlags <- rawFlags ||| 16
                try
                    setPropertyRawFlagsNative (currentTargetBits ()) name rawFlags
                with
                | :? System.ArgumentException -> ()
                | _ -> ()
                let liveTargetBits = currentTargetBits ()
                let liveAccessorValue = if hasGetter then getterBits else int64 jsUndefined
                Js.Runtime.NetRuntime.setNamedPropertySafe liveTargetBits name liveAccessorValue
            else
                let liveTargetBits = currentTargetBits ()
                Js.Runtime.NetRuntime.clearHiddenAccessorPair liveTargetBits name
                let flags = PropertyFlags.create writable enumerable configurable
                Js.Runtime.NetRuntime.setNamedPropertySafe liveTargetBits name valueBits
                if System.Environment.GetEnvironmentVariable("JS_TRACE_DEFINE_PROPERTY_DIRECT") = "1"
                   && (name = "CLOSURE_FLAGS"
                       || name = "yt"
                       || name = "findLastIndex"
                       || name = "parseInt"
                       || name = "withResolvers"
                       || name = "x") then
                    eprintfn "[definePropertyDirect] target=%d key=%s desc=%d value=%d writable=%d enumerable=%d configurable=%d"
                        liveTargetBits name liveDescBits valueBits writableBits enumerableBits configurableBits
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
                if System.Environment.GetEnvironmentVariable("JS_TRACE_DEFINE_PROPERTY_ENTER") = "1" then
                    let liveTargetBits = currentTargetBits ()
                    let readBack = Js.Runtime.NetRuntime.getNamedProperty liveTargetBits name |> Js.Runtime.NetRuntime.normalizeForwardedHeapValue
                    eprintfn "[definePropertyDirect-readback] target=0x%X name=%s readBack=0x%X"
                        liveTargetBits name readBack
                if System.Environment.GetEnvironmentVariable("JS_TRACE_DEFINE_PROPERTY_DIRECT") = "1"
                   && (name = "findLastIndex" || name = "parseInt" || name = "withResolvers" || name = "x") then
                    let liveTargetBits = currentTargetBits ()
                    let readBack = Js.Runtime.NetRuntime.getNamedProperty liveTargetBits name
                    eprintfn "[definePropertyDirect-post] target=%d key=%s readBack=%d"
                        liveTargetBits name readBack
        finally
            Js.Runtime.NetRuntime.popTemporaryRoots rootStart
    targetBits

let applyGetOwnPropertyDescriptorDirect (objectProtoBits: int64) (targetBits: int64) (keyBits: int64) =
    if targetBits = int64 jsUndefined || targetBits = int64 jsNull || targetBits = 0L then
        int64 jsUndefined
    else
        let name = propertyKeyToInternalName keyBits
        let traceDesc =
            System.Environment.GetEnvironmentVariable("JS_TRACE_DESC") = "1"
            && (name = "a" || name = "x")
        let own = hasOwnNamedProperty targetBits name
        if traceDesc then
            let objPtr = actualTargetPtr targetBits
            let shapeId = int64 (Marshal.ReadInt32(objPtr + 4n))
            let directRead =
                try Js.Runtime.NetRuntime.getNamedProperty targetBits name
                with _ -> int64 jsUndefined
            eprintfn "[getOwnPropDesc] target=%d ptr=%d name=%s own=%b shape=0x%X direct=%d"
                targetBits
                (int64 objPtr - int64 Js.Value.Tagged.heapBase)
                name
                own
                shapeId
                directRead
        if own then
            let valueBits = Js.Runtime.NetRuntime.getNamedProperty targetBits name
            let effectiveFlags = tryGetPropertyEffectiveFlagsNative targetBits name |> Option.defaultValue 7
            let enumerableBits = if (effectiveFlags &&& 2) <> 0 then int64 jsTrue else int64 jsFalse
            let configurableBits = if (effectiveFlags &&& 4) <> 0 then int64 jsTrue else int64 jsFalse
            let writableBits = if (effectiveFlags &&& 1) <> 0 then int64 jsTrue else int64 jsFalse
            let getterBits =
                Js.Runtime.NetRuntime.tryGetHiddenAccessorGetter targetBits name
                |> Js.Runtime.NetRuntime.normalizeForwardedHeapValue
            let setterBits =
                Js.Runtime.NetRuntime.tryGetHiddenAccessorSetter targetBits name
                |> Js.Runtime.NetRuntime.normalizeForwardedHeapValue
            let hasAccessor = getterBits <> int64 jsUndefined || setterBits <> int64 jsUndefined
            let props =
                let baseProps =
                    [ { Name = "enumerable"; Value = enumerableBits; Flags = PropertyFlags.data }
                      { Name = "configurable"; Value = configurableBits; Flags = PropertyFlags.data } ]
                if hasAccessor then
                    baseProps
                    @ [ if getterBits <> int64 jsUndefined then
                            { Name = "get"; Value = getterBits; Flags = PropertyFlags.data }
                        if setterBits <> int64 jsUndefined then
                            { Name = "set"; Value = setterBits; Flags = PropertyFlags.data } ]
                else
                    baseProps
                    @ [ { Name = "value"; Value = valueBits; Flags = PropertyFlags.data }
                        { Name = "writable"; Value = writableBits; Flags = PropertyFlags.data } ]
            let descBits =
                defineObjectRaw {
                    DebugName = Some "getOwnPropertyDescriptorResult"
                    Prototype = Some objectProtoBits
                    SlotCapacity = Some 4
                    Properties = props
                }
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

let private defineObjectGetOwnPropertyDescriptorMethod
    (jit: Js.Asm.Jit.JitCompiler)
    (targetBits: int64)
    =
    let codeAddr = Compile.compileJsObjectGetOwnPropertyDescriptorMethodAdapter jit
    let methodBits = int64 (BridgeClass.createFunction codeAddr)
    defineProperty targetBits { Name = "getOwnPropertyDescriptor"; Value = methodBits; Flags = PropertyFlags.method_ }
    methodBits

let private defineObjectHasOwnMethod
    (jit: Js.Asm.Jit.JitCompiler)
    (targetBits: int64)
    =
    let codeAddr = Compile.compileJsObjectHasOwnMethodAdapter jit
    let methodBits = int64 (BridgeClass.createFunction codeAddr)
    defineProperty targetBits { Name = "hasOwn"; Value = methodBits; Flags = PropertyFlags.method_ }
    methodBits

let private defineObjectFromEntriesMethod
    (jit: Js.Asm.Jit.JitCompiler)
    (targetBits: int64)
    =
    let codeAddr = Compile.compileJsObjectFromEntriesMethodAdapter jit
    let methodBits = int64 (BridgeClass.createFunction codeAddr)
    defineProperty targetBits { Name = "fromEntries"; Value = methodBits; Flags = PropertyFlags.method_ }
    methodBits

let private defineNativeMethodCode0 (jit: Js.Asm.Jit.JitCompiler) (builtinAddr: int64) =
    Compile.compileJsMethodBuiltinAdapter0 jit builtinAddr

let private defineNativeMethodCode1 (jit: Js.Asm.Jit.JitCompiler) (builtinAddr: int64) =
    Compile.compileJsMethodBuiltinAdapter1 jit builtinAddr

let private defineNativeMethodCode2 (jit: Js.Asm.Jit.JitCompiler) (builtinAddr: int64) =
    Compile.compileJsMethodBuiltinAdapter2 jit builtinAddr

let private defineNativeMethodCode3 (jit: Js.Asm.Jit.JitCompiler) (builtinAddr: int64) =
    Compile.compileJsMethodBuiltinAdapter3 jit builtinAddr

let private defineNativeMethodCodeVarargsPush (jit: Js.Asm.Jit.JitCompiler) (builtinAddr: int64) =
    let lenAddr = Js.Runtime.BuiltinRegistry.getAddress "arr_len_smi"
    Compile.compileJsMethodBuiltinVarargsPushAdapter jit builtinAddr lenAddr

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

let private defineBuiltinFunctionProperty2
    (jit: Js.Asm.Jit.JitCompiler)
    (targetBits: int64)
    (name: string)
    (flags: PropertyFlags)
    (builtinName: string)
    =
    let methodBits = defineBuiltinFunctionValue2 jit builtinName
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

let defineNativeBuiltinMethodPropertyPushVarArgs
    (jit: Js.Asm.Jit.JitCompiler)
    (targetBits: int64)
    (name: string)
    (flags: PropertyFlags)
    (builtinName: string)
    =
    let codeAddr = defineNativeMethodCodeVarargsPush jit (builtinAddress builtinName)
    let methodBits = int64 (BridgeClass.createFunction codeAddr)
    defineProperty targetBits { Name = name; Value = methodBits; Flags = flags }
    methodBits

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

let private sourceMethodCache = System.Collections.Generic.Dictionary<string, Js.Compile.Compile.CompiledFuncWithHeap>()

let clearSourceMethodCacheForTesting () =
    sourceMethodCache.Clear()

let private normalizeSourceMethodSource (source: string) =
    Regex.Replace(source.Trim(), @"\s+", " ")

let private sourceMethodSnippet (source: string) =
    let s = source.Replace('\n', ' ').Replace('\r', ' ')
    if s.Length > 96 then s.Substring(0, 96) + "..."
    else s

let private sourceStringValue (value: string) =
    syncHeapFromContext ()
    let bits = int64 (Heap.get().AllocStringValue(value).Bits)
    syncAllocPtrToContext ()
    bits

let private sourceArrayValue (items: int64 array) =
    let rootStart = Js.Runtime.NetRuntime.pushTemporaryRoots items
    syncHeapFromContext ()
    try
        let heap = Heap.get()
        let len = items.Length
        let ptr = heap.AllocRaw(8 + len * 4)
        let rootedItems = Js.Runtime.NetRuntime.readTemporaryRoots rootStart len
        Marshal.WriteInt32(ptr, 4 ||| (0x42 <<< 8) ||| (len <<< 16))
        Marshal.WriteInt32(ptr + 4n, mkSmi len)
        for i = 0 to len - 1 do
            Marshal.WriteInt32(ptr + nativeint (8 + i * 4), int32 rootedItems.[i])
        syncAllocPtrToContext ()
        int64 (int32 (int64 ptr - int64 Js.Value.Tagged.heapBase))
    finally
        Js.Runtime.NetRuntime.popTemporaryRoots rootStart

let private sourceEmptyArrayValue () =
    sourceArrayValue [||]

let private objectPrototypeToStringBits (thisBits: int64) =
    let bits = Js.Runtime.NetRuntime.normalizeForwardedHeapValue thisBits
    if bits = int64 jsUndefined then
        sourceStringValue "[object Undefined]"
    elif bits = int64 jsNull then
        sourceStringValue "[object Null]"
    else
        let raw = int32 bits
        let tag =
            if raw <> 0 && isHeap raw then
                Some (int (Js.Value.Tagged.readHeapTagVal raw))
            else
                None
        let label =
            match tag with
            | Some t when t = int HeapTag.Array -> "Array"
            | Some t when t = int HeapTag.Function -> "Function"
            | Some t when t = int HeapTag.String -> "String"
            | Some t when t = int HeapTag.Number -> "Number"
            | Some t when t = int HeapTag.RegExp -> "RegExp"
            | Some t when t = int HeapTag.Symbol -> "Symbol"
            | _ ->
                let value = JsValue.FromBits(raw)
                if value.IsString then "String"
                elif value.IsNumber then "Number"
                elif value.IsBool then "Boolean"
                else "Object"
        sourceStringValue ("[object " + label + "]")

let private boolPrimitiveBits (bits: int64) =
    let bits = Js.Runtime.NetRuntime.normalizeForwardedHeapValue bits
    if bits = int64 jsFalse || bits = int64 jsUndefined || bits = int64 jsNull then
        int64 jsFalse
    else
        let value = JsValue.FromBits(int32 bits)
        if (value.IsSmi && value.ToSmi() = 0) || (value.IsInt32 && value.ToInt32() = 0) then int64 jsFalse
        else int64 jsTrue

let private tryDefineBaselineV4SourceMethod (jit: Js.Asm.Jit.JitCompiler) (source: string) =
    let normalized = normalizeSourceMethodSource source
    if normalized.Contains("if (this === undefined) return '[object Undefined]'") then
        Some (defineMethodValue jit "Object.prototype.toString" (fun thisBits _ ->
            objectPrototypeToStringBits thisBits))
    elif normalized = "(function() { return this ? 'true' : 'false'; })" then
        Some (defineMethodValue jit "Boolean.prototype.toString" (fun thisBits _ ->
            if boolPrimitiveBits thisBits = int64 jsTrue then sourceStringValue "true" else sourceStringValue "false"))
    elif normalized = "(function() { return !!this; })" then
        Some (defineMethodValue jit "Boolean.prototype.valueOf" (fun thisBits _ ->
            boolPrimitiveBits thisBits))
    elif normalized = "(function() { this.defaultPrevented = true; })" then
        Some (defineMethodValue jit "Event.preventDefault" (fun thisBits _ ->
            Js.Runtime.NetRuntime.setNamedPropertySafe thisBits "defaultPrevented" (int64 jsTrue)
            int64 jsUndefined))
    elif normalized.Contains("globalThis.__promiseUnhandledQueue") && normalized.Contains("window.dispatchEvent") then
        Some (defineMethodValue jit "Promise.unhandledRejectionDispatch" (fun _ _ ->
            let queueBits =
                Js.Runtime.NetRuntime.getGlobalProperty "__promiseUnhandledQueue"
                |> Js.Runtime.NetRuntime.normalizeForwardedHeapValue
            Js.Runtime.NetRuntime.setGlobalProperty "__promiseUnhandledQueue" (sourceEmptyArrayValue ())
            let winBits =
                Js.Runtime.NetRuntime.getGlobalProperty "window"
                |> Js.Runtime.NetRuntime.normalizeForwardedHeapValue
            let dispatchBits =
                if winBits <> int64 jsUndefined && winBits <> int64 jsNull && winBits <> 0L then
                    Js.Runtime.NetRuntime.getNamedProperty winBits "dispatchEvent"
                    |> Js.Runtime.NetRuntime.normalizeForwardedHeapValue
                else
                    int64 jsUndefined
            if JsValue.FromBits(int32 dispatchBits).IsFunction then
                let lenBits =
                    Js.Runtime.NetRuntime.getNamedProperty queueBits "length"
                    |> Js.Runtime.NetRuntime.normalizeForwardedHeapValue
                let lenValue = JsValue.FromBits(int32 lenBits)
                let len =
                    if lenValue.IsSmi then max 0 (lenValue.ToSmi())
                    elif lenValue.IsInt32 then max 0 (lenValue.ToInt32())
                    else 0
                for i = 0 to len - 1 do
                    let evBits =
                        Js.Runtime.Builtins.obj_get_by_val queueBits (int64 (mkSmi i))
                        |> Js.Runtime.NetRuntime.normalizeForwardedHeapValue
                    if evBits <> int64 jsUndefined && evBits <> int64 jsNull && evBits <> 0L then
                        Compile.invokeFnApplyManaged jit dispatchBits winBits (sourceArrayValue [| evBits |])
                        |> ignore
            int64 jsUndefined))
    else
        None

let private isBaselineV4DeferredArraySourceMethod (name: string) (source: string) =
    let normalized = normalizeSourceMethodSource source
    match name with
    | "forEach"
    | "map"
    | "filter"
    | "find"
    | "findIndex"
    | "every"
    | "some" ->
        normalized.Contains("var self = this; var len = self.length >>> 0")
    | "reduce"
    | "reduceRight" ->
        normalized.Contains("Reduce of empty array with no initial value")
    | "concat" ->
        normalized.Contains("Array.isArray(arg)")
    | _ ->
        false

let defineMethodValueFromSource (jit: Js.Asm.Jit.JitCompiler) (source: string) =
    if baselineV4Enabled () then
        match tryDefineBaselineV4SourceMethod jit source with
        | Some bits -> bits
        | None when Environment.GetEnvironmentVariable("JS_BASELINE_V4_FAIL_UNSUPPORTED") = "1" ->
            failwithf "B4 unsupported source method: %s" (sourceMethodSnippet source)
        | None -> defineMethodValue jit "sourceMethod.threadedStub" (fun _ _ -> int64 jsUndefined)
    else
        let traceSourceBootstrap =
            System.Environment.GetEnvironmentVariable("JS_BROWSER_DEBUG") = "1"
            || System.Environment.GetEnvironmentVariable("JS_TRACE_SOURCE_METHOD_BITS") = "1"
        let sourceSnippet = sourceMethodSnippet source
        if traceSourceBootstrap then
            eprintfn "[source-bootstrap] compile-start %s" sourceSnippet
        let func =
            match sourceMethodCache.TryGetValue source with
            | true, cached -> cached
            | _ ->
                let compiled = Compile.compileSharedRuntimeWithFunctions jit source
                sourceMethodCache.[source] <- compiled
                compiled
        if traceSourceBootstrap then
            eprintfn "[source-bootstrap] compile-done %s" sourceSnippet
        let bits = Compile.runWithHeap func
        if traceSourceBootstrap then
            eprintfn "[source-bootstrap] exec-done bits=0x%X %s" bits sourceSnippet
        if System.Environment.GetEnvironmentVariable("JS_TRACE_SOURCE_METHOD_BITS") = "1" then
            let raw = int32 bits
            if Js.Value.Tagged.isHeap raw && int (Js.Value.Tagged.readHeapTagVal raw) = 3 then
                let absPtr = nativeint (int64 Js.Value.Tagged.heapBase + bits)
                let funcIdxSmi = System.Runtime.InteropServices.Marshal.ReadInt32(absPtr + 4n)
                let funcIdx = funcIdxSmi >>> 3
                let codeAddr = Js.Runtime.FuncTable.lookup funcIdx
                printfn "  source_method bits=%d funcIdx=%d code=0x%X src=%s" bits funcIdx codeAddr sourceSnippet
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

let private propertyFlagsFromAttrs (attrs: Js.Runtime.JsEntityDef.PropertyAttrs) =
    PropertyFlags.create attrs.Writable attrs.Enumerable attrs.Configurable

let private realizeValueDef (jit: Js.Asm.Jit.JitCompiler) = function
    | Js.Runtime.JsEntityDef.ValueDef.Constant bits -> bits
    | Js.Runtime.JsEntityDef.ValueDef.RuntimeMethod(name, impl) -> defineMethodValue jit name impl
    | Js.Runtime.JsEntityDef.ValueDef.ManagedServiceMethod(name, impl) -> defineMethodValue jit name impl
    | Js.Runtime.JsEntityDef.ValueDef.SourceMethod source -> defineMethodValueFromSource jit source
    | Js.Runtime.JsEntityDef.ValueDef.NativeBuiltin(builtinName, arityHint) ->
        match arityHint with
        | Some 0 -> defineBuiltinFunctionValue0 jit builtinName
        | Some 1 -> defineBuiltinFunctionValue1 jit builtinName
        | Some 2 -> defineBuiltinFunctionValue2 jit builtinName
        | Some 3 -> defineBuiltinFunctionValue3 jit builtinName
        | Some n -> invalidArg "arityHint" (sprintf "Unsupported builtin arity hint: %d" n)
        | None -> defineBuiltinFunctionValue0 jit builtinName

let private memberKeyToKeyedSpec (key: Js.Runtime.JsEntityDef.MemberKey) (valueBits: int64) (flags: PropertyFlags) =
    let keySpec =
        match key with
        | Js.Runtime.JsEntityDef.StringKey name -> NamedKey name
        | Js.Runtime.JsEntityDef.SymbolValueKey bits -> SymbolKey bits
    {
        Key = keySpec
        Value = valueBits
        Flags = flags
    }

let private defineAccessorByKey (targetBits: int64) (key: Js.Runtime.JsEntityDef.MemberKey) (getterBits: int64 option) (setterBits: int64 option) (attrs: Js.Runtime.JsEntityDef.PropertyAttrs) =
    let keyBits =
        match key with
        | Js.Runtime.JsEntityDef.StringKey name -> int64 (Heap.allocStringValue name).Bits
        | Js.Runtime.JsEntityDef.SymbolValueKey bits -> bits
    let objectProtoBits = readCtx64 (int ContextOffsets.ObjectProtoAddr)
    let descBits =
        defineObjectRaw {
            DebugName = Some "entityAccessorDesc"
            Prototype = Some objectProtoBits
            SlotCapacity = Some 4
            Properties = []
        }
    let enumerableBits = if attrs.Enumerable then int64 jsTrue else int64 jsFalse
    let configurableBits = if attrs.Configurable then int64 jsTrue else int64 jsFalse
    defineProperty descBits { Name = "enumerable"; Value = enumerableBits; Flags = PropertyFlags.data }
    defineProperty descBits { Name = "configurable"; Value = configurableBits; Flags = PropertyFlags.data }
    match getterBits with
    | Some bits -> defineProperty descBits { Name = "get"; Value = bits; Flags = PropertyFlags.data }
    | None -> ()
    match setterBits with
    | Some bits -> defineProperty descBits { Name = "set"; Value = bits; Flags = PropertyFlags.data }
    | None -> ()
    ignore (applyDefinePropertyDirect targetBits keyBits descBits)

let private realizeMemberDef (jit: Js.Asm.Jit.JitCompiler) (targetBits: int64) (memberDef: Js.Runtime.JsEntityDef.MemberDef) =
    let valueBits = realizeValueDef jit memberDef.Value
    defineKeyedProperty targetBits (memberKeyToKeyedSpec memberDef.Key valueBits (propertyFlagsFromAttrs memberDef.Attrs))
    valueBits

let private realizeAccessorDef (jit: Js.Asm.Jit.JitCompiler) (targetBits: int64) (accessorDef: Js.Runtime.JsEntityDef.AccessorDef) =
    let getterBits = accessorDef.Getter |> Option.map (realizeValueDef jit)
    let setterBits = accessorDef.Setter |> Option.map (realizeValueDef jit)
    defineAccessorByKey targetBits accessorDef.Key getterBits setterBits accessorDef.Attrs

let private realizeEntityMember (jit: Js.Asm.Jit.JitCompiler) (targetBits: int64) = function
    | Js.Runtime.JsEntityDef.ValueMember memberDef ->
        ignore (realizeMemberDef jit targetBits memberDef)
    | Js.Runtime.JsEntityDef.AccessorMember accessorDef ->
        realizeAccessorDef jit targetBits accessorDef

let private initializeHiddenSlots (targetBits: int64) (hiddenSlots: Js.Runtime.JsEntityDef.HiddenSlotInit list) =
    for hiddenInit in hiddenSlots do
        match hiddenInit.Value with
        | Some bits -> Js.Runtime.NetRuntime.setHiddenSlot targetBits hiddenInit.Slot bits
        | None -> ()

let private realizePrototypeDef (jit: Js.Asm.Jit.JitCompiler) (protoDef: Js.Runtime.JsEntityDef.PrototypeDef) =
    let protoBits =
        definePrototypeRaw {
            DebugName = protoDef.DebugName
            Prototype = Some (protoDef.PrototypeOf())
            SlotCapacity = protoDef.SlotCapacity
            Properties = []
        }
    initializeHiddenSlots protoBits protoDef.HiddenSlots
    for memberDef in protoDef.Members do
        realizeEntityMember jit protoBits memberDef
    protoBits

let private realizeClassDef (jit: Js.Asm.Jit.JitCompiler) (classDef: Js.Runtime.JsEntityDef.ClassDef) =
    let instanceProtoBits = realizePrototypeDef jit classDef.InstancePrototype
    let ctorBits = realizeValueDef jit classDef.Constructor
    initializeHiddenSlots ctorBits classDef.HiddenSlots
    setPrototypeBits ctorBits (classDef.ConstructorPrototype())
    defineProperty ctorBits { Name = "prototype"; Value = instanceProtoBits; Flags = PropertyFlags.method_ }
    defineProperty instanceProtoBits { Name = "constructor"; Value = ctorBits; Flags = PropertyFlags.method_ }
    for memberDef in classDef.StaticMembers do
        realizeEntityMember jit ctorBits memberDef
    ctorBits, instanceProtoBits

/// Runtime-owned class/prototype handle.
///
/// Runtime classes are not page-visible by default. Many host/runtime objects need
/// a stable prototype and instance factory without publishing either value on
/// globalThis/window. Code that wants exposure must call publishRuntimeClassConstructor
/// explicitly.
type RuntimeClass = {
    Name: string
    PrototypeBits: int64
    ConstructorBits: int64 option
}

/// Create a runtime-owned class/prototype. This does not publish anything to JS globals.
let createRuntimeClass
    (jit: Js.Asm.Jit.JitCompiler)
    (name: string)
    (prototypeOf: unit -> int64)
    (slotCapacity: int option)
    (members: Js.Runtime.JsEntityDef.EntityMember list)
    : RuntimeClass =
    let protoBits =
        realizePrototypeDef jit {
            DebugName = Some (name + ".prototype")
            PrototypeOf = prototypeOf
            SlotCapacity = slotCapacity
            HiddenSlots = []
            Members = members
        }
    {
        Name = name
        PrototypeBits = protoBits
        ConstructorBits = None
    }

/// Create a runtime-owned class from a declarative class definition. This does not
/// publish anything to JS globals.
let createRuntimeClassFromDefinition
    (jit: Js.Asm.Jit.JitCompiler)
    (classDef: Js.Runtime.JsEntityDef.ClassDef)
    : RuntimeClass =
    let ctorBits, protoBits = realizeClassDef jit classDef
    {
        Name = classDef.Name
        PrototypeBits = protoBits
        ConstructorBits = Some ctorBits
    }

/// Allocate an instance of a runtime-owned class/prototype.
/// The prototype does not need to be reachable from JS globals.
let createRuntimeInstance
    (runtimeClass: RuntimeClass)
    (slotCapacity: int option)
    (properties: PropertySpec list)
    : int64 =
    defineObjectRaw {
        DebugName = Some (runtimeClass.Name + " instance")
        Prototype = Some runtimeClass.PrototypeBits
        SlotCapacity = slotCapacity
        Properties = properties
    }

/// Allocate an instance and then initialize hidden slots.
let createRuntimeInstanceWithHidden
    (runtimeClass: RuntimeClass)
    (slotCapacity: int option)
    (properties: PropertySpec list)
    (hiddenSlots: Js.Runtime.JsEntityDef.HiddenSlotInit list)
    : int64 =
    let objBits = createRuntimeInstance runtimeClass slotCapacity properties
    initializeHiddenSlots objBits hiddenSlots
    objBits

type RuntimeConstructorInit = int64 -> int64 array -> PropertySpec list * Js.Runtime.JsEntityDef.HiddenSlotInit list

/// Build a JS-callable factory function for a runtime-owned class.
/// The function can be stored in a hidden slot or published deliberately by the
/// caller. It returns the newly-created instance, so callers do not depend on
/// fragile `new` behavior for native bridge functions.
let createRuntimeFactoryFunction
    (jit: Js.Asm.Jit.JitCompiler)
    (runtimeClass: RuntimeClass)
    (name: string)
    (init: RuntimeConstructorInit)
    : int64 =
    defineMethodValue jit name (fun thisBits args ->
        let properties, hiddenSlots = init thisBits args
        createRuntimeInstanceWithHidden runtimeClass None properties hiddenSlots)

/// Publish a runtime class constructor deliberately. Runtime classes remain hidden
/// until this is called. The constructor delegates instance creation to the
/// runtime initializer and returns the created instance, keeping allocation and
/// prototype identity in runtime-owned code.
let publishRuntimeClassConstructor
    (jit: Js.Asm.Jit.JitCompiler)
    (globalName: string)
    (runtimeClass: RuntimeClass)
    (init: RuntimeConstructorInit)
    : int64 =
    let ctorBits =
        defineMethodValue jit (globalName + ".$ctor") (fun thisBits args ->
            let properties, hiddenSlots = init thisBits args
            createRuntimeInstanceWithHidden runtimeClass None properties hiddenSlots)
    defineProperty ctorBits { Name = "prototype"; Value = runtimeClass.PrototypeBits; Flags = PropertyFlags.method_ }
    defineProperty runtimeClass.PrototypeBits { Name = "constructor"; Value = ctorBits; Flags = PropertyFlags.method_ }
    Js.Runtime.NetRuntime.setGlobal globalName ctorBits
    Js.Runtime.NetRuntime.setGlobalProperty globalName ctorBits
    ctorBits

/// Publish an already-created constructor deliberately. This is useful for legacy
/// declarative class definitions whose constructor bits already exist.
let publishExistingRuntimeClassConstructor (globalName: string) (runtimeClass: RuntimeClass) : int64 =
    match runtimeClass.ConstructorBits with
    | Some ctorBits ->
        Js.Runtime.NetRuntime.setGlobal globalName ctorBits
        Js.Runtime.NetRuntime.setGlobalProperty globalName ctorBits
        ctorBits
    | None ->
        invalidOp (sprintf "Runtime class '%s' has no constructor to publish" runtimeClass.Name)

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
    let rootStart =
        Js.Runtime.NetRuntime.pushTemporaryRoots
            [| targetProto; propsBits; int64 jsUndefined |]
    try
        let objBits =
            defineObjectInternal {
                DebugName = None
                Prototype = None
                SlotCapacity = Some 8
                Properties = []
            }
        Js.Runtime.NetRuntime.writeTemporaryRoot (rootStart + 2) objBits
        let liveTargetProto = Js.Runtime.NetRuntime.readTemporaryRoots rootStart 1 |> fun xs -> xs[0]
        let liveObjBits = Js.Runtime.NetRuntime.readTemporaryRoots (rootStart + 2) 1 |> fun xs -> xs[0]
        applyObjectSetPrototypeOf liveObjBits liveTargetProto |> ignore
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
                let currentObjBits = Js.Runtime.NetRuntime.readTemporaryRoots (rootStart + 2) 1 |> fun xs -> xs[0]
                defineProperty currentObjBits { Name = keyStr; Value = valueBits; Flags = flags }
        Js.Runtime.NetRuntime.readTemporaryRoots (rootStart + 2) 1 |> fun xs -> xs[0]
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

let private objectEnumerableKeysOf (objBits: int64) =
    let objBits = Js.Runtime.NetRuntime.normalizeForwardedHeapValue objBits
    if objBits = int64 jsNull || objBits = int64 jsUndefined || objBits = 0L then
        [||]
    else
        Js.Runtime.NetRuntime.enumerateEnumerableKeys objBits
        |> Array.map Js.Runtime.NetRuntime.normalizeForwardedHeapValue

let private objectValueByKeyBits (objBits: int64) (keyBits: int64) =
    let keyStr = Js.Runtime.NetRuntime.valueToString (JsValue.FromBits(int32 keyBits))
    Js.Runtime.NetRuntime.getNamedProperty objBits keyStr
    |> Js.Runtime.NetRuntime.normalizeForwardedHeapValue

let private objectArrayValue (items: int64 array) =
    let rootStart = Js.Runtime.NetRuntime.pushTemporaryRoots items
    syncHeapFromContext ()
    try
        let heap = Heap.get()
        let len = items.Length
        let ptr = heap.AllocRaw(8 + len * 4)
        let rootedItems = Js.Runtime.NetRuntime.readTemporaryRoots rootStart len
        let header = 4 ||| (0x42 <<< 8) ||| (len <<< 16)
        Marshal.WriteInt32(ptr, header)
        Marshal.WriteInt32(ptr + 4n, mkSmi len)
        for i = 0 to len - 1 do
            Marshal.WriteInt32(ptr + nativeint (8 + i * 4), int32 rootedItems.[i])
        syncAllocPtrToContext ()
        int64 (int32 (int64 ptr - int64 Js.Value.Tagged.heapBase))
    finally
        Js.Runtime.NetRuntime.popTemporaryRoots rootStart

let private objectKeysImpl (args: int64 array) =
    let objBits = if args.Length > 0 then args[0] else int64 jsUndefined
    objectEnumerableKeysOf objBits |> objectArrayValue

let private objectGetOwnPropertySymbolsImpl (_thisBits: int64) (args: int64 array) =
    let objBits =
        if args.Length > 0 then args[0] else int64 jsUndefined
        |> Js.Runtime.NetRuntime.normalizeForwardedHeapValue
    if objBits = int64 jsUndefined || objBits = int64 jsNull then
        objectArrayValue [||]
    else
        Js.Runtime.NetRuntime.enumerateOwnSymbolKeys objBits
        |> Array.map Js.Runtime.NetRuntime.normalizeForwardedHeapValue
        |> objectArrayValue

let private objectValuesImpl (args: int64 array) =
    let objBits =
        if args.Length > 0 then args[0] else int64 jsUndefined
        |> Js.Runtime.NetRuntime.normalizeForwardedHeapValue
    let keys = objectEnumerableKeysOf objBits
    keys |> Array.map (objectValueByKeyBits objBits) |> objectArrayValue

let private objectEntriesImpl (args: int64 array) =
    let objBits =
        if args.Length > 0 then args[0] else int64 jsUndefined
        |> Js.Runtime.NetRuntime.normalizeForwardedHeapValue
    let keys = objectEnumerableKeysOf objBits
    let rootStart = Js.Runtime.NetRuntime.pushTemporaryRoots (Array.create keys.Length (int64 jsUndefined))
    try
        for i = 0 to keys.Length - 1 do
            let keyBits = keys.[i]
            let valueBits = objectValueByKeyBits objBits keyBits
            Js.Runtime.NetRuntime.writeTemporaryRoot (rootStart + i) (objectArrayValue [| keyBits; valueBits |])
        Js.Runtime.NetRuntime.readTemporaryRoots rootStart keys.Length |> objectArrayValue
    finally
        Js.Runtime.NetRuntime.popTemporaryRoots rootStart

let private defineObjectKeysFunctionValue jit =
    defineMethodValue jit "keys" (fun _this args -> objectKeysImpl args)

let private defineObjectValuesFunctionValue jit =
    defineMethodValue jit "values" (fun _this args -> objectValuesImpl args)

let private defineObjectEntriesFunctionValue jit =
    defineMethodValue jit "entries" (fun _this args -> objectEntriesImpl args)

let private defineObjectKeysMethod jit targetBits =
    let methodBits = defineObjectKeysFunctionValue jit
    defineProperty targetBits { Name = "keys"; Value = methodBits; Flags = PropertyFlags.method_ }
    methodBits

let private defineObjectValuesMethod jit targetBits =
    let methodBits = defineObjectValuesFunctionValue jit
    defineProperty targetBits { Name = "values"; Value = methodBits; Flags = PropertyFlags.method_ }
    methodBits

let private defineObjectEntriesMethod jit targetBits =
    let methodBits = defineObjectEntriesFunctionValue jit
    defineProperty targetBits { Name = "entries"; Value = methodBits; Flags = PropertyFlags.method_ }
    methodBits

let defineObjectDefinePropertiesMethod
    (jit: Js.Asm.Jit.JitCompiler)
    (targetBits: int64)
    =
    defineMethodProperty jit targetBits "defineProperties" PropertyFlags.method_ (fun _this args ->
        let objBits = if args.Length > 0 then args[0] else int64 jsUndefined
        let propsBits = if args.Length > 1 then args[1] else int64 jsUndefined
        if objBits = int64 jsNull || objBits = int64 jsUndefined then
            raise (System.Exception("TypeError: Cannot convert undefined or null to object"))
        if propsBits <> int64 jsUndefined && propsBits <> int64 jsNull then
            let propsVal = JsValue.FromBits(int32 propsBits)
            if propsVal.IsObject || propsVal.IsFunction then
                let keys = Js.Runtime.NetRuntime.enumerateEnumerableKeys propsBits
                for keyBits in keys do
                    let keyBits = Js.Runtime.NetRuntime.normalizeForwardedHeapValue keyBits
                    let keyStr = Js.Runtime.NetRuntime.valueToString (JsValue.FromBits(int32 keyBits))
                    let descBits = Js.Runtime.NetRuntime.getNamedProperty propsBits keyStr
                    applyDefinePropertyDirect objBits keyBits descBits |> ignore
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
                let liveBits = NetRuntime.normalizeForwardedHeapValue bits
                let value = JsValue.FromBits(int32 liveBits)
                if value.IsArray && idx >= 0 then
                    let ptr = nativeint (int64 Js.Value.Tagged.heapBase + liveBits)
                    let len = Marshal.ReadInt32(ptr) >>> 16
                    if idx < len then
                        int64 (Marshal.ReadInt32(ptr + nativeint (8 + idx * 4)))
                        |> NetRuntime.normalizeForwardedHeapValue
                    else
                        int64 jsUndefined
                else
                    NetRuntime.getNamedProperty liveBits (string idx) |> NetRuntime.normalizeForwardedHeapValue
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
        syncHeapFromContext ()
        let bits = int64 (Heap.allocStringValue rendered).Bits
        syncAllocPtrToContext ()
        bits)

let private createJsonArrayValue (items: int64 array) =
    let rootStart = NetRuntime.pushTemporaryRoots items
    try
        let heap = Heap.get()
        let jitAllocPtr = Marshal.ReadInt64(contextPtr)
        if jitAllocPtr > 0L then
            heap.SyncWithJitAllocPtr(nativeint jitAllocPtr)
        let rootedItems = NetRuntime.readTemporaryRoots rootStart items.Length
        let ptr = heap.AllocRaw(8 + rootedItems.Length * 4)
        Marshal.WriteInt32(ptr, int32 (4L ||| (0x42L <<< 8) ||| (int64 rootedItems.Length <<< 16)))
        Marshal.WriteInt32(ptr + 4n, mkSmi rootedItems.Length)
        for i = 0 to rootedItems.Length - 1 do
            Marshal.WriteInt32(ptr + nativeint (8 + i * 4), int32 rootedItems[i])
        Marshal.WriteInt64(contextPtr, int64 (heap.FreePtr()))
        int64 (int32 (int64 ptr - int64 Js.Value.Tagged.heapBase))
    finally
        NetRuntime.popTemporaryRoots rootStart

let rec private jsonElementToValueBits (element: JsonElement) : int64 =
    match element.ValueKind with
    | JsonValueKind.Null -> int64 jsNull
    | JsonValueKind.True -> int64 jsTrue
    | JsonValueKind.False -> int64 jsFalse
    | JsonValueKind.String ->
        int64 (allocStringValue (element.GetString() |> Option.ofObj |> Option.defaultValue "")).Bits
    | JsonValueKind.Number ->
        match element.TryGetInt32() with
        | true, n -> Compile.domInt n
        | false, _ -> Compile.domFloat (element.GetDouble())
    | JsonValueKind.Array ->
        element.EnumerateArray()
        |> Seq.map jsonElementToValueBits
        |> Seq.toArray
        |> createJsonArrayValue
    | JsonValueKind.Object ->
        let props =
            element.EnumerateObject()
            |> Seq.map (fun p ->
                { Name = p.Name
                  Value = jsonElementToValueBits p.Value
                  Flags = PropertyFlags.data })
            |> Seq.toList
        let objectProtoBits = readCtx64 (int ContextOffsets.ObjectProtoAddr)
        defineObjectRaw {
            DebugName = Some "JSON.parse.object"
            Prototype = Some objectProtoBits
            SlotCapacity = Some (max 8 (props.Length + 2))
            Properties = props
        }
    | _ -> int64 jsUndefined

let private defineManagedJsonParseMethod
    (jit: Js.Asm.Jit.JitCompiler)
    (jsonObjBits: int64)
    =
    defineMethodProperty jit jsonObjBits "parse" PropertyFlags.method_ (fun _this args ->
        let source =
            if args.Length > 0 then
                NetRuntime.valueToString (JsValue.FromBits(int32 (NetRuntime.normalizeForwardedHeapValue args[0])))
            else
                "undefined"
        use doc = JsonDocument.Parse(source)
        jsonElementToValueBits doc.RootElement)

let private propertyFlagsMatch (targetBits: int64) (name: string) (flags: PropertyFlags) =
    let expected = (PropertyFlags.rawDescriptorBits flags >>> 16) &&& 0x7F
    tryGetPropertyEffectiveFlagsNative targetBits name = Some expected

let private ensurePropertyValueAndFlags (targetBits: int64) (name: string) (valueBits: int64) (flags: PropertyFlags) =
    let liveTarget = Js.Runtime.NetRuntime.normalizeForwardedHeapValue targetBits
    let liveValue = Js.Runtime.NetRuntime.normalizeForwardedHeapValue valueBits
    let current =
        Js.Runtime.NetRuntime.getOwnNamedPropertyDirect liveTarget name
        |> Js.Runtime.NetRuntime.normalizeForwardedHeapValue
    if current = liveValue && propertyFlagsMatch liveTarget name flags then
        ()
    else
        defineProperty liveTarget { Name = name; Value = liveValue; Flags = flags }

let linkConstructorAndPrototype (ctorBits: int64) (protoBits: int64) =
    // Force this write even when the companion property is already correct:
    // function property reads consult the hidden FunctionPrototypeProperty slot
    // before the companion object, so the hidden slot must be refreshed too.
    defineProperty ctorBits { Name = "prototype"; Value = protoBits; Flags = PropertyFlags.method_ }
    ensurePropertyValueAndFlags protoBits "constructor" ctorBits PropertyFlags.method_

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
    let dateCtorBits =
        let live = NetRuntime.getGlobalProperty "Date"
        if live <> int64 jsUndefined && live <> 0L then live
        else NetRuntime.tryGetGlobal "Date" |> Option.defaultValue 0L
    if dateCtorBits <> 0L && dateCtorBits <> int64 jsUndefined then
        let dateProtoBits =
            NetRuntime.getNamedProperty dateCtorBits "prototype"
            |> NetRuntime.normalizeForwardedHeapValue
        if dateProtoBits <> 0L && dateProtoBits <> int64 jsUndefined then
            tryRelink "Date" dateProtoBits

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
        let live = NetRuntime.getGlobalProperty "Object" |> NetRuntime.normalizeForwardedHeapValue
        if live <> 0L && live <> int64 jsUndefined then live
        else NetRuntime.tryGetGlobal "Object" |> Option.defaultValue 0L |> NetRuntime.normalizeForwardedHeapValue
    let objectVal = JsValue.FromBits(int32 objectCtor)
    if objectCtor <> 0L && objectCtor <> int64 jsUndefined && (objectVal.IsFunction || objectVal.IsObject) then
        let ensureMethod name define =
            let existing =
                NetRuntime.getNamedProperty objectCtor name
                |> NetRuntime.normalizeForwardedHeapValue
            if existing = 0L || existing = int64 jsUndefined then
                define ()
        // The source-level fallback depends on `arguments`; b-v3 currently routes
        // this path through the managed implementation to preserve varargs.
        ignore (defineObjectAssignMethod jit objectCtor)
        ignore (defineObjectKeysMethod jit objectCtor)
        ignore (defineObjectValuesMethod jit objectCtor)
        ignore (defineObjectEntriesMethod jit objectCtor)
        ensureMethod "defineProperty" (fun () ->
            ignore (defineMethodProperty jit objectCtor "defineProperty" PropertyFlags.method_ (fun _this args ->
                let objBits = if args.Length > 0 then args[0] else int64 jsUndefined
                let propBits = if args.Length > 1 then args[1] else int64 jsUndefined
                let descBits = if args.Length > 2 then args[2] else int64 jsUndefined
                if System.Environment.GetEnvironmentVariable("JS_TRACE_OBJECT_DEFINE_PROPERTY_CALL") = "1" then
                    let getterBits =
                        if descBits <> int64 jsUndefined && descBits <> int64 jsNull && descBits <> 0L then
                            Js.Runtime.NetRuntime.getOwnNamedPropertyDirect descBits "get"
                            |> Js.Runtime.NetRuntime.normalizeForwardedHeapValue
                        else int64 jsUndefined
                    eprintfn "[object.defineProperty.call] this=0x%X argc=%d obj=0x%X prop=0x%X desc=0x%X"
                        _this args.Length objBits propBits descBits
                    eprintfn "[object.defineProperty.call.desc] get=0x%X callable=%b"
                        getterBits (isCallableBits getterBits)
                applyDefinePropertyDirect objBits propBits descBits)))
        ensureMethod "defineProperties" (fun () ->
            ignore (defineObjectDefinePropertiesMethod jit objectCtor))
        ensureMethod "getPrototypeOf" (fun () ->
            ignore (defineBuiltinFunctionProperty1 jit objectCtor "getPrototypeOf" PropertyFlags.method_ "js_object_get_prototype_static"))
        ensureMethod "setPrototypeOf" (fun () ->
            ignore (defineBuiltinFunctionProperty2 jit objectCtor "setPrototypeOf" PropertyFlags.method_ "js_object_set_prototype_static"))
        ensureMethod "getOwnPropertyDescriptor" (fun () ->
            ignore (defineObjectGetOwnPropertyDescriptorMethod jit objectCtor))
        ensureMethod "getOwnPropertyNames" (fun () ->
            ignore (defineMethodProperty jit objectCtor "getOwnPropertyNames" PropertyFlags.method_ (fun _this args ->
                let objBits = if args.Length > 0 then args[0] else int64 jsUndefined
                if objBits = int64 jsUndefined || objBits = int64 jsNull then
                    raise (System.Exception("TypeError: Cannot convert undefined or null to object"))
                let keys =
                    Js.Runtime.NetRuntime.enumerateEnumerableKeys objBits
                    |> Array.map Js.Runtime.NetRuntime.normalizeForwardedHeapValue
                let rootStart = Js.Runtime.NetRuntime.pushTemporaryRoots keys
                syncHeapFromContext ()
                try
                    let heap = Heap.get()
                    let len = keys.Length
                    let ptr = heap.AllocRaw(8 + len * 4)
                    let rootedKeys = Js.Runtime.NetRuntime.readTemporaryRoots rootStart len
                    let header = 4 ||| (0x42 <<< 8) ||| (len <<< 16)
                    Marshal.WriteInt32(ptr, header)
                    Marshal.WriteInt32(ptr + 4n, mkSmi len)
                    let mutable i = 0
                    while i < len do
                        Marshal.WriteInt32(ptr + nativeint (8 + i * 4), int32 rootedKeys.[i])
                        i <- i + 1
                    syncAllocPtrToContext ()
                    int64 ptr - int64 Js.Value.Tagged.heapBase
                finally
                    Js.Runtime.NetRuntime.popTemporaryRoots rootStart)))
        ensureMethod "create" (fun () ->
            ignore (defineBuiltinFunctionProperty2 jit objectCtor "create" PropertyFlags.method_ "js_object_create_static_native"))
        ignore (defineMethodProperty jit objectCtor "getOwnPropertySymbols" PropertyFlags.method_ objectGetOwnPropertySymbolsImpl)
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
            ignore (defineObjectFromEntriesMethod jit objectCtor))
        ensureMethod "is" (fun () ->
            ignore (defineBuiltinFunctionProperty2 jit objectCtor "is" PropertyFlags.method_ "js_same_value"))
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
            ignore (defineObjectHasOwnMethod jit objectCtor))
        // Keep the managed global root store aligned with the repaired live
        // constructor. Navigation/test reset replays the store onto globalThis;
        // without this, late-added statics can disappear after checkpoint reset.
        NetRuntime.setGlobal "Object" objectCtor
        NetRuntime.setGlobalPropertySafe "Object" objectCtor
        let objectProtoBits = readCtx64 (int ContextOffsets.ObjectProtoAddr) |> NetRuntime.normalizeForwardedHeapValue
        if objectProtoBits <> 0L && objectProtoBits <> int64 jsUndefined then
            let ensureProtoMethod name define =
                let existing =
                    NetRuntime.getNamedProperty objectProtoBits name
                    |> NetRuntime.normalizeForwardedHeapValue
                if existing = 0L || existing = int64 jsUndefined then
                    define ()
            ensureProtoMethod "hasOwnProperty" (fun () ->
                let methodBits =
                    defineMethodValue jit "hasOwnProperty" (fun selfBits args ->
                        if args.Length = 0 then
                            int64 Js.Value.Tagged.jsFalse
                        else
                            let key =
                                if (args.[0] &&& 7L) = int64 Js.Value.Tagged.Tag.Smi then
                                    string (args.[0] >>> 3)
                                else
                                    propertyKeyToInternalName args.[0]
                            if key = "length" then
                                let selfVal = JsValue.FromBits(int32 selfBits)
                                if selfVal.IsArray || selfVal.IsString then int64 Js.Value.Tagged.jsTrue
                                elif hasOwnNamedProperty selfBits key then int64 Js.Value.Tagged.jsTrue
                                else int64 Js.Value.Tagged.jsFalse
                            else
                                if hasOwnNamedProperty selfBits key then int64 Js.Value.Tagged.jsTrue
                                else int64 Js.Value.Tagged.jsFalse)
                NetRuntime.setNamedPropertySafe objectProtoBits "hasOwnProperty" methodBits
                defineProperty objectProtoBits { Name = "hasOwnProperty"; Value = methodBits; Flags = PropertyFlags.method_ })
            ensureProtoMethod "toString" (fun () ->
                let methodBits =
                    defineMethodValueFromSource jit
                        "(function() { if (this === undefined) return '[object Undefined]'; if (this === null) return '[object Null]'; if (Array.isArray(this)) return '[object Array]'; if (typeof this === 'function') return '[object Function]'; if (typeof this === 'string' || this instanceof String) return '[object String]'; if (typeof this === 'number' || this instanceof Number) return '[object Number]'; if (typeof this === 'boolean' || this instanceof Boolean) return '[object Boolean]'; if (isRegexValue(this)) return '[object RegExp]'; return '[object Object]'; })"
                NetRuntime.setNamedPropertySafe objectProtoBits "toString" methodBits
                defineProperty objectProtoBits { Name = "toString"; Value = methodBits; Flags = PropertyFlags.method_ })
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
    let relinkPrototypeMethod ctorName methodName methodHiddenName =
        let ctorBits =
            let live = NetRuntime.getGlobalProperty ctorName |> NetRuntime.normalizeForwardedHeapValue
            if live <> 0L && live <> int64 jsUndefined then Some live
            else NetRuntime.tryGetGlobal ctorName
        match ctorBits, NetRuntime.tryGetGlobal methodHiddenName with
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
    let relinkSymbolCtor () =
        let liveCtorBits = NetRuntime.tryGetGlobal "Symbol" |> Option.defaultValue 0L |> NetRuntime.normalizeForwardedHeapValue
        let hiddenCtorBits = readCtx64 (int ContextOffsets.SymbolCtorAddr) |> NetRuntime.normalizeForwardedHeapValue
        if liveCtorBits <> 0L
           && liveCtorBits <> int64 jsUndefined
           && hiddenCtorBits <> 0L
           && hiddenCtorBits <> int64 jsUndefined
           && liveCtorBits <> hiddenCtorBits then
            NetRuntime.setGlobalProperty "Symbol" hiddenCtorBits
    relinkSymbolCtor ()
    let relinkSymbolStaticMethod methodName hiddenBits =
        let ctorBits = readCtx64 (int ContextOffsets.SymbolCtorAddr) |> NetRuntime.normalizeForwardedHeapValue
        let liveCtorBits = NetRuntime.tryGetGlobal "Symbol" |> Option.defaultValue 0L |> NetRuntime.normalizeForwardedHeapValue
        let liveTarget =
            if liveCtorBits <> 0L && liveCtorBits <> int64 jsUndefined then liveCtorBits else ctorBits
        if liveTarget <> 0L
           && liveTarget <> int64 jsUndefined
           && hiddenBits <> 0L
           && hiddenBits <> int64 jsUndefined then
            let liveMethodBits = NetRuntime.getNamedProperty liveTarget methodName |> NetRuntime.normalizeForwardedHeapValue
            if liveMethodBits <> hiddenBits then
                defineProperty liveTarget { Name = methodName; Value = hiddenBits; Flags = PropertyFlags.method_ }
    relinkSymbolStaticMethod "iterator" (readCtx64 (int ContextOffsets.SymbolIteratorValue))
    relinkSymbolStaticMethod "toPrimitive" (readCtx64 (int ContextOffsets.SymbolToPrimitiveValue))
    relinkSymbolStaticMethod "toStringTag" (readCtx64 (int ContextOffsets.SymbolToStringTagValue))
    relinkSymbolStaticMethod "hasInstance" (readCtx64 (int ContextOffsets.SymbolHasInstanceValue))
    let symbolCtorBits = readCtx64 (int ContextOffsets.SymbolCtorAddr) |> NetRuntime.normalizeForwardedHeapValue
    if symbolCtorBits <> 0L && symbolCtorBits <> int64 jsUndefined then
        relinkSymbolStaticMethod "for" (NetRuntime.getNamedProperty symbolCtorBits "for" |> NetRuntime.normalizeForwardedHeapValue)
        relinkSymbolStaticMethod "keyFor" (NetRuntime.getNamedProperty symbolCtorBits "keyFor" |> NetRuntime.normalizeForwardedHeapValue)
    relinkPrototypeMethod "WeakMap" "set" "weakMapSetMethod"
    relinkPrototypeMethod "WeakMap" "get" "weakMapGetMethod"
    relinkPrototypeMethod "WeakMap" "has" "weakMapHasMethod"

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

let private valueBitsToNumber (bits: int64) =
    let bits = Js.Runtime.NetRuntime.normalizeForwardedHeapValue bits
    let v = JsValue.FromBits(int32 bits)
    if v.IsInt32 then float (v.ToInt32())
    elif v.IsSmi then float (v.ToSmi())
    elif v.IsNumber then v.AsDouble
    elif v.IsBool then if bits = int64 jsTrue then 1.0 else 0.0
    elif v.IsNull then 0.0
    elif v.IsUndefined then nan
    elif v.IsString then
        let text = Js.Runtime.NetRuntime.valueToString v
        if String.IsNullOrWhiteSpace text then 0.0
        else
            match Double.TryParse(text, Globalization.NumberStyles.Float, Globalization.CultureInfo.InvariantCulture) with
            | true, n -> n
            | _ -> nan
    else nan

let private parseFloatPrefix (text: string) =
    let m =
        Regex.Match(
            text,
            @"^[\s]*[+-]?(?:(?:\d+\.\d*)|(?:\.\d+)|(?:\d+))(?:[eE][+-]?\d+)?",
            RegexOptions.CultureInvariant)
    if m.Success then
        match Double.TryParse(m.Value, Globalization.NumberStyles.Float, Globalization.CultureInfo.InvariantCulture) with
        | true, n -> n
        | _ -> nan
    else
        nan

let private dateTimestampBitsOrNaN (thisBits: int64) =
    Js.Runtime.NetRuntime.tryGetHiddenSlot thisBits Js.Runtime.NetRuntime.HiddenSlot.DateTimestamp
    |> Js.Runtime.NetRuntime.normalizeForwardedHeapValue
    |> fun bits -> if bits = 0L || bits = int64 jsUndefined then Compile.domFloat nan else bits

let private dateTimestampMillisOrNaN (thisBits: int64) =
    valueBitsToNumber (dateTimestampBitsOrNaN thisBits)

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
        let len = items.Length
        let ptr = heap.AllocRaw(8 + len * 4)
        let rootedItems = Js.Runtime.NetRuntime.readTemporaryRoots rootStart len
        let header = 4 ||| (0x42 <<< 8) ||| (len <<< 16)
        Marshal.WriteInt32(ptr, header)
        Marshal.WriteInt32(ptr + 4n, mkSmi len)
        let mutable i = 0
        while i < len do
            Marshal.WriteInt32(ptr + nativeint (8 + i * 4), int32 rootedItems.[i])
            i <- i + 1
        let bits = int64 (int32 (int64 ptr - int64 Js.Value.Tagged.heapBase))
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

let private objectValuesArray (objBits: int64) (keys: int64 array) (readValue: int64 -> int64 -> int64) =
    let mutable liveObjBits = Js.Runtime.NetRuntime.normalizeForwardedHeapValue objBits
    let values = ResizeArray<int64>()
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
                values.ToArray()
            |]
        let rootStart = Js.Runtime.NetRuntime.pushTemporaryRoots roots
        try
            let rooted = Js.Runtime.NetRuntime.readTemporaryRoots rootStart roots.Length
            liveObjBits <- rooted[0] |> Js.Runtime.NetRuntime.normalizeForwardedHeapValue
            values.Clear()
            for i = 3 to rooted.Length - 1 do
                values.Add(rooted[i] |> Js.Runtime.NetRuntime.normalizeForwardedHeapValue)
            values.Add(rooted[2] |> Js.Runtime.NetRuntime.normalizeForwardedHeapValue)
        finally
            Js.Runtime.NetRuntime.popTemporaryRoots rootStart
    arrayValue (values.ToArray())

let arrayPushValue (arrBits: int64) (valueBits: int64) =
    let tracePush = System.Environment.GetEnvironmentVariable("JS_BASELINE_RUNTIME_EXEC_TRACE_PUSH") = "1"
    if tracePush then
        eprintfn "[bre-push] arr=%d value=%d" arrBits valueBits
    let rootStart =
        Js.Runtime.NetRuntime.pushTemporaryRoots
            [| Js.Runtime.NetRuntime.normalizeForwardedHeapValue arrBits
               Js.Runtime.NetRuntime.normalizeForwardedHeapValue valueBits |]
    try
        syncHeapFromContext ()
        let heap = Heap.get()
        let rooted = Js.Runtime.NetRuntime.readTemporaryRoots rootStart 2
        let liveArrBits = Js.Runtime.NetRuntime.normalizeForwardedHeapValue rooted[0]
        let mutable arrPtr = objectPtrFromVal liveArrBits |> resolveForwardedPtr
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
        let storedCapRaw = Marshal.ReadInt32(arrPtr + 4n)
        let storedCap =
            if Js.Value.Tagged.isSmi storedCapRaw then
                Js.Value.Tagged.smiValue storedCapRaw
            else
                0
        let cap = if storedCap > oldLen then storedCap else oldLen
        let withinReservedCapacity = newLen <= cap
        if tracePush then
            eprintfn "[bre-push-detail] arr=%d ptr=0x%X header=0x%X oldLen=%d newLen=%d cap=%d write=0x%X cur=0x%X limit=0x%X inPlace=%b"
                liveArrBits arrPtr oldHeader oldLen newLen cap writePos cur allocEnd (writePos >= cur || withinReservedCapacity)

        if (writePos < cur && not withinReservedCapacity) || alignedEnd > allocEnd then
            let newCap = if oldLen < 4 then 8 else oldLen * 2
            let newPtr = heap.AllocRaw(8 + newCap * 4)
            let refreshed = Js.Runtime.NetRuntime.readTemporaryRoots rootStart 2
            let refreshedArrBits = Js.Runtime.NetRuntime.normalizeForwardedHeapValue refreshed[0]
            let refreshedValueBits = Js.Runtime.NetRuntime.normalizeForwardedHeapValue refreshed[1]
            arrPtr <- objectPtrFromVal refreshedArrBits |> resolveForwardedPtr
            let refreshedHeader = Marshal.ReadInt32(arrPtr)
            let newHeader = (refreshedHeader &&& 0xFFFF) ||| (newLen <<< 16)
            Marshal.WriteInt32(newPtr, newHeader)
            Marshal.WriteInt32(newPtr + 4n, mkSmi newCap)
            for i = 0 to oldLen - 1 do
                let value = Marshal.ReadInt32(arrPtr + nativeint (8 + i * 4))
                Marshal.WriteInt32(newPtr + nativeint (8 + i * 4), value)
            Marshal.WriteInt32(newPtr + nativeint (8 + oldLen * 4), int32 refreshedValueBits)
            Marshal.WriteInt32(arrPtr, 7)
            let newOffset = int32 (int64 newPtr - int64 Js.Value.Tagged.heapBase)
            Marshal.WriteInt32(arrPtr + 4n, newOffset)
            let newEnd = newPtr + nativeint (8 + newCap * 4)
            let newAlignedEnd = nativeint ((int64 newEnd + 7L) &&& -8L)
            heap.SyncWithJitAllocPtr(newAlignedEnd)
            if tracePush then
                eprintfn "[bre-push-move] arr=%d oldPtr=0x%X newPtr=0x%X newOff=%d cap=%d"
                    refreshedArrBits arrPtr newPtr newOffset newCap
        else
            let liveValueBits = Js.Runtime.NetRuntime.readTemporaryRoots (rootStart + 1) 1 |> fun xs -> xs[0]
            Marshal.WriteInt32(writePos, int32 liveValueBits)
            Marshal.WriteInt32(arrPtr, (oldHeader &&& 0xFFFF) ||| (newLen <<< 16))
            if not withinReservedCapacity then
                heap.SyncWithJitAllocPtr(alignedEnd)
            if tracePush then
                eprintfn "[bre-push-inplace] arr=%d ptr=0x%X end=0x%X" liveArrBits arrPtr alignedEnd

        syncAllocPtrToContext ()
        int64 (mkSmi newLen)
    finally
        Js.Runtime.NetRuntime.popTemporaryRoots rootStart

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

let private regexFlagsFromString (flagsText: string) =
    let mutable flags = 0
    for ch in flagsText do
        match ch with
        | 'g' -> flags <- flags ||| 1
        | 'i' -> flags <- flags ||| 2
        | 'm' -> flags <- flags ||| 4
        | 's' -> flags <- flags ||| 8
        | _ -> ()
    flags

let private createManagedRegexObject (source: string) (flags: int) =
    let sourceBits = stringValue source
    syncHeapFromContext ()
    let ptr = Heap.get().AllocRaw(16)
    Marshal.WriteByte(ptr, byte HeapTag.RegExp)
    Marshal.WriteByte(ptr + 1n, byte flags)
    Marshal.WriteInt16(ptr + 2n, int16 0)
    Marshal.WriteInt32(ptr + 4n, 0)
    Marshal.WriteInt32(ptr + 8n, 0)
    Marshal.WriteInt32(ptr + 12n, int32 sourceBits)
    syncAllocPtrToContext ()
    int64 (int32 (int64 ptr - int64 Js.Value.Tagged.heapBase))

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

let private managedStringSplitBits (thisBits: int64) (args: int64 array) =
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
            match tryGetRegexState sepBits with
            | Some(_, source, flags) ->
                let regex = createRegexForFlags source flags
                let mutable last = 0
                let mutable count = 0
                for m in regex.Matches(self) do
                    if count < limit then
                        pushString (self.Substring(last, m.Index - last))
                        count <- count + 1
                    let mutable gi = 1
                    while gi < m.Groups.Count && count < limit do
                        let g = m.Groups.[gi]
                        if g.Success then pushString g.Value else arrayPushValue arrBits (int64 jsUndefined) |> ignore
                        count <- count + 1
                        gi <- gi + 1
                    last <- m.Index + m.Length
                if count < limit then
                    pushString (self.Substring(last))
                arrBits
            | None ->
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
    let traceManagedToJit = System.Environment.GetEnvironmentVariable("JS_MANAGED_TO_JIT_TRACE") = "1"
    let fatalManagedToJit = System.Environment.GetEnvironmentVariable("JS_MANAGED_TO_JIT_FATAL") = "1"
    if traceManagedToJit || fatalManagedToJit then
        eprintfn "[managed-to-jit] invokeMethod fn=0x%X this=0x%X argc=%d" (uint64 fnBits) (uint64 thisBits) args.Length
    if fatalManagedToJit then
        failwith "Managed-to-JIT invokeMethod reached"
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
    static member FromArray(values: int64 array) =
        let canonicalized =
            values
            |> Array.map (fun bits -> int64 (int32 bits))
        JsArgs canonicalized

type JsArrayHandle(jit: Js.Asm.Jit.JitCompiler, bits: int64) =
    member _.Bits = Js.Runtime.NetRuntime.normalizeForwardedHeapValue bits
    member _.Push(valueBits: int64) =
        JsVal.FromBits (arrayPushValue (Js.Runtime.NetRuntime.normalizeForwardedHeapValue bits) valueBits)
    member this.Push(value: JsVal) = this.Push(value.Bits)
    member _.Pop() =
        JsVal.FromBits (arrayPopValue (Js.Runtime.NetRuntime.normalizeForwardedHeapValue bits))
    member _.Shift() =
        JsVal.FromBits (arrayShiftValue (Js.Runtime.NetRuntime.normalizeForwardedHeapValue bits))
    member _.Unshift(valueBits: int64) =
        JsVal.FromBits (arrayUnshiftValue (Js.Runtime.NetRuntime.normalizeForwardedHeapValue bits) valueBits)
    member this.Unshift(value: JsVal) = this.Unshift(value.Bits)
    member _.Length =
        let lenBits = Compile.invokeArrLenManaged jit (Js.Runtime.NetRuntime.normalizeForwardedHeapValue bits)
        let lenVal = JsValue.FromBits(int32 lenBits)
        if lenVal.IsInt32 then lenVal.ToInt32()
        elif lenVal.IsSmi then lenVal.ToSmi()
        else 0
    member _.Item(index: int) =
        JsVal.FromBits (Compile.invokeArrGetManaged jit (Js.Runtime.NetRuntime.normalizeForwardedHeapValue bits) index)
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
    member _.Jit = jit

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
        if baselineV4Enabled () && isBaselineV4DeferredArraySourceMethod name source then
            ()
        else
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

    member _.NativeBuiltinFunction1(name: string, builtinName: string, ?flags: PropertyFlags) =
        defineBuiltinFunctionProperty1
            jit
            targetBits
            name
            (defaultArg flags PropertyFlags.method_)
            builtinName
        |> ignore

    member _.NativeBuiltinFunction2(name: string, builtinName: string, ?flags: PropertyFlags) =
        defineBuiltinFunctionProperty2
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

    member _.NativeBuiltinMethodPushVarArgs(name: string, builtinName: string, ?flags: PropertyFlags) =
        defineNativeBuiltinMethodPropertyPushVarArgs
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

    member this.ArrayNativeBuiltinMethodPushVarArgs(name: string, builtinName: string, ?flags: PropertyFlags) =
        this.NativeBuiltinMethodPushVarArgs(name, builtinName, ?flags = flags)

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
    | StringPrototype
    | NumberPrototype
    | BooleanPrototype
    | RegExpPrototype
    | GlobalBinding of string

let private registeredPrototypes = Collections.Generic.Dictionary<PrototypeTarget, ResizeArray<PrototypeDirective>>()

let private resolvePrototypeTarget = function
    | ObjectPrototype -> readCtx64 (int ContextOffsets.ObjectProtoAddr)
    | ArrayPrototype -> readCtx64 (int ContextOffsets.ArrayProtoAddr)
    | FunctionPrototype -> readCtx64 (int ContextOffsets.FunctionProtoAddr)
    | StringPrototype -> readCtx64 (int ContextOffsets.StringProtoAddr)
    | NumberPrototype -> readCtx64 (int ContextOffsets.NumberProtoAddr)
    | BooleanPrototype -> readCtx64 (int ContextOffsets.BooleanProtoAddr)
    | RegExpPrototype -> readCtx64 (int ContextOffsets.RegExpProtoAddr)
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
    let objectProtoBits = readCtx64 (int ContextOffsets.ObjectProtoAddr)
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
    let functionProto = readCtx64 (int ContextOffsets.FunctionProtoAddr)
    let objectProto = readCtx64 (int ContextOffsets.ObjectProtoAddr)
    let symbolProtoDef =
        Js.Runtime.JsEntityDef.prototype
            (Some "Symbol.prototype")
            (fun () -> objectProto)
            (Some 8)
            [
                Js.Runtime.JsEntityDef.methodRuntime "toString" (fun thisBits _ ->
                    let descBits = Js.Runtime.NetRuntime.getNamedProperty thisBits "description"
                    if descBits = int64 jsUndefined then
                        stringValue "Symbol()"
                    else
                        let descText = Js.Runtime.NetRuntime.valueToString (JsValue.FromBits(int32 descBits))
                        stringValue ("Symbol(" + descText + ")"))
                Js.Runtime.JsEntityDef.methodRuntime "valueOf" (fun thisBits _ -> thisBits)
            ]
    let symbolRegistry =
        definePrototypeRaw {
            DebugName = Some "Symbol.registry"
            Prototype = Some objectProto
            SlotCapacity = Some 8
            Properties = []
        }
    let mutable symbolProto = 0L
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
    let symbolClass =
        Js.Runtime.JsEntityDef.classDef
            "Symbol"
            (Js.Runtime.JsEntityDef.ValueDef.RuntimeMethod("Symbol", (fun _thisBits args ->
                let descriptionBits = if args.Length > 0 then args.[0] else int64 jsUndefined
                createSymbolBits descriptionBits)))
            (fun () -> functionProto)
            symbolProtoDef
            [
                Js.Runtime.JsEntityDef.methodRuntime "for" (fun _thisBits args ->
                    let keyBits = if args.Length > 0 then args.[0] else int64 jsUndefined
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
                        symBits)
                Js.Runtime.JsEntityDef.methodRuntime "keyFor" (fun _thisBits args ->
                    let symBits = if args.Length > 0 then args.[0] else int64 jsUndefined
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
                    found)
            ]
    let symbolCtor, symbolProtoBits = realizeClassDef jit symbolClass
    symbolProto <- symbolProtoBits
    let wellKnownSymbol id = (id <<< 3) ||| 6L
    let symbolIterator = wellKnownSymbol 1L
    let symbolToPrimitive = wellKnownSymbol 2L
    let symbolToStringTag = wellKnownSymbol 3L
    let symbolHasInstance = wellKnownSymbol 4L
    realizeEntityMember jit symbolCtor (Js.Runtime.JsEntityDef.readonlyData "iterator" symbolIterator)
    realizeEntityMember jit symbolCtor (Js.Runtime.JsEntityDef.readonlyData "toPrimitive" symbolToPrimitive)
    realizeEntityMember jit symbolCtor (Js.Runtime.JsEntityDef.readonlyData "toStringTag" symbolToStringTag)
    realizeEntityMember jit symbolCtor (Js.Runtime.JsEntityDef.readonlyData "hasInstance" symbolHasInstance)
    realizeEntityMember jit symbolProto (Js.Runtime.JsEntityDef.symbolReadonlyData symbolToStringTag (stringValue "Symbol"))
    publishContext ContextOffsets.SymbolCtorAddr symbolCtor
    publishContext ContextOffsets.SymbolProtoAddr symbolProto
    publishContext ContextOffsets.SymbolIteratorValue symbolIterator
    publishContext ContextOffsets.SymbolToPrimitiveValue symbolToPrimitive
    publishContext ContextOffsets.SymbolToStringTagValue symbolToStringTag
    publishContext ContextOffsets.SymbolHasInstanceValue symbolHasInstance
    publishGlobal "Symbol" symbolCtor
    symbolCtor

let bootstrapCoreRuntime (jit: Js.Asm.Jit.JitCompiler) =
    let dbg = System.Environment.GetEnvironmentVariable("JS_BROWSER_DEBUG") = "1"
    if dbg then eprintfn "[objectdef-bootstrap] start"
    let objectProto =
        definePrototypeRaw {
            DebugName = Some "Object.prototype"
            Prototype = None
            SlotCapacity = Some 64
            Properties = []
        }
    publishContext ContextOffsets.ObjectProtoAddr objectProto
    Js.Runtime.NetRuntime.setCreateDefaultObjectHook (fun () ->
        defineObjectRaw {
            DebugName = Some "defaultObject"
            Prototype = Some objectProto
            SlotCapacity = Some 4
            Properties = []
        })
    Js.Runtime.NetRuntime.setCreateObjectWithPrototypeHook (fun protoBits ->
        defineObjectRaw {
            DebugName = Some "objectWithPrototype"
            Prototype = Some protoBits
            SlotCapacity = Some 4
            Properties = []
        })
    if dbg then eprintfn "[objectdef-bootstrap] after-object-proto"

    let functionProto =
        realizePrototypeDef jit (
            Js.Runtime.JsEntityDef.prototype
                (Some "Function.prototype")
                (fun () -> objectProto)
                (Some 64)
                [
                    Js.Runtime.JsEntityDef.methodBuiltin0 "toString" "to_string"
                ])
    publishContext ContextOffsets.FunctionProtoAddr functionProto
    if dbg then eprintfn "[objectdef-bootstrap] after-function-proto"

    let arrayProtoDef =
        Js.Runtime.JsEntityDef.prototype
            (Some "Array.prototype")
            (fun () -> objectProto)
            (Some 64)
            []
    if dbg then eprintfn "[objectdef-bootstrap] after-array-proto"

    let stringProto =
        realizePrototypeDef jit (
            Js.Runtime.JsEntityDef.prototype
                (Some "String.prototype")
                (fun () -> objectProto)
                (Some 64)
                [
                    Js.Runtime.JsEntityDef.methodBuiltin0 "toString" "to_string"
                    Js.Runtime.JsEntityDef.methodBuiltin0 "valueOf" "to_string"
                    Js.Runtime.JsEntityDef.methodBuiltin1 "normalize" "unicode_normalize"
                    Js.Runtime.JsEntityDef.methodBuiltin1 "at" "method_str_at"
                    Js.Runtime.JsEntityDef.methodBuiltin1 "charAt" "method_str_charAt"
                    Js.Runtime.JsEntityDef.methodBuiltin1 "charCodeAt" "method_str_charCodeAt"
                    Js.Runtime.JsEntityDef.methodBuiltin2 "substring" "method_str_substring"
                    Js.Runtime.JsEntityDef.methodBuiltin2 "slice" "method_str_slice"
                    Js.Runtime.JsEntityDef.methodBuiltin2 "substr" "method_str_substr"
                    Js.Runtime.JsEntityDef.methodBuiltin2 "indexOf" "method_str_indexOf"
                    Js.Runtime.JsEntityDef.methodBuiltin1 "lastIndexOf" "method_str_lastIndexOf"
                    Js.Runtime.JsEntityDef.methodBuiltin0 "toUpperCase" "method_str_toUpperCase"
                    Js.Runtime.JsEntityDef.methodBuiltin0 "toLowerCase" "method_str_toLowerCase"
                    Js.Runtime.JsEntityDef.methodBuiltin0 "trim" "method_str_trim"
                    Js.Runtime.JsEntityDef.methodBuiltin0 "trimStart" "method_str_trimStart"
                    Js.Runtime.JsEntityDef.methodBuiltin0 "trimEnd" "method_str_trimEnd"
                    Js.Runtime.JsEntityDef.methodBuiltin0 "trimLeft" "method_str_trimStart"
                    Js.Runtime.JsEntityDef.methodBuiltin0 "trimRight" "method_str_trimEnd"
                    Js.Runtime.JsEntityDef.methodBuiltin1 "startsWith" "method_str_startsWith"
                    Js.Runtime.JsEntityDef.methodBuiltin1 "endsWith" "method_str_endsWith"
                    Js.Runtime.JsEntityDef.methodBuiltin1 "includes" "method_str_includes"
                    Js.Runtime.JsEntityDef.methodBuiltin1 "repeat" "method_str_repeat"
                    Js.Runtime.JsEntityDef.methodBuiltin2 "padStart" "method_str_padStart"
                    Js.Runtime.JsEntityDef.methodBuiltin2 "padEnd" "method_str_padEnd"
                ])
    publishContext ContextOffsets.StringProtoAddr stringProto
    if dbg then eprintfn "[objectdef-bootstrap] after-string-proto"

    let numberProto =
        definePrototypeRaw {
            DebugName = Some "Number.prototype"
            Prototype = Some objectProto
            SlotCapacity = Some 32
            Properties = []
        }
    publishContext ContextOffsets.NumberProtoAddr numberProto
    if dbg then eprintfn "[objectdef-bootstrap] after-number-proto"

    let booleanProto =
        definePrototypeRaw {
            DebugName = Some "Boolean.prototype"
            Prototype = Some objectProto
            SlotCapacity = Some 32
            Properties = []
        }
    publishContext ContextOffsets.BooleanProtoAddr booleanProto
    if dbg then eprintfn "[objectdef-bootstrap] after-boolean-proto"

    let regexpProto =
        realizePrototypeDef jit (
            Js.Runtime.JsEntityDef.prototype
                (Some "RegExp.prototype")
                (fun () -> objectProto)
                (Some 32)
                [
                    Js.Runtime.JsEntityDef.methodRuntime "toString" (fun thisBits _ ->
                        match tryGetRegexState thisBits with
                        | Some(_, source, flags) -> stringValue ("/" + source + "/" + regexFlagsText flags)
                        | None -> stringValue "/(?:)/")
                    Js.Runtime.JsEntityDef.accessorNamed
                        "source"
                        (Some (Js.Runtime.JsEntityDef.ValueDef.RuntimeMethod("RegExp.prototype.source", (fun thisBits _ ->
                            match tryGetRegexState thisBits with
                            | Some(_, source, _) -> stringValue source
                            | None -> stringValue "(?:)"))))
                        None
                        (Js.Runtime.JsEntityDef.PropertyAttrs.create false false true)
                    Js.Runtime.JsEntityDef.accessorNamed
                        "flags"
                        (Some (Js.Runtime.JsEntityDef.ValueDef.RuntimeMethod("RegExp.prototype.flags", (fun thisBits _ ->
                            match tryGetRegexState thisBits with
                            | Some(_, _, flags) -> stringValue (regexFlagsText flags)
                            | None -> stringValue ""))))
                        None
                        (Js.Runtime.JsEntityDef.PropertyAttrs.create false false true)
                    Js.Runtime.JsEntityDef.methodRuntime "test" (fun thisBits args ->
                        let input =
                            if args.Length > 0 then
                                Js.Runtime.NetRuntime.valueToString (JsValue.FromBits(int32 (Js.Runtime.NetRuntime.normalizeForwardedHeapValue args.[0])))
                            else
                                ""
                        match tryGetRegexState thisBits with
                        | Some(ptr, source, flags) ->
                            let isGlobal = (flags &&& 1) <> 0
                            let fromPos = if isGlobal then max 0 (Marshal.ReadInt32(ptr + 4n)) else 0
                            let regex = createRegexForFlags source flags
                            let m = regex.Match(input, min fromPos input.Length)
                            if isGlobal then
                                Marshal.WriteInt32(ptr + 4n, if m.Success then m.Index + m.Length else 0)
                            if m.Success then int64 jsTrue else int64 jsFalse
                        | None -> int64 jsFalse)
                    Js.Runtime.JsEntityDef.methodRuntime "exec" (fun thisBits args ->
                        let input =
                            if args.Length > 0 then
                                Js.Runtime.NetRuntime.valueToString (JsValue.FromBits(int32 (Js.Runtime.NetRuntime.normalizeForwardedHeapValue args.[0])))
                            else
                                ""
                        match tryGetRegexState thisBits with
                        | Some(ptr, source, flags) ->
                            let isGlobal = (flags &&& 1) <> 0
                            let fromPos = if isGlobal then max 0 (Marshal.ReadInt32(ptr + 4n)) else 0
                            let regex = createRegexForFlags source flags
                            let m = regex.Match(input, min fromPos input.Length)
                            if m.Success then
                                let resultBits = buildRegexMatchArray input m
                                if isGlobal then Marshal.WriteInt32(ptr + 4n, m.Index + m.Length)
                                resultBits
                            else
                                if isGlobal then Marshal.WriteInt32(ptr + 4n, 0)
                                int64 jsNull
                        | None ->
                            int64 jsNull)
                ])
    publishContext ContextOffsets.RegExpProtoAddr regexpProto
    if dbg then eprintfn "[objectdef-bootstrap] after-regexp-proto"

    let dateProtoDef =
        Js.Runtime.JsEntityDef.prototype
            (Some "Date.prototype")
            (fun () -> objectProto)
            (Some 48)
            []
    if dbg then eprintfn "[objectdef-bootstrap] after-date-proto"

    let objectKeysFn = defineObjectKeysFunctionValue jit
    let objectValuesFn = defineObjectValuesFunctionValue jit
    let objectEntriesFn = defineObjectEntriesFunctionValue jit
    let objectClass =
        Js.Runtime.JsEntityDef.classDefWithHidden
            "Object"
            (Js.Runtime.JsEntityDef.ValueDef.ManagedServiceMethod("Object", (fun _thisBits args ->
                let value =
                    if args.Length > 0 then Js.Runtime.NetRuntime.normalizeForwardedHeapValue args[0]
                    else int64 jsUndefined
                if value = int64 jsUndefined || value = int64 jsNull then
                    defineObjectRaw {
                        DebugName = Some "Object.constructor.empty"
                        Prototype = Some objectProto
                        SlotCapacity = Some 8
                        Properties = []
                    }
                else
                    value)))
            (fun () -> functionProto)
            []
            (Js.Runtime.JsEntityDef.prototype (Some "Object.prototype") (fun () -> int64 jsNull) (Some 64) [])
            [
                Js.Runtime.JsEntityDef.valueMember
                    (Js.Runtime.JsEntityDef.StringKey "keys")
                    objectKeysFn
                    Js.Runtime.JsEntityDef.PropertyAttrs.method_
                Js.Runtime.JsEntityDef.valueMember
                    (Js.Runtime.JsEntityDef.StringKey "values")
                    objectValuesFn
                    Js.Runtime.JsEntityDef.PropertyAttrs.method_
                Js.Runtime.JsEntityDef.valueMember
                    (Js.Runtime.JsEntityDef.StringKey "entries")
                    objectEntriesFn
                    Js.Runtime.JsEntityDef.PropertyAttrs.method_
                Js.Runtime.JsEntityDef.methodManagedService "getOwnPropertySymbols" objectGetOwnPropertySymbolsImpl
                Js.Runtime.JsEntityDef.methodBuiltin1 "getOwnPropertyNames" "obj_keys_enum"
                Js.Runtime.JsEntityDef.methodManagedService "getPrototypeOf" (fun _thisBits args ->
                    let targetBits = if args.Length > 0 then args[0] else int64 jsUndefined
                    tryGetDirectPrototypeBits targetBits |> Option.defaultValue (int64 jsNull))
                Js.Runtime.JsEntityDef.methodBuiltin2 "setPrototypeOf" "js_object_set_prototype_static"
                Js.Runtime.JsEntityDef.methodManagedService "create" (fun thisBits args ->
                    let protoBits = if args.Length > 0 then args[0] else int64 jsUndefined
                    let propsBits = if args.Length > 1 then args[1] else int64 jsUndefined
                    applyObjectCreate thisBits protoBits propsBits)
            ]
    let objectCtor, _ = realizeClassDef jit objectClass
    // Keep the live Object constructor bound to the bootstrap Object.prototype
    // instance published in context. Plain object allocation already uses
    // ContextOffsets.ObjectProtoAddr as its default prototype, so letting
    // realizeClassDef keep its freshly allocated duplicate instance prototype
    // splits `Object.prototype` from `{}`'s actual prototype chain.
    linkConstructorAndPrototype objectCtor objectProto
    if dbg then eprintfn "[objectdef-bootstrap] after-object-ctor"
    if dbg then eprintfn "[objectdef-bootstrap] after-object-link"
    if System.Environment.GetEnvironmentVariable("JS_TRACE_OBJECT_BOOTSTRAP") = "1" then
        let rawPtr = objectPtrFromVal objectCtor |> resolveForwardedHeapPtr
        let companionRaw = Marshal.ReadInt32(rawPtr + 8n)
        let keysBits = Js.Runtime.NetRuntime.getNamedProperty objectCtor "keys"
        let valuesBits = Js.Runtime.NetRuntime.getNamedProperty objectCtor "values"
        let entriesBits = Js.Runtime.NetRuntime.getNamedProperty objectCtor "entries"
        eprintfn "[object-bootstrap] ctor=%d companionRaw=%d keys=%d values=%d entries=%d"
            objectCtor companionRaw keysBits valuesBits entriesBits
    publishGlobal "Object" objectCtor
    if dbg then eprintfn "[objectdef-bootstrap] after-object-globals"
    if dbg then eprintfn "[objectdef-bootstrap] after-object-proto-methods"
    // Keep prototype mutation semantics in shared runtime code instead of
    // relying on source-compiled proto helpers. Both optimized and
    // baseline-v2 paths need the same behavior here, including host-wrapper
    // shadow prototypes.

    let isArrayBits (bits: int64) =
        let bits = Js.Runtime.NetRuntime.normalizeForwardedHeapValue bits
        let raw = int32 bits
        raw <> 0
        && Js.Value.Tagged.isHeap raw
        && ((int64 (Marshal.ReadInt32(objectPtrFromVal bits |> resolveForwardedPtr)) &&& 0xFFL) = int64 HeapTag.Array)

    let arrayLikeLengthBits (bits: int64) =
        let bits = Js.Runtime.NetRuntime.normalizeForwardedHeapValue bits
        let raw = int32 bits
        if raw <> 0 && Js.Value.Tagged.isHeap raw then
            if isArrayBits bits then
                let ptr = objectPtrFromVal bits |> resolveForwardedPtr
                (Marshal.ReadInt32(ptr) >>> 16) &&& 0xFFFF
            else
                let lenBits = Js.Runtime.NetRuntime.getNamedProperty bits "length" |> Js.Runtime.NetRuntime.normalizeForwardedHeapValue
                let lenVal = JsValue.FromBits(int32 lenBits)
                if lenBits = int64 jsUndefined || lenBits = int64 jsNull then 0
                elif lenVal.IsSmi then max 0 (lenVal.ToSmi())
                elif lenVal.IsInt32 then max 0 (lenVal.ToInt32())
                elif lenVal.IsNumber then max 0 (int lenVal.AsDouble)
                else 0
        else
            0

    let arrayLikeIndexBits (bits: int64) (idx: int) =
        let bits = Js.Runtime.NetRuntime.normalizeForwardedHeapValue bits
        let raw = int32 bits
        if raw <> 0 && Js.Value.Tagged.isHeap raw then
            if isArrayBits bits then
                let ptr = objectPtrFromVal bits |> resolveForwardedPtr
                let len = (Marshal.ReadInt32(ptr) >>> 16) &&& 0xFFFF
                if idx >= 0 && idx < len then
                    int64 (Marshal.ReadInt32(ptr + nativeint (8 + idx * 4)))
                    |> Js.Runtime.NetRuntime.normalizeForwardedHeapValue
                else
                    int64 jsUndefined
            else
                Js.Runtime.NetRuntime.getNamedProperty bits (string idx)
                |> Js.Runtime.NetRuntime.normalizeForwardedHeapValue
        else
            int64 jsUndefined

    let arrayFromManaged (args: int64 array) =
        let sourceBits =
            if args.Length > 0 then args[0] |> Js.Runtime.NetRuntime.normalizeForwardedHeapValue
            else int64 jsUndefined
        let mapFnBits =
            if args.Length > 1 then args[1] |> Js.Runtime.NetRuntime.normalizeForwardedHeapValue
            else int64 jsUndefined
        let thisArgBits =
            if args.Length > 2 then args[2] |> Js.Runtime.NetRuntime.normalizeForwardedHeapValue
            else int64 jsUndefined
        let hasMapper =
            mapFnBits <> int64 jsUndefined
            && mapFnBits <> int64 jsNull
            && mapFnBits <> int64 jsFalse
            && mapFnBits <> int64 (mkSmi 0)
        let resultBits = arrayValue [||]
        let pushValue (valueBits: int64) (idx: int) =
            let valueBits = valueBits |> Js.Runtime.NetRuntime.normalizeForwardedHeapValue
            let outBits =
                if hasMapper then
                    let callArgsBits = arrayValue [| valueBits; int64 (mkSmi idx) |]
                    Compile.invokeFnApplyManaged jit mapFnBits thisArgBits callArgsBits
                    |> Js.Runtime.NetRuntime.normalizeForwardedHeapValue
                else
                    valueBits
            arrayPushValue resultBits outBits |> ignore

        if isArrayBits sourceBits then
            let len = arrayLikeLengthBits sourceBits
            for i = 0 to len - 1 do
                pushValue (arrayLikeIndexBits sourceBits i) i
        else
            let iterFnBits =
                if sourceBits = int64 jsUndefined || sourceBits = int64 jsNull then int64 jsUndefined
                else Js.Runtime.NetRuntime.getNamedProperty sourceBits "@@1" |> Js.Runtime.NetRuntime.normalizeForwardedHeapValue
            if iterFnBits <> int64 jsUndefined && iterFnBits <> int64 jsNull then
                let noArgsBits = arrayValue [||]
                let mutable iterBits =
                    Compile.invokeFnApplyManaged jit iterFnBits sourceBits noArgsBits
                    |> Js.Runtime.NetRuntime.normalizeForwardedHeapValue
                let mutable idx = 0
                let mutable done_ = false
                while not done_ do
                    iterBits <- iterBits |> Js.Runtime.NetRuntime.normalizeForwardedHeapValue
                    let nextFnBits = Js.Runtime.NetRuntime.getNamedProperty iterBits "next" |> Js.Runtime.NetRuntime.normalizeForwardedHeapValue
                    let stepBits =
                        Compile.invokeFnApplyManaged jit nextFnBits iterBits noArgsBits
                        |> Js.Runtime.NetRuntime.normalizeForwardedHeapValue
                    let doneBits = Js.Runtime.NetRuntime.getNamedProperty stepBits "done" |> Js.Runtime.NetRuntime.normalizeForwardedHeapValue
                    if doneBits = int64 jsTrue then
                        done_ <- true
                    else
                        pushValue (Js.Runtime.NetRuntime.getNamedProperty stepBits "value") idx
                        idx <- idx + 1
            else
                let len = arrayLikeLengthBits sourceBits
                for i = 0 to len - 1 do
                    pushValue (arrayLikeIndexBits sourceBits i) i
        resultBits |> Js.Runtime.NetRuntime.normalizeForwardedHeapValue

    let arrayClass =
        Js.Runtime.JsEntityDef.classDefWithHidden
            "Array"
            (Js.Runtime.JsEntityDef.ValueDef.ManagedServiceMethod("Array", (fun _thisBits args ->
                if args.Length = 1 then
                    let arg = JsValue.FromBits(int32 (Js.Runtime.NetRuntime.normalizeForwardedHeapValue args[0]))
                    let lengthOpt =
                        if arg.IsSmi then Some(arg.ToSmi())
                        elif arg.IsInt32 then Some(arg.ToInt32())
                        else None
                    match lengthOpt with
                    | Some length when length >= 0 ->
                        Array.create length (int64 jsUndefined) |> arrayValue
                    | _ ->
                        arrayValue args
                else
                    arrayValue args)))
            (fun () -> functionProto)
            []
            arrayProtoDef
            [
                Js.Runtime.JsEntityDef.methodBuiltin1 "isArray" "js_array_is_array_static"
                Js.Runtime.JsEntityDef.methodManagedService "from" (fun _thisBits args -> arrayFromManaged args)
                Js.Runtime.JsEntityDef.methodManagedService "of" (fun _thisBits args -> arrayValue args)
            ]
    let arrayCtor, arrayProto = realizeClassDef jit arrayClass
    publishContext ContextOffsets.ArrayProtoAddr arrayProto
    publishGlobal "Array" arrayCtor
    if dbg then eprintfn "[objectdef-bootstrap] after-array-ctor"

    let typedArrayCtorSource ctorName =
        "(function(input) { " +
        "var a = []; var i = 0; " +
        "if (typeof input === 'number') { a.length = input; while (i < input) { a[i] = 0; i = i + 1; } } " +
        "else if (input && typeof input.length === 'number') { a.length = input.length; while (i < input.length) { a[i] = input[i] || 0; i = i + 1; } } " +
        "else { a.length = 0; } " +
        "a.byteLength = a.length; a.buffer = a; " +
        "a.set = function(src, offset) { offset = offset || 0; var j = 0; while (j < src.length) { this[offset + j] = src[j]; j = j + 1; } }; " +
        "a.subarray = function(start, end) { start = start || 0; if (end === undefined || end > this.length) end = this.length; var out = []; var j = start; while (j < end) { out[out.length] = this[j]; j = j + 1; } return new " + ctorName + "(out); }; " +
        "return a; })"

    let defineTypedArrayCtor name =
        let makeTypedArray (args: int64 array) =
            let length =
                if args.Length > 0 then
                    let input = JsValue.FromBits(int32 (Js.Runtime.NetRuntime.normalizeForwardedHeapValue args[0]))
                    if input.IsSmi then max 0 (input.ToSmi())
                    elif input.IsInt32 then max 0 (input.ToInt32())
                    else 0
                else 0
            let arrBits = Array.create length (int64 (mkSmi 0)) |> arrayValue
            Js.Runtime.NetRuntime.setNamedPropertySafe arrBits "byteLength" (int64 (mkSmi length))
            Js.Runtime.NetRuntime.setNamedPropertySafe arrBits "buffer" arrBits
            arrBits
        let typedArrayClass =
            Js.Runtime.JsEntityDef.classDefWithHidden
                name
                (Js.Runtime.JsEntityDef.ValueDef.ManagedServiceMethod(name, (fun _thisBits args -> makeTypedArray args)))
                (fun () -> functionProto)
                []
                (Js.Runtime.JsEntityDef.prototype (Some (name + ".prototype")) (fun () -> arrayProto) (Some 32) [])
                []
        let ctor, _ = realizeClassDef jit typedArrayClass
        publishGlobal name ctor

    defineTypedArrayCtor "Uint8Array"
    defineTypedArrayCtor "Uint16Array"
    defineTypedArrayCtor "Int32Array"
    // Temporary bring-up override:
    // the current shared QuoteLang array mutator builtins are still corrupting
    // dense arrays under baseline runtime-exec (pop/shift/unshift observed
    // returning/mutating the wrong slots). Keep semantics on the shared runtime
    // surface by replacing the live Array.prototype entries with managed
    // implementations that use the shared dense array get/set/length primitives.
    let isFrozenArray bits =
        getHiddenObjectFlag bits Js.Runtime.NetRuntime.HiddenSlot.ObjectFrozen = int64 jsTrue
    if System.Environment.GetEnvironmentVariable("JS_BASELINE_V3") <> "1"
       && not (baselineV4Enabled ()) then
        ignore (defineNativeBuiltinMethodProperty1 jit arrayProto "push" PropertyFlags.method_ "method_arr_push")
        ignore (defineNativeBuiltinMethodProperty0 jit arrayProto "pop" PropertyFlags.method_ "method_arr_pop")
        ignore (defineNativeBuiltinMethodProperty0 jit arrayProto "shift" PropertyFlags.method_ "method_arr_shift")
        ignore (defineMethodPropertyFromSource jit arrayProto "unshift" PropertyFlags.method_ "(function(value) { var len = this.length; var i = len; while (i > 0) { i = i - 1; this[i + 1] = this[i]; } this[0] = value; this.length = len + 1; return len + 1; })")
    if dbg then eprintfn "[objectdef-bootstrap] after-array-overrides"

    let functionClass =
        Js.Runtime.JsEntityDef.classDefWithHidden
            "Function"
            (Js.Runtime.JsEntityDef.ValueDef.ManagedServiceMethod("Function", (fun _thisBits args ->
                let sourceArgs =
                    if args.Length = 0 then
                        [| stringValue "" |]
                    else
                        args
                        |> Array.map (fun bits ->
                            if bits = int64 jsUndefined then stringValue ""
                            else stringValue (Js.Runtime.NetRuntime.valueToString (JsValue.FromBits(int32 bits))))
                let argsArrayBits = arrayValue sourceArgs
                Compile.compileDynamicFunctionFromArgsArray argsArrayBits)))
            (fun () -> functionProto)
            []
            (Js.Runtime.JsEntityDef.prototype (Some "Function.prototype") (fun () -> objectProto) (Some 64) [])
            []
    let functionCtor, _ = realizeClassDef jit functionClass
    publishGlobal "Function" functionCtor
    if dbg then eprintfn "[objectdef-bootstrap] after-function-ctor"

    let stringClass =
        Js.Runtime.JsEntityDef.classDef
            "String"
            (Js.Runtime.JsEntityDef.ValueDef.ManagedServiceMethod("String", (fun _thisBits args ->
                if args.Length = 0 || args[0] = int64 jsUndefined then
                    stringValue ""
                else
                    stringValue (Js.Runtime.NetRuntime.valueToString (JsValue.FromBits(int32 (Js.Runtime.NetRuntime.normalizeForwardedHeapValue args[0])))))))
            (fun () -> functionProto)
            (Js.Runtime.JsEntityDef.prototype (Some "String.prototype") (fun () -> objectProto) (Some 40) [])
            [
                Js.Runtime.JsEntityDef.methodRuntime "fromCharCode" (fun _thisBits args ->
                    if args.Length = 0 then
                        stringValue ""
                    else
                        let chars =
                            args
                            |> Array.map (fun bits ->
                                let n = valueBitsToNumber bits
                                let code =
                                    if Double.IsNaN n || Double.IsInfinity n then 0
                                    else int (Math.Truncate n) &&& 0xFFFF
                                char code)
                        stringValue (String chars))
            ]
    let stringCtor, _ = realizeClassDef jit stringClass
    publishGlobal "String" stringCtor
    if dbg then eprintfn "[objectdef-bootstrap] after-string-ctor"

    let numberClass =
        Js.Runtime.JsEntityDef.classDef
            "Number"
            (Js.Runtime.JsEntityDef.ValueDef.RuntimeMethod(
                "Number",
                fun _ args ->
                    if args.Length = 0 then
                        Compile.domInt 0
                    else
                        Compile.domFloat (valueBitsToNumber args[0])))
            (fun () -> functionProto)
            (Js.Runtime.JsEntityDef.prototype (Some "Number.prototype") (fun () -> objectProto) (Some 24) [])
            [
                Js.Runtime.JsEntityDef.data "NaN" (Compile.domFloat System.Double.NaN)
                Js.Runtime.JsEntityDef.data "POSITIVE_INFINITY" (Compile.domFloat System.Double.PositiveInfinity)
                Js.Runtime.JsEntityDef.data "NEGATIVE_INFINITY" (Compile.domFloat System.Double.NegativeInfinity)
                Js.Runtime.JsEntityDef.data "MAX_VALUE" (Compile.domFloat System.Double.MaxValue)
                Js.Runtime.JsEntityDef.data "MIN_VALUE" (Compile.domFloat System.Double.Epsilon)
                Js.Runtime.JsEntityDef.data "MAX_SAFE_INTEGER" (Compile.domFloat 9007199254740991.0)
                Js.Runtime.JsEntityDef.data "MIN_SAFE_INTEGER" (Compile.domFloat -9007199254740991.0)
                Js.Runtime.JsEntityDef.data "EPSILON" (Compile.domFloat System.Double.Epsilon)
                Js.Runtime.JsEntityDef.methodBuiltin1 "isNaN" "number_isNaN"
                Js.Runtime.JsEntityDef.methodBuiltin1 "isFinite" "number_isFinite"
                Js.Runtime.JsEntityDef.methodBuiltin1 "isInteger" "number_isInteger"
                Js.Runtime.JsEntityDef.methodBuiltin1 "isSafeInteger" "number_isSafeInteger"
            ]
    let numberCtor, _ = realizeClassDef jit numberClass
    publishGlobal "Number" numberCtor
    if dbg then eprintfn "[objectdef-bootstrap] after-number-ctor"

    let booleanClass =
        Js.Runtime.JsEntityDef.classDef
            "Boolean"
            (Js.Runtime.JsEntityDef.ValueDef.ManagedServiceMethod("Boolean", (fun _thisBits args ->
                if args.Length = 0 then int64 jsFalse
                else
                    let value = Js.Runtime.NetRuntime.normalizeForwardedHeapValue args[0]
                    if value = int64 jsUndefined || value = int64 jsNull || value = int64 jsFalse then
                        int64 jsFalse
                    else
                        let v = JsValue.FromBits(int32 value)
                        if (v.IsSmi && v.ToSmi() = 0) || (v.IsInt32 && v.ToInt32() = 0) then int64 jsFalse
                        else int64 jsTrue)))
            (fun () -> functionProto)
            (Js.Runtime.JsEntityDef.prototype (Some "Boolean.prototype") (fun () -> objectProto) (Some 8) [])
            []
    let booleanCtor, _ = realizeClassDef jit booleanClass
    publishGlobal "Boolean" booleanCtor
    if dbg then eprintfn "[objectdef-bootstrap] after-boolean-ctor"

    publishGlobal "regexCompileNative" (defineBuiltinFunctionValue2 jit "regex_compile")
    let regexpCtor =
        defineMethodValue jit "RegExp" (fun _thisBits args ->
            let source, flags =
                match args |> Array.tryItem 0 with
                | Some bits ->
                    match tryGetRegexState bits with
                    | Some(_, existingSource, existingFlags) when args.Length < 2 ->
                        existingSource, existingFlags
                    | _ ->
                        let sourceText = Js.Runtime.NetRuntime.valueToString (JsValue.FromBits(int32 (Js.Runtime.NetRuntime.normalizeForwardedHeapValue bits)))
                        let flagsText =
                            args
                            |> Array.tryItem 1
                            |> Option.filter (fun v -> v <> int64 jsUndefined)
                            |> Option.map (fun v -> Js.Runtime.NetRuntime.valueToString (JsValue.FromBits(int32 (Js.Runtime.NetRuntime.normalizeForwardedHeapValue v))))
                            |> Option.defaultValue ""
                        sourceText, regexFlagsFromString flagsText
                | None -> "(?:)", 0
            createManagedRegexObject source flags)
    defineProperty regexpCtor { Name = "prototype"; Value = regexpProto; Flags = PropertyFlags.data }
    publishGlobal "RegExp" regexpCtor
    if dbg then eprintfn "[objectdef-bootstrap] after-regexp-ctor"

    let mkDateFromParts (year: int) (month: int) (day: int) (hour: int) (minute: int) (second: int) (millisecond: int) =
        let baseDt = DateTimeOffset(year, 1, 1, 0, 0, 0, TimeSpan.Zero)
        baseDt.AddMonths(month).AddDays(float (day - 1)).AddHours(float hour).AddMinutes(float minute).AddSeconds(float second).AddMilliseconds(float millisecond)

    let parseDateBits (bits: int64) =
        let v = JsValue.FromBits(int32 bits)
        if v.IsString then
            let text = Js.Runtime.NetRuntime.valueToString v
            match DateTimeOffset.TryParse(text, Globalization.CultureInfo.InvariantCulture, Globalization.DateTimeStyles.AssumeUniversal ||| Globalization.DateTimeStyles.AdjustToUniversal) with
            | true, dt -> Compile.domFloat (float (dt.ToUnixTimeMilliseconds()))
            | _ -> Compile.domFloat nan
        else
            bits

    let mutable realizedDateProto = 0L

    let dateClass =
        Js.Runtime.JsEntityDef.classDefWithHidden
            "Date"
            (Js.Runtime.JsEntityDef.ValueDef.ManagedServiceMethod("Date", (fun thisBits args ->
                let thisVal = JsValue.FromBits(int32 thisBits)
                let thisProtoBits =
                    if thisVal.IsObject || thisVal.IsFunction || thisVal.IsArray then
                        tryGetDirectPrototypeBits thisBits |> Option.defaultValue 0L
                    else
                        0L
                let tsBits =
                    if args.Length = 0 then
                        Compile.domFloat (float (DateTimeOffset.UtcNow.ToUnixTimeMilliseconds()))
                    elif args.Length > 1 && args[1] <> int64 jsUndefined then
                        let argInt idx def =
                            if idx < args.Length && args[idx] <> int64 jsUndefined then
                                let n = valueBitsToNumber args[idx]
                                if Double.IsNaN n then def else int n
                            else
                                def
                        try
                            let dt =
                                mkDateFromParts
                                    (argInt 0 1970)
                                    (argInt 1 0)
                                    (argInt 2 1)
                                    (argInt 3 0)
                                    (argInt 4 0)
                                    (argInt 5 0)
                                    (argInt 6 0)
                            Compile.domFloat (float (dt.ToUnixTimeMilliseconds()))
                        with _ ->
                            Compile.domFloat nan
                    else
                        parseDateBits args[0]
                if thisProtoBits <> realizedDateProto then
                    stringValue (DateTimeOffset.UtcNow.ToString("r", Globalization.CultureInfo.InvariantCulture))
                else
                    Js.Runtime.NetRuntime.setHiddenSlot thisBits Js.Runtime.NetRuntime.HiddenSlot.DateTimestamp tsBits
                    thisBits)))
            (fun () -> functionProto)
            []
            { dateProtoDef with
                Members = [
                    Js.Runtime.JsEntityDef.methodManagedService "getTime" (fun thisBits _ -> dateTimestampBitsOrNaN thisBits)
                    Js.Runtime.JsEntityDef.methodManagedService "valueOf" (fun thisBits _ -> dateTimestampBitsOrNaN thisBits)
                    Js.Runtime.JsEntityDef.methodManagedService "getFullYear" (fun thisBits _ ->
                        let ms = dateTimestampMillisOrNaN thisBits
                        if Double.IsNaN ms then Compile.domFloat nan else int64 (mkSmi (DateTimeOffset.FromUnixTimeMilliseconds(int64 ms).UtcDateTime.Year)))
                    Js.Runtime.JsEntityDef.methodManagedService "getMonth" (fun thisBits _ ->
                        let ms = dateTimestampMillisOrNaN thisBits
                        if Double.IsNaN ms then Compile.domFloat nan else int64 (mkSmi (DateTimeOffset.FromUnixTimeMilliseconds(int64 ms).UtcDateTime.Month - 1)))
                    Js.Runtime.JsEntityDef.methodManagedService "getDate" (fun thisBits _ ->
                        let ms = dateTimestampMillisOrNaN thisBits
                        if Double.IsNaN ms then Compile.domFloat nan else int64 (mkSmi (DateTimeOffset.FromUnixTimeMilliseconds(int64 ms).UtcDateTime.Day)))
                    Js.Runtime.JsEntityDef.methodManagedService "getHours" (fun thisBits _ ->
                        let ms = dateTimestampMillisOrNaN thisBits
                        if Double.IsNaN ms then Compile.domFloat nan else int64 (mkSmi (DateTimeOffset.FromUnixTimeMilliseconds(int64 ms).UtcDateTime.Hour)))
                    Js.Runtime.JsEntityDef.methodManagedService "getMinutes" (fun thisBits _ ->
                        let ms = dateTimestampMillisOrNaN thisBits
                        if Double.IsNaN ms then Compile.domFloat nan else int64 (mkSmi (DateTimeOffset.FromUnixTimeMilliseconds(int64 ms).UtcDateTime.Minute)))
                    Js.Runtime.JsEntityDef.methodManagedService "getSeconds" (fun thisBits _ ->
                        let ms = dateTimestampMillisOrNaN thisBits
                        if Double.IsNaN ms then Compile.domFloat nan else int64 (mkSmi (DateTimeOffset.FromUnixTimeMilliseconds(int64 ms).UtcDateTime.Second)))
                    Js.Runtime.JsEntityDef.methodManagedService "getMilliseconds" (fun thisBits _ ->
                        let ms = dateTimestampMillisOrNaN thisBits
                        if Double.IsNaN ms then Compile.domFloat nan else int64 (mkSmi (DateTimeOffset.FromUnixTimeMilliseconds(int64 ms).UtcDateTime.Millisecond)))
                    Js.Runtime.JsEntityDef.methodManagedService "toISOString" (fun thisBits _ ->
                        let ms = dateTimestampMillisOrNaN thisBits
                        if Double.IsNaN ms then stringValue "Invalid Date"
                        else stringValue (DateTimeOffset.FromUnixTimeMilliseconds(int64 ms).UtcDateTime.ToString("yyyy-MM-dd'T'HH:mm:ss.fff'Z'", Globalization.CultureInfo.InvariantCulture)))
                    Js.Runtime.JsEntityDef.methodManagedService "toString" (fun thisBits _ ->
                        let ms = dateTimestampMillisOrNaN thisBits
                        if Double.IsNaN ms then stringValue "Invalid Date"
                        else stringValue (DateTimeOffset.FromUnixTimeMilliseconds(int64 ms).ToUniversalTime().ToString("r", Globalization.CultureInfo.InvariantCulture)))
                    Js.Runtime.JsEntityDef.methodManagedService "toJSON" (fun thisBits _ ->
                        let ms = dateTimestampMillisOrNaN thisBits
                        if Double.IsNaN ms then int64 jsNull
                        else stringValue (DateTimeOffset.FromUnixTimeMilliseconds(int64 ms).UtcDateTime.ToString("yyyy-MM-dd'T'HH:mm:ss.fff'Z'", Globalization.CultureInfo.InvariantCulture)))
                ] }
            [
                Js.Runtime.JsEntityDef.methodManagedService "now" (fun _this _args ->
                    Compile.domFloat (float (DateTimeOffset.UtcNow.ToUnixTimeMilliseconds())))
                Js.Runtime.JsEntityDef.methodManagedService "parse" (fun _this args ->
                    let argBits = if args.Length > 0 then args[0] else int64 jsUndefined
                    parseDateBits argBits)
                Js.Runtime.JsEntityDef.methodManagedService "UTC" (fun _this args ->
                    let argInt idx def =
                        if idx < args.Length && args[idx] <> int64 jsUndefined then
                            let n = valueBitsToNumber args[idx]
                            if Double.IsNaN n then def else int n
                        else
                            def
                    try
                        let dt =
                            mkDateFromParts
                                (argInt 0 1970)
                                (argInt 1 0)
                                (argInt 2 1)
                                (argInt 3 0)
                                (argInt 4 0)
                                (argInt 5 0)
                                (argInt 6 0)
                        Compile.domFloat (float (dt.ToUnixTimeMilliseconds()))
                    with _ ->
                        Compile.domFloat nan)
            ]
    let dateCtor, dateProto = realizeClassDef jit dateClass
    realizedDateProto <- dateProto
    publishGlobal "Date" dateCtor
    if dbg then eprintfn "[objectdef-bootstrap] after-date-ctor"

    if dbg then eprintfn "[objectdef-bootstrap] before-runtime-helper-globals"
    publishGlobal "symbolAllocNative" (defineBuiltinFunctionValue0 jit "symbol_alloc")
    publishGlobal "symbolWellKnownNative" (defineBuiltinFunctionValue1 jit "symbol_wellknown")
    publishGlobal "jsonStringifyNative" (defineBuiltinFunctionValue1 jit "json_stringify")
    let microtaskEnqueueFn = defineBuiltinFunctionValue1 jit "microtask_enqueue"
    publishGlobal "dynCompileNative" (defineBuiltinFunctionValue1 jit "dyn_compile")
    publishGlobal "dateNowNative" (defineBuiltinFunctionValue0 jit "date_now")
    publishGlobal "isRegexValue" (defineBuiltinFunctionValue1 jit "is_regex")
    publishGlobal "regexIsGlobalNative" (defineBuiltinFunctionValue1 jit "regex_is_global")
    publishGlobal "regexGetLastIndexNative" (defineBuiltinFunctionValue1 jit "regex_get_last_index")
    publishGlobal "regexSetLastIndexNative" (defineBuiltinFunctionValue2 jit "regex_set_last_index")
    publishGlobal "regexGetSourceNative" (defineBuiltinFunctionValue1 jit "regex_get_source")
    publishGlobal "regexGetFlagsBitsNative" (defineBuiltinFunctionValue1 jit "regex_get_flags_bits")
    publishGlobal "regexExecFromNative" (defineBuiltinFunctionValue3 jit "regex_exec_from")
    let regexTestFn = defineBuiltinFunctionValue2 jit "regex_test"
    publishGlobal "regexTestNative" regexTestFn
    publishGlobal "regExpTestMethod" (
        defineMethodValue jit "regExpTestMethod" (fun thisBits args ->
            let strBits = if args.Length > 0 then args[0] else int64 jsUndefined
            invokeMethod jit regexTestFn (int64 jsUndefined) [| thisBits; strBits |]))
    publishGlobal "strSearchRegexNative" (defineBuiltinFunctionValue2 jit "str_search_re")
    publishGlobal "strMatchRegexNative" (defineBuiltinFunctionValue2 jit "str_match_re")
    publishGlobal "strCharAtNative" (defineBuiltinFunctionValue2 jit "method_str_charAt")
    publishGlobal "strCharCodeAtNative" (defineBuiltinFunctionValue2 jit "method_str_charCodeAt")
    publishGlobal "strSubstringNative" (defineBuiltinFunctionValue3 jit "method_str_substring")
    publishGlobal "strSubstrNative" (defineBuiltinFunctionValue3 jit "method_str_substr")
    publishGlobal "strSliceNative" (defineBuiltinFunctionValue3 jit "method_str_slice")
    publishGlobal "strIndexOfNative" (defineBuiltinFunctionValue3 jit "method_str_indexOf")
    publishGlobal "strLastIndexOfNative" (defineBuiltinFunctionValue2 jit "method_str_lastIndexOf")
    publishGlobal "strToUpperCaseNative" (defineBuiltinFunctionValue1 jit "method_str_toUpperCase")
    publishGlobal "strToLowerCaseNative" (defineBuiltinFunctionValue1 jit "method_str_toLowerCase")
    publishGlobal "strTrimNative" (defineBuiltinFunctionValue1 jit "method_str_trim")
    publishGlobal "strTrimStartNative" (defineBuiltinFunctionValue1 jit "method_str_trimStart")
    publishGlobal "strTrimEndNative" (defineBuiltinFunctionValue1 jit "method_str_trimEnd")
    publishGlobal "strRepeatNative" (defineBuiltinFunctionValue2 jit "method_str_repeat")
    publishGlobal "strPadStartNative" (defineBuiltinFunctionValue3 jit "method_str_padStart")
    publishGlobal "strPadEndNative" (defineBuiltinFunctionValue3 jit "method_str_padEnd")
    publishGlobal "strReplaceNative" (defineBuiltinFunctionValue3 jit "method_str_replace")
    let enqueueMicrotaskDirect callbackBits =
        syncHeapFromContext ()
        let nodeAddr = Heap.get().AllocRaw(24)
        Marshal.WriteInt64(nodeAddr + 0n, callbackBits)
        Marshal.WriteInt64(nodeAddr + 8n, 0L)
        Marshal.WriteInt64(nodeAddr + 16n, 0L)
        let tailAddr = Context.contextPtr + nativeint (int ContextOffsets.MicrotaskQueueTail)
        let headAddr = Context.contextPtr + nativeint (int ContextOffsets.MicrotaskQueueHead)
        let tailNode = Marshal.ReadInt64(tailAddr)
        if tailNode = 0L then
            Marshal.WriteInt64(headAddr, int64 nodeAddr)
            Marshal.WriteInt64(tailAddr, int64 nodeAddr)
        else
            Marshal.WriteInt64(nativeint tailNode + 16n, int64 nodeAddr)
            Marshal.WriteInt64(tailAddr, int64 nodeAddr)
        syncAllocPtrToContext ()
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
                match tryGetRegexState sepBits with
                | Some(_, source, flags) ->
                    let regex = createRegexForFlags source flags
                    let mutable last = 0
                    let mutable count = 0
                    let matches = regex.Matches(self)
                    for m in matches do
                        if count < limit then
                            pushString (self.Substring(last, m.Index - last))
                            count <- count + 1
                        let mutable gi = 1
                        while gi < m.Groups.Count && count < limit do
                            let g = m.Groups.[gi]
                            if g.Success then pushString g.Value else arrayPushValue arrBits (int64 jsUndefined) |> ignore
                            count <- count + 1
                            gi <- gi + 1
                        last <- m.Index + m.Length
                    if count < limit then
                        pushString (self.Substring(last))
                    arrBits
                | None ->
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
    publishGlobal "strSplitNative" (defineMethodValue jit "strSplitNative" managedStringSplit)
    let parseIntNativeFn = defineBuiltinFunctionValue1 jit "parseInt"
    let parseIntRadixNativeFn = defineBuiltinFunctionValue2 jit "parseInt_radix"
    let numberIsNaNNativeFn = defineBuiltinFunctionValue1 jit "number_isNaN"
    let numberIsFiniteNativeFn = defineBuiltinFunctionValue1 jit "number_isFinite"
    publishGlobal
        "fnApplyNative"
        (defineMethodValue jit "fnApplyNative" (fun _this args ->
            if args.Length >= 3 then
                Compile.invokeFnApplyManaged jit args[0] args[1] args[2]
                |> Js.Runtime.NetRuntime.normalizeForwardedHeapValue
            else
                int64 jsUndefined))
    publishGlobal "proxyCreateNative" (defineBuiltinFunctionValue5 jit "proxy_create")
    publishGlobal "proxySetDeleteTrapNative" (defineBuiltinFunctionValue2 jit "proxy_set_delete_trap")
    let dynamicImportNativeFn = defineBuiltinFunctionValue1 jit "dynamic_import"
    let consoleValFn = defineBuiltinFunctionValue1 jit "console_log_val"
    let consoleSpaceFn = defineBuiltinFunctionValue0 jit "console_log_space"
    let consoleNewlineFn = defineBuiltinFunctionValue0 jit "console_log_newline"
    publishGlobal "compiledCountNative" (defineBuiltinFunctionValue0 jit "lazy_compiled_count")
    let managedMath1 name op =
        defineMethodValue jit ("Math." + name) (fun _thisBits args ->
            let x =
                args
                |> Array.tryItem 0
                |> Option.defaultValue (int64 jsUndefined)
                |> valueBitsToNumber
            Compile.domFloat (op x))
    let managedMath2 name op =
        defineMethodValue jit ("Math." + name) (fun _thisBits args ->
            let x =
                args
                |> Array.tryItem 0
                |> Option.defaultValue (int64 jsUndefined)
                |> valueBitsToNumber
            let y =
                args
                |> Array.tryItem 1
                |> Option.defaultValue (int64 jsUndefined)
                |> valueBitsToNumber
            Compile.domFloat (op x y))
    let mathAbsFn = managedMath1 "abs" Math.Abs
    let mathFloorFn = managedMath1 "floor" Math.Floor
    let mathCeilFn = managedMath1 "ceil" Math.Ceiling
    let mathRoundFn = managedMath1 "round" Math.Round
    let mathRandomFn =
        defineMethodValue jit "random" (fun _thisBits _args ->
            Compile.domFloat (Random.Shared.NextDouble()))
    let mathPowFn = managedMath2 "pow" (fun x y -> Math.Pow(x, y))
    let mathSqrtFn = managedMath1 "sqrt" Math.Sqrt
    let mathLogFn = managedMath1 "log" Math.Log
    let mathLog2Fn = managedMath1 "log2" Math.Log2
    let mathLog10Fn = managedMath1 "log10" Math.Log10
    let mathExpFn = managedMath1 "exp" Math.Exp
    let mathSinFn = managedMath1 "sin" Math.Sin
    let mathCosFn = managedMath1 "cos" Math.Cos
    let mathTanFn = managedMath1 "tan" Math.Tan
    let mathCbrtFn = managedMath1 "cbrt" Math.Cbrt
    let mathAtan2Fn = managedMath2 "atan2" (fun x y -> Math.Atan2(x, y))
    let mathHypotFn = managedMath2 "hypot" (fun x y -> Math.Sqrt(x * x + y * y))
    let mathAsinFn = managedMath1 "asin" Math.Asin
    let mathAcosFn = managedMath1 "acos" Math.Acos
    let mathAtanFn = managedMath1 "atan" Math.Atan
    let mathSinhFn = managedMath1 "sinh" Math.Sinh
    let mathCoshFn = managedMath1 "cosh" Math.Cosh
    let mathTanhFn = managedMath1 "tanh" Math.Tanh
    let mathLog1pFn = managedMath1 "log1p" (fun x -> Math.Log(1.0 + x))
    let mathExpm1Fn = managedMath1 "expm1" (fun x -> Math.Exp(x) - 1.0)
    let mathAsinhFn = managedMath1 "asinh" Math.Asinh
    let mathAcoshFn = managedMath1 "acosh" Math.Acosh
    let mathAtanhFn = managedMath1 "atanh" Math.Atanh
    let mathClz32Fn = defineBuiltinFunctionValue1 jit "math_clz32"
    let mathImulFn = defineBuiltinFunctionValue2 jit "math_imul"
    if dbg then eprintfn "[objectdef-bootstrap] after-runtime-helper-globals"

    let asyncFunctionCtor = functionCtor
    publishGlobal "AsyncFunction" asyncFunctionCtor
    if dbg then eprintfn "[objectdef-bootstrap] after-asyncfunction-ctor"

    let symbolCtor = installSymbolRuntime jit
    if dbg then eprintfn "[objectdef-bootstrap] after-symbol-runtime"

    let jsonObj =
        defineObjectRaw {
            DebugName = Some "JSON"
            Prototype = Some objectProto
            SlotCapacity = Some 8
            Properties = []
        }
    ignore (defineManagedJsonStringifyMethod jit jsonObj)
    ignore (defineManagedJsonParseMethod jit jsonObj)
    publishGlobal "JSON" jsonObj
    if dbg then eprintfn "[objectdef-bootstrap] after-json"

    let promiseProto =
        defineObjectRaw {
            DebugName = Some "Promise.prototype"
            Prototype = Some objectProto
            SlotCapacity = Some 8
            Properties = []
        }
    let isObjectLikeBits (bits: int64) =
        let value = JsValue.FromBits(int32 (NetRuntime.normalizeForwardedHeapValue bits))
        value.IsObject || value.IsFunction || value.IsArray
    let queuePromiseJob jobBits =
        enqueueMicrotaskDirect jobBits
    let mutable promiseThenMethodBits = 0L
    let mutable promiseFinallyMethodBits = 0L
    let mutable promiseCatchMethodBits = 0L
    let promiseSlotOffset slotIndex = nativeint (8 + slotIndex * 4)
    let promiseStateSlot = 0
    let promiseValueSlot = 1
    let promiseContinuationSlot = 2
    let promiseChildrenSlot = 3
    let promiseOnFulfilledSlot = 4
    let promiseOnRejectedSlot = 5
    let promiseMarkerSlot = 6
    let tryPromiseStatePtr promiseBits =
        let livePromiseBits = NetRuntime.normalizeForwardedHeapValue promiseBits
        if isObjectLikeBits livePromiseBits then
            let ptr = actualTargetPtr livePromiseBits
            let header = Marshal.ReadInt32(ptr)
            let slotCount = header >>> 16
            if slotCount > promiseMarkerSlot
               && Marshal.ReadInt32(ptr + promiseSlotOffset promiseMarkerSlot) = Js.Runtime.Promise.PromiseMarkerVal then
                Some ptr
            else
                None
        else
            None
    let getPromiseField promiseBits fieldName =
        let slotIndex =
            match fieldName with
            | "state" -> Some promiseStateSlot
            | "value" -> Some promiseValueSlot
            | "continuation" -> Some promiseContinuationSlot
            | "children" -> Some promiseChildrenSlot
            | "onFulfilled" -> Some promiseOnFulfilledSlot
            | "onRejected" -> Some promiseOnRejectedSlot
            | _ -> None
        match tryPromiseStatePtr promiseBits, slotIndex with
        | Some ptr, Some slot ->
            int64 (Marshal.ReadInt32(ptr + promiseSlotOffset slot))
            |> NetRuntime.normalizeForwardedHeapValue
        | _, None -> int64 jsUndefined
        | _ -> int64 jsUndefined
    let setPromiseField promiseBits fieldName valueBits =
        let slotIndex =
            match fieldName with
            | "state" -> Some promiseStateSlot
            | "value" -> Some promiseValueSlot
            | "continuation" -> Some promiseContinuationSlot
            | "children" -> Some promiseChildrenSlot
            | "onFulfilled" -> Some promiseOnFulfilledSlot
            | "onRejected" -> Some promiseOnRejectedSlot
            | _ -> None
        match tryPromiseStatePtr promiseBits, slotIndex with
        | Some ptr, Some slot -> Marshal.WriteInt32(ptr + promiseSlotOffset slot, int32 valueBits)
        | _, None -> ()
        | _ -> ()
    let promiseStateValue promiseBits =
        let raw = int32 (getPromiseField promiseBits "state")
        if Js.Value.Tagged.isSmi raw then Js.Value.Tagged.smiValue raw else -1
    let createPromiseInstance debugName stateBits valueBits onFulfilledBits onRejectedBits =
        let internalPromiseProps =
            [ "state"; "value"; "continuation"; "children"; "onFulfilled"; "onRejected"; "marker" ]
            |> List.map (fun name -> { Name = name; Value = int64 jsUndefined; Flags = PropertyFlags.frozen })
        let promiseBits =
            defineObjectRaw {
                DebugName = Some debugName
                Prototype = None
                SlotCapacity = Some 8
                Properties = internalPromiseProps
            }
        let rootStart = Js.Runtime.NetRuntime.pushTemporaryRoots [| promiseBits; stateBits; valueBits; onFulfilledBits; onRejectedBits; promiseThenMethodBits; promiseFinallyMethodBits; promiseCatchMethodBits |]
        try
            let rooted = Js.Runtime.NetRuntime.readTemporaryRoots rootStart 8
            let livePromise = rooted[0]
            Js.Runtime.NetRuntime.setHiddenSlot livePromise Js.Runtime.NetRuntime.HiddenSlot.ProtoShadow promiseProto
            let rootedAfterHidden = Js.Runtime.NetRuntime.readTemporaryRoots rootStart 8
            let livePromise = rootedAfterHidden[0]
            let ptr = actualTargetPtr livePromise
            Marshal.WriteInt32(ptr + promiseSlotOffset promiseStateSlot, int32 rootedAfterHidden[1])
            Marshal.WriteInt32(ptr + promiseSlotOffset promiseValueSlot, int32 rootedAfterHidden[2])
            Marshal.WriteInt32(ptr + promiseSlotOffset promiseContinuationSlot, 0)
            Marshal.WriteInt32(ptr + promiseSlotOffset promiseChildrenSlot, int32 jsUndefined)
            Marshal.WriteInt32(ptr + promiseSlotOffset promiseOnFulfilledSlot, int32 rootedAfterHidden[3])
            Marshal.WriteInt32(ptr + promiseSlotOffset promiseOnRejectedSlot, int32 rootedAfterHidden[4])
            Marshal.WriteInt32(ptr + promiseSlotOffset promiseMarkerSlot, Js.Runtime.Promise.PromiseMarkerVal)
            if rootedAfterHidden[5] <> 0L then
                NetRuntime.setNamedPropertySafe livePromise "then" rootedAfterHidden[5]
            if rootedAfterHidden[6] <> 0L then
                NetRuntime.setNamedPropertySafe livePromise "finally" rootedAfterHidden[6]
            if rootedAfterHidden[7] <> 0L then
                NetRuntime.setNamedPropertySafe livePromise "catch" rootedAfterHidden[7]
            Js.Runtime.NetRuntime.readTemporaryRoots rootStart 1 |> fun xs -> xs[0]
        finally
            Js.Runtime.NetRuntime.popTemporaryRoots rootStart
    let appendPromiseChild parentBits childBits =
        let childrenBits = getPromiseField parentBits "children"
        if childrenBits = int64 jsUndefined || childrenBits = int64 jsNull || childrenBits = 0L then
            setPromiseField parentBits "children" childBits
        elif tryPromiseStatePtr childrenBits |> Option.isSome then
            setPromiseField parentBits "children" (arrayValue [| childrenBits; childBits |])
        else
            Compile.invokeMethodArrPushManaged jit childrenBits childBits |> ignore
    let createErrorValue errorName messageBits =
        let ctorBits = NetRuntime.getGlobalProperty errorName |> NetRuntime.normalizeForwardedHeapValue
        if ctorBits <> 0L && ctorBits <> int64 jsUndefined && JsValue.FromBits(int32 ctorBits).IsFunction then
            invokeMethod jit ctorBits (int64 jsUndefined) [| messageBits |]
        else
            messageBits
    let promiseHandledName = "__promiseHandled"
    let markPromiseHandled promiseBits =
        ignore (NetRuntime.setNamedPropertySafe promiseBits promiseHandledName (int64 jsTrue))
    let isPromiseHandled promiseBits =
        let handledBits = NetRuntime.getNamedProperty promiseBits promiseHandledName |> NetRuntime.normalizeForwardedHeapValue
        handledBits <> int64 jsUndefined && handledBits <> int64 jsNull && handledBits <> int64 jsFalse && handledBits <> 0L
    let scheduleUnhandledRejection promiseBits =
        let jobBits = defineMethodValue jit "Promise.unhandledRejectionJob" (fun _ _ ->
            if not (isPromiseHandled promiseBits) then
                let winBits = NetRuntime.getGlobalProperty "window" |> NetRuntime.normalizeForwardedHeapValue
                if winBits <> int64 jsUndefined && winBits <> int64 jsNull && winBits <> 0L then
                    let dispatchBits = NetRuntime.getNamedProperty winBits "dispatchEvent" |> NetRuntime.normalizeForwardedHeapValue
                    if JsValue.FromBits(int32 dispatchBits).IsFunction then
                        let evBits =
                            defineObjectRaw {
                                DebugName = Some "PromiseRejectionEvent"
                                Prototype = Some objectProto
                                SlotCapacity = Some 8
                                Properties = [
                                    { Name = "type"; Value = stringValue "unhandledrejection"; Flags = PropertyFlags.data }
                                    { Name = "reason"; Value = getPromiseField promiseBits "value"; Flags = PropertyFlags.data }
                                    { Name = "defaultPrevented"; Value = int64 jsFalse; Flags = PropertyFlags.data }
                                ]
                            }
                        let preventBits = defineMethodValueFromSource jit "(function() { this.defaultPrevented = true; })"
                        defineProperty evBits { Name = "preventDefault"; Value = preventBits; Flags = PropertyFlags.method_ }
                        NetRuntime.setGlobalProperty "__promiseUnhandledQueue" (arrayValue [| evBits |])
                        let dispatchJobBits =
                            defineMethodValueFromSource jit
                                "(function() { var q = globalThis.__promiseUnhandledQueue; globalThis.__promiseUnhandledQueue = []; if (!q) return; for (var i = 0; i < q.length; i = i + 1) { try { if (typeof window !== 'undefined' && window.dispatchEvent) window.dispatchEvent(q[i]); } catch (_err) {} } })"
                        enqueueMicrotaskDirect dispatchJobBits
            int64 jsUndefined)
        enqueueMicrotaskDirect jobBits
    let invokePromiseHandler handlerBits args =
        try
            let mapped = invokeMethod jit handlerBits (int64 jsUndefined) args
            let exnVal = Js.Runtime.Context.readCtx64 (int Js.Runtime.Context.ContextOffsets.ExceptionValue)
            if exnVal <> 0L then
                Js.Runtime.Context.writeCtx64 (int Js.Runtime.Context.ContextOffsets.ExceptionValue) 0L
                Error exnVal
            else
                Ok mapped
        with _ ->
            Error (int64 jsUndefined)
    let rec resolvePromise promiseBits valueBits =
        if promiseStateValue promiseBits <> 1 then
            promiseBits
        else
            match tryPromiseStatePtr valueBits with
            | Some _ ->
                let valueState = promiseStateValue valueBits
                if valueState = 0 then
                    fulfillPromise promiseBits (getPromiseField valueBits "value")
                elif valueState = 2 then
                    rejectPromise promiseBits (getPromiseField valueBits "value")
                else
                    setPromiseField promiseBits "onFulfilled" (int64 jsUndefined)
                    setPromiseField promiseBits "onRejected" (int64 jsUndefined)
                    appendPromiseChild valueBits promiseBits
                    promiseBits
            | None ->
                fulfillPromise promiseBits valueBits
    and fulfillPromise promiseBits valueBits =
        if promiseStateValue promiseBits <> 1 then promiseBits
        else
            setPromiseField promiseBits "state" (int64 (mkSmi 0))
            setPromiseField promiseBits "value" valueBits
            let contBits = getPromiseField promiseBits "continuation"
            if contBits <> 0L && contBits <> int64 jsUndefined && contBits <> int64 jsNull then
                setPromiseField promiseBits "continuation" 0L
                enqueueMicrotaskDirect contBits
            drainPromiseChildren promiseBits
            promiseBits
    and rejectPromise promiseBits reasonBits =
        if promiseStateValue promiseBits <> 1 then promiseBits
        else
            setPromiseField promiseBits "state" (int64 (mkSmi 2))
            setPromiseField promiseBits "value" reasonBits
            let contBits = getPromiseField promiseBits "continuation"
            if contBits <> 0L && contBits <> int64 jsUndefined && contBits <> int64 jsNull then
                setPromiseField promiseBits "continuation" 0L
                enqueueMicrotaskDirect contBits
            drainPromiseChildren promiseBits
            scheduleUnhandledRejection promiseBits
            promiseBits
    and drainPromiseChildren promiseBits =
        let state = promiseStateValue promiseBits
        let settledBits = getPromiseField promiseBits "value"
        let childrenBits = getPromiseField promiseBits "children"
        let processChild childBits =
            if childBits <> int64 jsUndefined && childBits <> int64 jsNull && childBits <> 0L then
                if state = 0 then
                    let onFulfilledBits = getPromiseField childBits "onFulfilled"
                    if JsValue.FromBits(int32 onFulfilledBits).IsFunction then
                        match invokePromiseHandler onFulfilledBits [| settledBits |] with
                        | Ok mapped -> resolvePromise childBits mapped |> ignore
                        | Error reason -> rejectPromise childBits reason |> ignore
                    else
                        resolvePromise childBits settledBits |> ignore
                elif state = 2 then
                    let onRejectedBits = getPromiseField childBits "onRejected"
                    if JsValue.FromBits(int32 onRejectedBits).IsFunction then
                        match invokePromiseHandler onRejectedBits [| settledBits |] with
                        | Ok mapped -> resolvePromise childBits mapped |> ignore
                        | Error reason -> rejectPromise childBits reason |> ignore
                    else
                        rejectPromise childBits settledBits |> ignore
        let enqueueChild childBits =
            if childBits <> int64 jsUndefined && childBits <> int64 jsNull && childBits <> 0L then
                let jobBits = defineMethodValue jit "Promise.childJob" (fun _ _ ->
                    processChild childBits
                    int64 jsUndefined)
                enqueueMicrotaskDirect jobBits
        if childrenBits <> int64 jsUndefined && childrenBits <> int64 jsNull && childrenBits <> 0L then
            if tryPromiseStatePtr childrenBits |> Option.isSome then
                enqueueChild childrenBits
            else
                let lengthBits = NetRuntime.getNamedProperty childrenBits "length" |> NetRuntime.normalizeForwardedHeapValue
                let lengthRaw = int32 lengthBits
                let length =
                    if Js.Value.Tagged.isSmi lengthRaw then Js.Value.Tagged.smiValue lengthRaw
                    elif JsValue.FromBits(lengthRaw).IsInt32 then JsValue.FromBits(lengthRaw).ToInt32()
                    else 0
                for i in 0 .. max 0 (length - 1) do
                    let childBits = NetRuntime.getNamedProperty childrenBits (string i) |> NetRuntime.normalizeForwardedHeapValue
                    enqueueChild childBits
            setPromiseField promiseBits "children" (int64 jsUndefined)
    let promiseCtor =
        defineMethodValue jit "Promise" (fun _thisBits args ->
            let promiseBits =
                createPromiseInstance "Promise.instance" (int64 (mkSmi 1)) (int64 jsUndefined) (int64 jsUndefined) (int64 jsUndefined)
            match args |> Array.tryHead with
            | Some executorBits when JsValue.FromBits(int32 executorBits).IsFunction ->
                let rootStart = Js.Runtime.NetRuntime.pushTemporaryRoots [| promiseBits |]
                try
                    let mutable livePromiseBits = promiseBits
                    let refreshPromiseRoot () =
                        livePromiseBits <- (Js.Runtime.NetRuntime.readTemporaryRoots rootStart 1).[0]
                    let resolveBits =
                        defineMethodValue jit "Promise.resolveCb" (fun _ cbArgs ->
                            let valueBits = if cbArgs.Length > 0 then cbArgs.[0] else int64 jsUndefined
                            resolvePromise livePromiseBits valueBits)
                    refreshPromiseRoot ()
                    let rejectBits =
                        defineMethodValue jit "Promise.rejectCb" (fun _ cbArgs ->
                            let reasonBits = if cbArgs.Length > 0 then cbArgs.[0] else int64 jsUndefined
                            rejectPromise livePromiseBits reasonBits)
                    refreshPromiseRoot ()
                    try
                        invokeMethod jit executorBits (int64 jsUndefined) [| resolveBits; rejectBits |] |> ignore
                    with _ ->
                        rejectPromise livePromiseBits (int64 jsUndefined) |> ignore
                    refreshPromiseRoot ()
                    livePromiseBits
                finally
                    Js.Runtime.NetRuntime.popTemporaryRoots rootStart
            | _ -> promiseBits)
    setPrototypeBits promiseCtor functionProto
    linkConstructorAndPrototype promiseCtor promiseProto
    let promiseResolveBits =
        defineMethodValue jit "Promise.resolve" (fun _ args ->
            let valueBits = if args.Length > 0 then args.[0] else int64 jsUndefined
            match tryPromiseStatePtr valueBits with
            | Some _ -> valueBits
            | None -> createPromiseInstance "Promise.resolve.instance" (int64 (mkSmi 0)) valueBits (int64 jsUndefined) (int64 jsUndefined))
    let promiseRejectBits =
        defineMethodValue jit "Promise.reject" (fun _ args ->
            let reasonBits = if args.Length > 0 then args.[0] else int64 jsUndefined
            createPromiseInstance "Promise.reject.instance" (int64 (mkSmi 2)) reasonBits (int64 jsUndefined) (int64 jsUndefined))
    let promiseAllBits =
        defineMethodValue jit "Promise.all" (fun _ args ->
            let valuesBits = if args.Length > 0 then args.[0] else arrayValue [||]
            let resultBits = createPromiseInstance "Promise.all.instance" (int64 (mkSmi 1)) (int64 jsUndefined) (int64 jsUndefined) (int64 jsUndefined)
            let lengthBits = NetRuntime.getNamedProperty valuesBits "length" |> NetRuntime.normalizeForwardedHeapValue
            let lengthRaw = int32 lengthBits
            let length =
                if Js.Value.Tagged.isSmi lengthRaw then Js.Value.Tagged.smiValue lengthRaw
                elif JsValue.FromBits(lengthRaw).IsInt32 then JsValue.FromBits(lengthRaw).ToInt32()
                else 0
            let resultsBits = arrayValue [| for _ in 0 .. max 0 (length - 1) -> int64 jsUndefined |]
            let mutable remaining = length
            if remaining = 0 then
                resolvePromise resultBits resultsBits |> ignore
            else
                for i in 0 .. max 0 (length - 1) do
                    let itemBits = NetRuntime.getNamedProperty valuesBits (string i) |> NetRuntime.normalizeForwardedHeapValue
                    let fulfillBits =
                        defineMethodValue jit "Promise.all.fulfill" (fun _ cbArgs ->
                            let valueBits = if cbArgs.Length > 0 then cbArgs.[0] else int64 jsUndefined
                            ignore (NetRuntime.setNamedPropertySafe resultsBits (string i) valueBits)
                            remaining <- remaining - 1
                            if remaining <= 0 then resolvePromise resultBits resultsBits |> ignore
                            int64 jsUndefined)
                    let rejectBits =
                        defineMethodValue jit "Promise.all.reject" (fun _ cbArgs ->
                            let reasonBits = if cbArgs.Length > 0 then cbArgs.[0] else int64 jsUndefined
                            rejectPromise resultBits reasonBits |> ignore
                            int64 jsUndefined)
                    match tryPromiseStatePtr itemBits with
                    | Some _ ->
                        let thenBits = NetRuntime.getNamedProperty itemBits "then"
                        invokeMethod jit thenBits itemBits [| fulfillBits; rejectBits |] |> ignore
                    | None ->
                        ignore (NetRuntime.setNamedPropertySafe resultsBits (string i) itemBits)
                        remaining <- remaining - 1
                if remaining <= 0 then resolvePromise resultBits resultsBits |> ignore
            resultBits)
    let promiseRaceBits =
        defineMethodValue jit "Promise.race" (fun _ args ->
            let valuesBits = if args.Length > 0 then args.[0] else arrayValue [||]
            let resultBits = createPromiseInstance "Promise.race.instance" (int64 (mkSmi 1)) (int64 jsUndefined) (int64 jsUndefined) (int64 jsUndefined)
            let lengthBits = NetRuntime.getNamedProperty valuesBits "length" |> NetRuntime.normalizeForwardedHeapValue
            let lengthRaw = int32 lengthBits
            let length =
                if Js.Value.Tagged.isSmi lengthRaw then Js.Value.Tagged.smiValue lengthRaw
                elif JsValue.FromBits(lengthRaw).IsInt32 then JsValue.FromBits(lengthRaw).ToInt32()
                else 0
            for i in 0 .. max 0 (length - 1) do
                let itemBits = NetRuntime.getNamedProperty valuesBits (string i) |> NetRuntime.normalizeForwardedHeapValue
                match tryPromiseStatePtr itemBits with
                | Some _ ->
                    let resolveBits =
                        defineMethodValue jit "Promise.race.resolve" (fun _ cbArgs ->
                            let valueBits = if cbArgs.Length > 0 then cbArgs.[0] else int64 jsUndefined
                            resolvePromise resultBits valueBits)
                    let rejectBits =
                        defineMethodValue jit "Promise.race.reject" (fun _ cbArgs ->
                            let reasonBits = if cbArgs.Length > 0 then cbArgs.[0] else int64 jsUndefined
                            rejectPromise resultBits reasonBits)
                    let thenBits = NetRuntime.getNamedProperty itemBits "then"
                    invokeMethod jit thenBits itemBits [| resolveBits; rejectBits |] |> ignore
                | None ->
                    resolvePromise resultBits itemBits |> ignore
            resultBits)
    let promiseAllSettledBits =
        defineMethodValue jit "Promise.allSettled" (fun _ args ->
            let valuesBits = if args.Length > 0 then args.[0] else arrayValue [||]
            let resultBits = createPromiseInstance "Promise.allSettled.instance" (int64 (mkSmi 1)) (int64 jsUndefined) (int64 jsUndefined) (int64 jsUndefined)
            let lengthBits = NetRuntime.getNamedProperty valuesBits "length" |> NetRuntime.normalizeForwardedHeapValue
            let lengthRaw = int32 lengthBits
            let length =
                if Js.Value.Tagged.isSmi lengthRaw then Js.Value.Tagged.smiValue lengthRaw
                elif JsValue.FromBits(lengthRaw).IsInt32 then JsValue.FromBits(lengthRaw).ToInt32()
                else 0
            let resultsBits = arrayValue [| for _ in 0 .. max 0 (length - 1) -> int64 jsUndefined |]
            let mutable remaining = length
            let makeSettled statusName valueName valueBits =
                defineObjectRaw {
                    DebugName = Some "Promise.allSettled.result"
                    Prototype = Some objectProto
                    SlotCapacity = Some 4
                    Properties = [
                        { Name = "status"; Value = int64 (allocStringValue statusName).Bits; Flags = PropertyFlags.data }
                        { Name = valueName; Value = valueBits; Flags = PropertyFlags.data }
                    ]
                }
            if remaining = 0 then
                resolvePromise resultBits resultsBits |> ignore
            else
                for i in 0 .. max 0 (length - 1) do
                    let itemBits = NetRuntime.getNamedProperty valuesBits (string i) |> NetRuntime.normalizeForwardedHeapValue
                    let finish settledBits =
                        ignore (NetRuntime.setNamedPropertySafe resultsBits (string i) settledBits)
                        remaining <- remaining - 1
                        if remaining <= 0 then resolvePromise resultBits resultsBits |> ignore
                    match tryPromiseStatePtr itemBits with
                    | Some _ ->
                        let fulfillBits =
                            defineMethodValue jit "Promise.allSettled.fulfill" (fun _ cbArgs ->
                                let valueBits = if cbArgs.Length > 0 then cbArgs.[0] else int64 jsUndefined
                                finish (makeSettled "fulfilled" "value" valueBits)
                                int64 jsUndefined)
                        let rejectBits =
                            defineMethodValue jit "Promise.allSettled.reject" (fun _ cbArgs ->
                                let reasonBits = if cbArgs.Length > 0 then cbArgs.[0] else int64 jsUndefined
                                finish (makeSettled "rejected" "reason" reasonBits)
                                int64 jsUndefined)
                        let thenBits = NetRuntime.getNamedProperty itemBits "then"
                        invokeMethod jit thenBits itemBits [| fulfillBits; rejectBits |] |> ignore
                    | None ->
                        finish (makeSettled "fulfilled" "value" itemBits)
                if remaining <= 0 then resolvePromise resultBits resultsBits |> ignore
            resultBits)
    let promiseAnyBits =
        defineMethodValue jit "Promise.any" (fun _ args ->
            let valuesBits = if args.Length > 0 then args.[0] else arrayValue [||]
            let resultBits = createPromiseInstance "Promise.any.instance" (int64 (mkSmi 1)) (int64 jsUndefined) (int64 jsUndefined) (int64 jsUndefined)
            let lengthBits = NetRuntime.getNamedProperty valuesBits "length" |> NetRuntime.normalizeForwardedHeapValue
            let lengthRaw = int32 lengthBits
            let length =
                if Js.Value.Tagged.isSmi lengthRaw then Js.Value.Tagged.smiValue lengthRaw
                elif JsValue.FromBits(lengthRaw).IsInt32 then JsValue.FromBits(lengthRaw).ToInt32()
                else 0
            let mutable rejectedCount = 0
            let failIfDone () =
                if rejectedCount >= length then
                    let msgBits = int64 (allocStringValue "All promises were rejected").Bits
                    rejectPromise resultBits (createErrorValue "TypeError" msgBits) |> ignore
            if length = 0 then failIfDone ()
            else
                for i in 0 .. max 0 (length - 1) do
                    let itemBits = NetRuntime.getNamedProperty valuesBits (string i) |> NetRuntime.normalizeForwardedHeapValue
                    match tryPromiseStatePtr itemBits with
                    | Some _ ->
                        let fulfillBits =
                            defineMethodValue jit "Promise.any.fulfill" (fun _ cbArgs ->
                                let valueBits = if cbArgs.Length > 0 then cbArgs.[0] else int64 jsUndefined
                                resolvePromise resultBits valueBits)
                        let rejectBits =
                            defineMethodValue jit "Promise.any.reject" (fun _ _ ->
                                rejectedCount <- rejectedCount + 1
                                failIfDone ()
                                int64 jsUndefined)
                        let thenBits = NetRuntime.getNamedProperty itemBits "then"
                        invokeMethod jit thenBits itemBits [| fulfillBits; rejectBits |] |> ignore
                    | None ->
                        resolvePromise resultBits itemBits |> ignore
            resultBits)
    promiseThenMethodBits <- defineMethodProperty jit promiseProto "then" PropertyFlags.method_ (fun selfBits args ->
        let onFulfilledBits = if args.Length > 0 then args.[0] else int64 jsUndefined
        let onRejectedBits = if args.Length > 1 then args.[1] else int64 jsUndefined
        if JsValue.FromBits(int32 onRejectedBits).IsFunction then
            markPromiseHandled selfBits
        let childBits = createPromiseInstance "Promise.then.child" (int64 (mkSmi 1)) (int64 jsUndefined) onFulfilledBits onRejectedBits
        let state = promiseStateValue selfBits
        if state = 0 then
            let jobBits =
                defineMethodValue jit "Promise.then.fulfilledJob" (fun _ _ ->
                    let valueBits = getPromiseField selfBits "value"
                    if JsValue.FromBits(int32 onFulfilledBits).IsFunction then
                        match invokePromiseHandler onFulfilledBits [| valueBits |] with
                        | Ok mapped -> resolvePromise childBits mapped
                        | Error reason -> rejectPromise childBits reason
                    else
                        resolvePromise childBits valueBits)
            queuePromiseJob jobBits
        elif state = 2 then
            let jobBits =
                defineMethodValue jit "Promise.then.rejectedJob" (fun _ _ ->
                    let reasonBits = getPromiseField selfBits "value"
                    if JsValue.FromBits(int32 onRejectedBits).IsFunction then
                        match invokePromiseHandler onRejectedBits [| reasonBits |] with
                        | Ok mapped -> resolvePromise childBits mapped
                        | Error reason -> rejectPromise childBits reason
                    else
                        rejectPromise childBits reasonBits)
            queuePromiseJob jobBits
        else
            appendPromiseChild selfBits childBits
        childBits)
    promiseFinallyMethodBits <- defineMethodProperty jit promiseProto "finally" PropertyFlags.method_ (fun selfBits args ->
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
                invokeMethod jit promiseRejectBits promiseCtor [| reasonBits |])
        let thenBits = NetRuntime.getNamedProperty selfBits "then"
        invokeMethod jit thenBits selfBits [| fulfilledBits; rejectedBits |])
    promiseCatchMethodBits <- defineMethodProperty jit promiseProto "catch" PropertyFlags.method_ (fun selfBits args ->
        let onRejectedBits = if args.Length > 0 then args.[0] else int64 jsUndefined
        let thenBits = NetRuntime.getNamedProperty selfBits "then"
        invokeMethod jit thenBits selfBits [| int64 jsUndefined; onRejectedBits |])
    defineProperty promiseCtor { Name = "resolve"; Value = promiseResolveBits; Flags = PropertyFlags.method_ }
    defineProperty promiseCtor { Name = "reject"; Value = promiseRejectBits; Flags = PropertyFlags.method_ }
    defineProperty promiseCtor { Name = "all"; Value = promiseAllBits; Flags = PropertyFlags.method_ }
    defineProperty promiseCtor { Name = "race"; Value = promiseRaceBits; Flags = PropertyFlags.method_ }
    defineProperty promiseCtor { Name = "allSettled"; Value = promiseAllSettledBits; Flags = PropertyFlags.method_ }
    defineProperty promiseCtor { Name = "any"; Value = promiseAnyBits; Flags = PropertyFlags.method_ }
    publishGlobal "Promise" promiseCtor
    if dbg then
        let promiseResolveProp = NetRuntime.getNamedProperty promiseCtor "resolve" |> NetRuntime.normalizeForwardedHeapValue
        let promiseProtoProp = NetRuntime.getNamedProperty promiseCtor "prototype" |> NetRuntime.normalizeForwardedHeapValue
        let promiseGlobal = NetRuntime.getGlobalProperty "Promise" |> NetRuntime.normalizeForwardedHeapValue
        eprintfn "[objectdef-bootstrap] after-promise ctor=0x%X proto=0x%X resolve=0x%X global=0x%X"
            promiseCtor promiseProtoProp promiseResolveProp promiseGlobal

    let errorProto =
        definePrototypeRaw {
            DebugName = Some "Error.prototype"
            Prototype = Some objectProto
            SlotCapacity = Some 8
            Properties = []
        }
    if dbg then eprintfn "[objectdef-bootstrap] errors after-error-proto"
    let errorToStringBits =
        defineMethodProperty jit errorProto "toString" PropertyFlags.method_ (fun selfBits _ ->
            let nameBits = NetRuntime.getNamedProperty selfBits "name"
            let msgBits = NetRuntime.getNamedProperty selfBits "message"
            let nameText =
                if nameBits = int64 jsUndefined then "Error"
                else Js.Runtime.NetRuntime.valueToString (JsValue.FromBits(int32 nameBits))
            let msgText =
                if msgBits = int64 jsUndefined then ""
                else Js.Runtime.NetRuntime.valueToString (JsValue.FromBits(int32 msgBits))
            let rendered =
                if nameText = "" then msgText
                elif msgText = "" then nameText
                else nameText + ": " + msgText
            int64 (allocStringValue rendered).Bits)
    ignore errorToStringBits
    if dbg then eprintfn "[objectdef-bootstrap] errors after-error-tostring"

    let createErrorCtor (name: string) (protoBits: int64) =
        defineMethodValue jit name (fun _ args ->
            let msgBits =
                if args.Length > 0 && args.[0] <> int64 jsUndefined then args.[0]
                else stringValue ""
            defineObjectRaw {
                DebugName = Some (name + ".instance")
                Prototype = Some protoBits
                SlotCapacity = Some 8
                Properties = [
                    { Name = "name"; Value = int64 (allocStringValue name).Bits; Flags = PropertyFlags.data }
                    { Name = "message"; Value = msgBits; Flags = PropertyFlags.data }
                    { Name = "stack"; Value = int64 (allocStringValue "").Bits; Flags = PropertyFlags.data }
                ]
            })

    let errorCtor = createErrorCtor "Error" errorProto
    setPrototypeBits errorCtor functionProto
    linkConstructorAndPrototype errorCtor errorProto
    publishGlobal "Error" errorCtor
    if dbg then eprintfn "[objectdef-bootstrap] errors after-error-ctor"

    let publishDerivedError (name: string) =
        let protoBits =
            definePrototypeRaw {
                DebugName = Some (name + ".prototype")
                Prototype = Some errorProto
                SlotCapacity = Some 8
                Properties = []
            }
        let ctorBits = createErrorCtor name protoBits
        setPrototypeBits ctorBits functionProto
        linkConstructorAndPrototype ctorBits protoBits
        publishGlobal name ctorBits
        if dbg then eprintfn "[objectdef-bootstrap] errors published-%s" name

    publishDerivedError "TypeError"
    publishDerivedError "RangeError"
    publishDerivedError "SyntaxError"
    publishDerivedError "ReferenceError"
    publishDerivedError "URIError"
    publishDerivedError "EvalError"
    if dbg then eprintfn "[objectdef-bootstrap] errors after-derived"
    for name in [ "Error"; "TypeError"; "RangeError"; "SyntaxError"; "ReferenceError"; "URIError"; "EvalError" ] do
        let bits = NetRuntime.getGlobalProperty name
        if bits <> 0L && bits <> int64 jsUndefined then
            publishGlobal name bits
    for name in [ "Error"; "TypeError"; "RangeError"; "SyntaxError"; "ReferenceError"; "URIError"; "EvalError" ] do
        let bits = resolvePrototypeTarget (GlobalBinding name)
        if bits <> 0L then setPrototypeBits bits functionProto
    if dbg then eprintfn "[objectdef-bootstrap] after-errors"

    let iteratorResultObject (valueBits: int64) (doneBits: int64) =
        let bits =
            defineObjectRaw {
            DebugName = Some "IteratorResult"
            Prototype = Some objectProto
            SlotCapacity = Some 4
            Properties =
                [ { Name = "value"; Value = valueBits; Flags = PropertyFlags.data }
                  { Name = "done"; Value = doneBits; Flags = PropertyFlags.data } ]
            }
        if System.Environment.GetEnvironmentVariable("JS_TRACE_ARRAY_ITERATOR_RESULT") = "1" then
            let ptr = objectPtrFromVal bits |> resolveForwardedPtr
            let header = Marshal.ReadInt32(ptr)
            let shape = Marshal.ReadInt32(ptr + 4n)
            let valueRead = Js.Runtime.NetRuntime.getNamedProperty bits "value"
            let doneRead = Js.Runtime.NetRuntime.getNamedProperty bits "done"
            eprintfn "[iter-result] bits=0x%X header=0x%X shape=0x%X valueIn=0x%X doneIn=0x%X valueRead=0x%X doneRead=0x%X"
                bits header shape valueBits doneBits valueRead doneRead
        bits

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

    let iteratorIdentityMethodBits =
        defineMethodValue jit "iterator.@@1" (fun thisBits _ ->
            Js.Runtime.NetRuntime.normalizeForwardedHeapValue thisBits)

    let defineSetIteratorMethod (targetBits: int64) (name: string) (project: int64 -> int64) =
        defineMethodProperty jit targetBits name PropertyFlags.method_ (fun thisBits _ ->
            let sourceBits = Js.Runtime.NetRuntime.normalizeForwardedHeapValue thisBits
            let mutable idx = 0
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
            defineProperty iterBits { Name = "next"; Value = nextBits; Flags = PropertyFlags.method_ }
            defineProperty iterBits { Name = "@@1"; Value = iteratorIdentityMethodBits; Flags = PropertyFlags.method_ }
            iterBits)

    let defineMapIteratorMethod (targetBits: int64) (name: string) (project: int64 -> int64 -> int64) =
        defineMethodProperty jit targetBits name PropertyFlags.method_ (fun thisBits _ ->
            let sourceBits = Js.Runtime.NetRuntime.normalizeForwardedHeapValue thisBits
            let mutable idx = 0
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
            defineProperty iterBits { Name = "next"; Value = nextBits; Flags = PropertyFlags.method_ }
            defineProperty iterBits { Name = "@@1"; Value = iteratorIdentityMethodBits; Flags = PropertyFlags.method_ }
            iterBits)

    let arrayIteratorProto =
        defineObjectRaw {
            DebugName = Some "Array.Iterator.prototype"
            Prototype = Some objectProto
            SlotCapacity = Some 4
            Properties = []
        }

    let generatorIteratorProto =
        defineObjectRaw {
            DebugName = Some "Generator.Iterator.prototype"
            Prototype = Some objectProto
            SlotCapacity = Some 4
            Properties = []
        }

    let generatorIteratorNextBits =
        defineMethodValue jit "Generator.iterator.next" (fun thisBits args ->
            let iterBits = Js.Runtime.NetRuntime.normalizeForwardedHeapValue thisBits
            if System.Environment.GetEnvironmentVariable("JS_TRACE_GEN_ITER") = "1" then
                eprintfn "[gen-next] this=0x%X" iterBits
            let genStateBits =
                Js.Runtime.NetRuntime.tryGetHiddenSlot iterBits Js.Runtime.NetRuntime.HiddenSlot.GeneratorState
                |> Js.Runtime.NetRuntime.normalizeForwardedHeapValue
            let bodyBits =
                Js.Runtime.NetRuntime.tryGetHiddenSlot iterBits Js.Runtime.NetRuntime.HiddenSlot.GeneratorBody
                |> Js.Runtime.NetRuntime.normalizeForwardedHeapValue
            let genThisBits =
                Js.Runtime.NetRuntime.tryGetHiddenSlot iterBits Js.Runtime.NetRuntime.HiddenSlot.GeneratorThis
                |> Js.Runtime.NetRuntime.normalizeForwardedHeapValue
            if System.Environment.GetEnvironmentVariable("JS_TRACE_GEN_ITER") = "1" then
                eprintfn "[gen-next] state=0x%X body=0x%X thisArg=0x%X" genStateBits bodyBits genThisBits
            let nextInputBits =
                if args.Length > 0 then args[0] else int64 jsUndefined
            let genPtr = objectPtrFromVal genStateBits |> resolveForwardedHeapPtr
            let statusBits = int64 (Marshal.ReadInt32(genPtr + 8n))
            if System.Environment.GetEnvironmentVariable("JS_TRACE_GEN_ITER") = "1" then
                eprintfn "[gen-next] status=0x%X cont=0x%X" statusBits (int64 (Marshal.ReadInt32(genPtr + 12n)))
            if statusBits <> int64 (mkSmi 0) then
                iteratorResultObject (int64 jsUndefined) (int64 jsTrue)
            else
                let contBits =
                    int64 (Marshal.ReadInt32(genPtr + 12n))
                    |> Js.Runtime.NetRuntime.normalizeForwardedHeapValue
                if contBits <> 0L then
                    Marshal.WriteInt32(genPtr + 8n, mkSmi 1)
                    Marshal.WriteInt32(genPtr + 12n, 0)
                    let resultBits =
                        Compile.invokeClosureCallManaged1 jit contBits (int64 jsUndefined) nextInputBits
                        |> Js.Runtime.NetRuntime.normalizeForwardedHeapValue
                    if System.Environment.GetEnvironmentVariable("JS_TRACE_GEN_ITER") = "1" then
                        eprintfn "[gen-next] resume result=0x%X" resultBits
                    let liveGenPtr = objectPtrFromVal genStateBits |> resolveForwardedHeapPtr
                    let doneBits =
                        if int64 (Marshal.ReadInt32(liveGenPtr + 8n)) = int64 (mkSmi 0) then int64 jsFalse else int64 jsTrue
                    iteratorResultObject resultBits doneBits
                else
                    Marshal.WriteInt32(genPtr + 8n, mkSmi 1)
                    let resultBits =
                        Compile.invokeClosureCallManaged2 jit bodyBits genThisBits (int64 jsUndefined) genStateBits
                        |> Js.Runtime.NetRuntime.normalizeForwardedHeapValue
                    if System.Environment.GetEnvironmentVariable("JS_TRACE_GEN_ITER") = "1" then
                        eprintfn "[gen-next] first result=0x%X" resultBits
                    let liveGenPtr = objectPtrFromVal genStateBits |> resolveForwardedHeapPtr
                    let doneBits =
                        if int64 (Marshal.ReadInt32(liveGenPtr + 8n)) = int64 (mkSmi 0) then int64 jsFalse else int64 jsTrue
                    iteratorResultObject resultBits doneBits)

    let generatorIteratorReturnBits =
        defineMethodValue jit "Generator.iterator.return" (fun thisBits args ->
            let iterBits = Js.Runtime.NetRuntime.normalizeForwardedHeapValue thisBits
            let genStateBits =
                Js.Runtime.NetRuntime.tryGetHiddenSlot iterBits Js.Runtime.NetRuntime.HiddenSlot.GeneratorState
                |> Js.Runtime.NetRuntime.normalizeForwardedHeapValue
            let retValBits =
                if args.Length > 0 then args[0] else int64 jsUndefined
            let genPtr = objectPtrFromVal genStateBits |> resolveForwardedHeapPtr
            Marshal.WriteInt32(genPtr + 8n, mkSmi 1)
            Marshal.WriteInt32(genPtr + 12n, 0)
            iteratorResultObject retValBits (int64 jsTrue))

    let generatorIteratorThrowBits =
        defineMethodValue jit "Generator.iterator.throw" (fun thisBits args ->
            let iterBits = Js.Runtime.NetRuntime.normalizeForwardedHeapValue thisBits
            let genStateBits =
                Js.Runtime.NetRuntime.tryGetHiddenSlot iterBits Js.Runtime.NetRuntime.HiddenSlot.GeneratorState
                |> Js.Runtime.NetRuntime.normalizeForwardedHeapValue
            let throwValBits =
                if args.Length > 0 then args[0] else int64 jsUndefined
            let genPtr = objectPtrFromVal genStateBits |> resolveForwardedHeapPtr
            let statusBits = int64 (Marshal.ReadInt32(genPtr + 8n))
            if statusBits <> int64 (mkSmi 0) then
                iteratorResultObject (int64 jsUndefined) (int64 jsTrue)
            else
                let contBits =
                    int64 (Marshal.ReadInt32(genPtr + 12n))
                    |> Js.Runtime.NetRuntime.normalizeForwardedHeapValue
                if contBits <> 0L then
                    Marshal.WriteInt32(genPtr + 16n, int32 throwValBits)
                    Marshal.WriteInt32(genPtr + 8n, mkSmi 1)
                    Marshal.WriteInt32(genPtr + 12n, 0)
                    let resultBits =
                        Compile.invokeClosureCallManaged0 jit contBits (int64 jsUndefined)
                        |> Js.Runtime.NetRuntime.normalizeForwardedHeapValue
                    let liveGenPtr = objectPtrFromVal genStateBits |> resolveForwardedHeapPtr
                    let doneBits =
                        if int64 (Marshal.ReadInt32(liveGenPtr + 8n)) = int64 (mkSmi 0) then int64 jsFalse else int64 jsTrue
                    iteratorResultObject resultBits doneBits
                else
                    Marshal.WriteInt32(genPtr + 8n, mkSmi 1)
                    Marshal.WriteInt32(genPtr + 12n, 0)
                    iteratorResultObject (int64 jsUndefined) (int64 jsTrue))

    defineProperty generatorIteratorProto { Name = "next"; Value = generatorIteratorNextBits; Flags = PropertyFlags.method_ }
    defineProperty generatorIteratorProto { Name = "return"; Value = generatorIteratorReturnBits; Flags = PropertyFlags.method_ }
    defineProperty generatorIteratorProto { Name = "throw"; Value = generatorIteratorThrowBits; Flags = PropertyFlags.method_ }
    defineProperty generatorIteratorProto { Name = "@@1"; Value = iteratorIdentityMethodBits; Flags = PropertyFlags.method_ }

    createGeneratorIteratorObjectImpl <-
        Some (fun genStateBits bodyBits thisArgBits ->
            let iterBits =
                defineObjectRaw {
                    DebugName = Some "Generator.Iterator"
                    Prototype = Some generatorIteratorProto
                    SlotCapacity = Some 4
                    Properties = []
                }
            if System.Environment.GetEnvironmentVariable("JS_TRACE_GEN_ITER") = "1" then
                eprintfn "[gen-create] iter=0x%X state=0x%X body=0x%X thisArg=0x%X"
                    iterBits genStateBits bodyBits thisArgBits
            Js.Runtime.NetRuntime.setHiddenSlot iterBits Js.Runtime.NetRuntime.HiddenSlot.GeneratorState genStateBits
            Js.Runtime.NetRuntime.setHiddenSlot iterBits Js.Runtime.NetRuntime.HiddenSlot.GeneratorBody bodyBits
            Js.Runtime.NetRuntime.setHiddenSlot iterBits Js.Runtime.NetRuntime.HiddenSlot.GeneratorThis thisArgBits
            iterBits)
    Compile.createGeneratorIteratorObjectRef <- createGeneratorIteratorObjectImpl
    Compile.definePropertyDirectRef <- Some applyDefinePropertyDirect

    let arrayIteratorNextBits =
        defineMethodValue jit "Array.iterator.next" (fun thisBits _ ->
            let iterBits = Js.Runtime.NetRuntime.normalizeForwardedHeapValue thisBits
            let sourceBits =
                Js.Runtime.NetRuntime.tryGetHiddenSlot iterBits Js.Runtime.NetRuntime.HiddenSlot.IteratorSource
                |> Js.Runtime.NetRuntime.normalizeForwardedHeapValue
            let idxBits =
                Js.Runtime.NetRuntime.tryGetHiddenSlot iterBits Js.Runtime.NetRuntime.HiddenSlot.IteratorIndex
                |> Js.Runtime.NetRuntime.normalizeForwardedHeapValue
            let idxRaw = int32 idxBits
            let idx =
                if Js.Value.Tagged.isSmi idxRaw then idxRaw >>> 3 else 0
            let len = arrayLengthBits sourceBits
            if System.Environment.GetEnvironmentVariable("JS_TRACE_ARRAY_ITERATOR_RESULT") = "1" then
                eprintfn "[iter-next] iter=0x%X source=0x%X idxBits=0x%X idx=%d len=%d"
                    iterBits sourceBits idxBits idx len
            let resultRoots =
                if idx < len then
                    let valueBits =
                        Js.Runtime.Builtins.arr_get sourceBits (int64 (mkSmi idx))
                        |> Js.Runtime.NetRuntime.normalizeForwardedHeapValue
                    [| iterBits; sourceBits; valueBits |]
                else
                    [| iterBits; sourceBits |]
            let rootStart = Js.Runtime.NetRuntime.pushTemporaryRoots resultRoots
            try
                let rooted = Js.Runtime.NetRuntime.readTemporaryRoots rootStart resultRoots.Length
                let liveIterBits = rooted[0]
                let _liveSourceBits = rooted[1]
                if idx < len then
                    let liveValueBits = rooted[2]
                    if System.Environment.GetEnvironmentVariable("JS_TRACE_ARRAY_ITERATOR_RESULT") = "1" then
                        eprintfn "[iter-next-live] iter=0x%X value=0x%X nextIdx=0x%X"
                            liveIterBits liveValueBits (int64 (mkSmi (idx + 1)))
                    Js.Runtime.NetRuntime.setHiddenSlot liveIterBits Js.Runtime.NetRuntime.HiddenSlot.IteratorIndex (int64 (mkSmi (idx + 1)))
                    iteratorResultObject liveValueBits (int64 jsFalse)
                else
                    iteratorResultObject (int64 jsUndefined) (int64 jsTrue)
            finally
                Js.Runtime.NetRuntime.popTemporaryRoots rootStart)

    defineProperty arrayIteratorProto { Name = "next"; Value = arrayIteratorNextBits; Flags = PropertyFlags.method_ }
    defineProperty arrayIteratorProto { Name = "@@1"; Value = iteratorIdentityMethodBits; Flags = PropertyFlags.method_ }

    let defineArrayValueIteratorMethod (targetBits: int64) (name: string) =
        defineMethodProperty jit targetBits name PropertyFlags.method_ (fun thisBits _ ->
            let sourceBits = Js.Runtime.NetRuntime.normalizeForwardedHeapValue thisBits
            let iterBits =
                defineObjectRaw {
                    DebugName = Some (sprintf "Array.%s.Iterator" name)
                    Prototype = Some arrayIteratorProto
                    SlotCapacity = Some 4
                    Properties =
                        [ { Name = "next"; Value = arrayIteratorNextBits; Flags = PropertyFlags.method_ } ]
                }
            Js.Runtime.NetRuntime.setHiddenSlot iterBits Js.Runtime.NetRuntime.HiddenSlot.IteratorSource sourceBits
            Js.Runtime.NetRuntime.setHiddenSlot iterBits Js.Runtime.NetRuntime.HiddenSlot.IteratorIndex (int64 (mkSmi 0))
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
                let addEntry entryBits =
                    let entryBits = Js.Runtime.NetRuntime.normalizeForwardedHeapValue entryBits
                    if JsValue.FromBits(int32 entryBits).IsArray then
                        let keyBits = arrayIndexBits entryBits 0 |> Js.Runtime.NetRuntime.normalizeForwardedHeapValue
                        let valueBits = arrayIndexBits entryBits 1 |> Js.Runtime.NetRuntime.normalizeForwardedHeapValue
                        ignore (arrayPushValue keysBits keyBits)
                        ignore (arrayPushValue valsBits valueBits)
                if initVal.IsArray then
                    let len = arrayLengthBits initBits
                    for i = 0 to len - 1 do
                        addEntry (arrayIndexBits initBits i)
                    defineProperty target { Name = "size"; Value = int64 (mkSmi (arrayLengthBits keysBits)); Flags = PropertyFlags.data }
                elif initVal.IsObject || initVal.IsFunction then
                    let iteratorSourceBits =
                        Js.Runtime.NetRuntime.tryGetHiddenSlot initBits Js.Runtime.NetRuntime.HiddenSlot.IteratorSource
                        |> Js.Runtime.NetRuntime.normalizeForwardedHeapValue
                    if iteratorSourceBits <> int64 jsUndefined && iteratorSourceBits <> int64 jsNull && iteratorSourceBits <> 0L then
                        let idxBits =
                            Js.Runtime.NetRuntime.tryGetHiddenSlot initBits Js.Runtime.NetRuntime.HiddenSlot.IteratorIndex
                            |> Js.Runtime.NetRuntime.normalizeForwardedHeapValue
                        let idxRaw = int32 idxBits
                        let startIdx = if Js.Value.Tagged.isSmi idxRaw then idxRaw >>> 3 else 0
                        let len = arrayLengthBits iteratorSourceBits
                        for i = startIdx to len - 1 do
                            addEntry (arrayIndexBits iteratorSourceBits i)
                        Js.Runtime.NetRuntime.setHiddenSlot initBits Js.Runtime.NetRuntime.HiddenSlot.IteratorIndex (int64 (mkSmi len))
                    else
                        let nextFnBits = Js.Runtime.NetRuntime.getNamedProperty initBits "next" |> Js.Runtime.NetRuntime.normalizeForwardedHeapValue
                        if JsValue.FromBits(int32 nextFnBits).IsFunction then
                            let noArgs = arrayValue [||]
                            let mutable doneIter = false
                            while not doneIter do
                                let stepBits = Js.Compile.Compile.invokeFnApplyManaged jit nextFnBits initBits noArgs |> Js.Runtime.NetRuntime.normalizeForwardedHeapValue
                                let doneBits = Js.Runtime.NetRuntime.getNamedProperty stepBits "done" |> Js.Runtime.NetRuntime.normalizeForwardedHeapValue
                                if doneBits <> int64 jsFalse && doneBits <> int64 jsUndefined && doneBits <> 0L then
                                    doneIter <- true
                                else
                                    addEntry (Js.Runtime.NetRuntime.getNamedProperty stepBits "value")
                    defineProperty target { Name = "size"; Value = int64 (mkSmi (arrayLengthBits keysBits)); Flags = PropertyFlags.data }
            target)
    mapCtorBits <- mapCtor
    publishGlobal "Map" mapCtor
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
                        let itemCount = arrayLengthBits itemsBits
                        let mutable found = false
                        let mutable j = 0
                        while j < itemCount && not found do
                            if sameValueZeroBits (arrayIndexBits itemsBits j) valueBits then found <- true
                            j <- j + 1
                        if not found then
                            ignore (arrayPushValue itemsBits valueBits)
                    defineProperty target { Name = "size"; Value = int64 (mkSmi (arrayLengthBits itemsBits)); Flags = PropertyFlags.data }
            target)
    setCtorBits <- setCtor
    publishGlobal "Set" setCtor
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
    publishGlobal "weakMapSetMethod" weakMapSetBits
    publishGlobal "weakMapGetMethod" weakMapGetBits
    publishGlobal "weakMapHasMethod" weakMapHasBits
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
        if baselineV4Enabled () then
            let ctorBits =
                defineMethodValue jit "Proxy" (fun _thisBits args ->
                    if args.Length > 0 then args[0] |> Js.Runtime.NetRuntime.normalizeForwardedHeapValue
                    else int64 jsUndefined)
            let protoBits =
                defineObjectRaw {
                    DebugName = Some "Proxy.prototype.threaded-placeholder"
                    Prototype = Some objectProto
                    SlotCapacity = Some 8
                    Properties = []
                }
            linkConstructorAndPrototype ctorBits protoBits
            ctorBits
        else
            defineConstructorValueFromSource jit """((function() { var Proxy = function(target, handler) { if (target === undefined || target === null) throw new TypeError('Cannot create proxy with a non-object as target'); if (handler === undefined || handler === null) throw new TypeError('Cannot create proxy with a non-object as handler'); var getTrap = typeof handler.get === 'function' ? handler.get : function(t, p) { return t[p]; }; var setTrap = typeof handler.set === 'function' ? handler.set : function(t, p, v) { t[p] = v; return true; }; var hasTrap = typeof handler.has === 'function' ? handler.has : function(t, p) { return p in t; }; var proxy = proxyCreateNative(target, handler, getTrap, setTrap, hasTrap); if (typeof handler.deleteProperty === 'function') proxySetDeleteTrapNative(proxy, handler.deleteProperty); return proxy; }; return Proxy; })())"""
    setPrototypeBits proxyCtor functionProto
    publishGlobal "Proxy" proxyCtor

    // Keep Reflect methods as standalone shared-runtime functions. The previous
    // single source blob returned an object literal full of nested closures, and
    // baseline-v2 hit a FuncTable/ABI mismatch on one of those nested methods
    // (ftIdx=194 in reduced Kevlar). Defining methods one-by-one keeps Reflect on
    // the shared runtime surface while avoiding that bad clustered registration path.
    let reflectObj =
        defineObjectRaw {
            DebugName = Some "Reflect"
            Prototype = Some objectProto
            SlotCapacity = Some 16
            Properties = []
        }
    ignore (defineMethodProperty jit reflectObj "get" PropertyFlags.method_ (fun _ args ->
        let targetBits = if args.Length > 0 then args[0] else int64 jsUndefined
        let propBits = if args.Length > 1 then args[1] else int64 jsUndefined
        let receiverBits =
            if args.Length > 2 && args[2] <> int64 jsUndefined then args[2] else targetBits
        let receiverBits = receiverBits |> ignore; receiverBits
        Js.Runtime.Builtins.obj_get_by_val targetBits propBits |> Js.Runtime.NetRuntime.normalizeForwardedHeapValue))
    ignore (defineMethodProperty jit reflectObj "set" PropertyFlags.method_ (fun _ args ->
        let targetBits = if args.Length > 0 then args[0] else int64 jsUndefined
        let propBits = if args.Length > 1 then args[1] else int64 jsUndefined
        let valueBits = if args.Length > 2 then args[2] else int64 jsUndefined
        let _receiverBits =
            if args.Length > 3 && args[3] <> int64 jsUndefined then args[3] else targetBits
        Js.Runtime.Builtins.obj_set_by_val targetBits propBits valueBits |> ignore
        int64 jsTrue))
    ignore (defineMethodProperty jit reflectObj "has" PropertyFlags.method_ (fun _ args ->
        let targetBits = if args.Length > 0 then args[0] else int64 jsUndefined
        let propBits = if args.Length > 1 then args[1] else int64 jsUndefined
        let callArgs = arrayValue [| propBits; targetBits |]
        Compile.invokeFnApplyManaged jit (NetRuntime.getGlobalProperty "jsInOp") (int64 jsUndefined) callArgs))
    ignore (defineMethodProperty jit reflectObj "deleteProperty" PropertyFlags.method_ (fun _ _ -> int64 jsTrue))
    let ownKeysEnumFn = defineBuiltinFunctionValue1 jit "obj_keys_enum"
    ignore (defineMethodProperty jit reflectObj "ownKeys" PropertyFlags.method_ (fun _ args ->
        let targetBits = if args.Length > 0 then args[0] else int64 jsUndefined
        invokeMethod jit ownKeysEnumFn (int64 jsUndefined) [| targetBits |]))
    ignore (defineMethodProperty jit reflectObj "apply" PropertyFlags.method_ (fun _ args ->
        let targetBits = if args.Length > 0 then args[0] else int64 jsUndefined
        let thisArgBits = if args.Length > 1 then args[1] else int64 jsUndefined
        let argsArrayBits = if args.Length > 2 then args[2] else arrayValue [||]
        Compile.invokeFnApplyManaged jit targetBits thisArgBits argsArrayBits))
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
    ignore (defineMethodProperty jit reflectObj "getPrototypeOf" PropertyFlags.method_ (fun _ args ->
        let targetBits = if args.Length > 0 then args[0] else int64 jsUndefined
        tryGetDirectPrototypeBits targetBits |> Option.defaultValue (int64 jsNull)))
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
    ignore (defineMethodProperty jit reflectObj "defineProperty" PropertyFlags.method_ (fun _ args ->
        let targetBits = if args.Length > 0 then args[0] else int64 jsUndefined
        let propBits = if args.Length > 1 then args[1] else int64 jsUndefined
        let descBits = if args.Length > 2 then args[2] else int64 jsUndefined
        applyDefinePropertyDirect targetBits propBits descBits |> ignore
        int64 jsTrue))
    ignore (defineMethodProperty jit reflectObj "getOwnPropertyDescriptor" PropertyFlags.method_ (fun _ args ->
        let targetBits = if args.Length > 0 then args[0] else int64 jsUndefined
        let propBits = if args.Length > 1 then args[1] else int64 jsUndefined
        applyGetOwnPropertyDescriptorDirect objectProto targetBits propBits))
    ignore (defineMethodProperty jit reflectObj "isExtensible" PropertyFlags.method_ (fun _ args ->
        let targetBits = if args.Length > 0 then args[0] else int64 jsUndefined
        let nonExtensibleBits = getHiddenObjectFlag targetBits Js.Runtime.NetRuntime.HiddenSlot.ObjectNonExtensible
        if nonExtensibleBits <> 0L && nonExtensibleBits <> int64 jsUndefined && nonExtensibleBits <> int64 jsFalse then int64 jsFalse else int64 jsTrue))
    ignore (defineMethodProperty jit reflectObj "preventExtensions" PropertyFlags.method_ (fun _ args ->
        let targetBits = if args.Length > 0 then args[0] else int64 jsUndefined
        if isObjectLikeValueBits targetBits then
            setHiddenObjectFlag targetBits Js.Runtime.NetRuntime.HiddenSlot.ObjectNonExtensible (int64 jsTrue)
        int64 jsTrue))
    publishGlobal "Reflect" reflectObj

    let parseFloatFn =
        defineMethodValue jit "parseFloat" (fun _ args ->
            if args.Length = 0 then
                Compile.domFloat nan
            else
                let bits = Js.Runtime.NetRuntime.normalizeForwardedHeapValue args[0]
                let value = JsValue.FromBits(int32 bits)
                if value.IsNumber || value.IsSmi || value.IsInt32 then
                    Compile.domFloat (valueBitsToNumber bits)
                else
                    let text = Js.Runtime.NetRuntime.valueToString value
                    Compile.domFloat (parseFloatPrefix text))
    publishGlobal "parseFloat" parseFloatFn
    Js.Runtime.NetRuntime.setNamedPropertySafe numberCtor "parseFloat" parseFloatFn

    let parseIntFn =
        defineMethodValue jit "parseInt" (fun _ args ->
            let sBits = if args.Length > 0 then args[0] else int64 jsUndefined
            let radixBits = if args.Length > 1 then args[1] else int64 jsUndefined
            if radixBits = int64 jsUndefined then
                invokeMethod jit parseIntNativeFn (int64 jsUndefined) [| sBits |]
            else
                invokeMethod jit parseIntRadixNativeFn (int64 jsUndefined) [| sBits; radixBits |])
    publishGlobal "parseInt" parseIntFn
    Js.Runtime.NetRuntime.setNamedPropertySafe numberCtor "parseInt" parseIntFn
    let isNaNFn =
        defineMethodValue jit "isNaN" (fun _ args ->
            let xBits = if args.Length > 0 then args[0] else int64 jsUndefined
            if xBits = int64 jsUndefined then
                int64 jsTrue
            else
                let xVal = JsValue.FromBits(int32 xBits)
                let targetBits =
                    if xVal.IsNumber || xVal.IsInt32 || xVal.IsSmi then xBits
                    else
                        let numberCtor = NetRuntime.getGlobalProperty "Number"
                        invokeMethod jit numberCtor (int64 jsUndefined) [| xBits |]
                invokeMethod jit numberIsNaNNativeFn (int64 jsUndefined) [| targetBits |])
    publishGlobal "isNaN" isNaNFn
    let isFiniteFn =
        defineMethodValue jit "isFinite" (fun _ args ->
            let xBits = if args.Length > 0 then args[0] else int64 jsUndefined
            invokeMethod jit numberIsFiniteNativeFn (int64 jsUndefined) [| xBits |])
    publishGlobal "isFinite" isFiniteFn
    let queueMicrotaskFn =
        defineMethodValue jit "queueMicrotask" (fun _ args ->
            let cbBits = if args.Length > 0 then args[0] else int64 jsUndefined
            if JsValue.FromBits(int32 cbBits).IsFunction then
                enqueueMicrotaskDirect cbBits
            int64 jsUndefined)
    publishGlobal "queueMicrotask" queueMicrotaskFn

    let consoleObj =
        defineObjectRaw {
            DebugName = Some "console"
            Prototype = Some objectProto
            SlotCapacity = Some 8
            Properties = []
        }
    let defineConsoleMethod (name: string) =
        ignore (defineMethodProperty jit consoleObj name PropertyFlags.method_ (fun _ args ->
            for i = 0 to args.Length - 1 do
                if i > 0 then System.Console.Write(" ")
                let v = args[i]
                let vv = JsValue.FromBits(int32 v)
                System.Console.Write(Js.Runtime.NetRuntime.valueToString vv)
            System.Console.WriteLine()
            int64 jsUndefined))
    defineConsoleMethod "log"
    defineConsoleMethod "warn"
    defineConsoleMethod "error"
    publishGlobal "console" consoleObj

    let jsInstanceOfHandler objBits ctorBits =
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
                    let direct = Js.Runtime.NetRuntime.getNamedProperty bits Js.Runtime.NetRuntime.protoPropertyName |> normalizeBits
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
        elif objVal.IsArray && sameGlobalCtor [ "Array" ] then
            int64 jsTrue
        elif objVal.IsFunction && sameGlobalCtor [ "Function" ] then
            int64 jsTrue
        elif (objVal.IsObject || objVal.IsFunction || objVal.IsArray)
             && sameGlobalCtor [ "Object" ] then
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
    publishGlobal "jsInstanceOfOp" (defineMethodValue jit "jsInstanceOfOp" (fun _ args ->
        let objBits = if args.Length > 0 then args.[0] else int64 jsUndefined
        let ctorBits = if args.Length > 1 then args.[1] else int64 jsUndefined
        jsInstanceOfHandler objBits ctorBits))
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
    publishGlobal "jsInOp" (defineBuiltinFunctionValue2 jit "js_in")
    let objDeleteByNameFn =
        defineMethodValue jit "objDeleteByNameOp" (fun _ _ -> int64 jsTrue)
    publishGlobal "objDeleteByNameOp" objDeleteByNameFn
    let objDeleteByKeyFn =
        defineMethodValue jit "objDeleteByKeyOp" (fun _ _ -> int64 jsTrue)
    publishGlobal "objDeleteByKeyOp" objDeleteByKeyFn

    let forOfFn =
        defineMethodValue jit "forOfIter" (fun _ args ->
            let iterableBits =
                (if args.Length > 0 then args[0] else int64 jsUndefined)
                |> Js.Runtime.NetRuntime.normalizeForwardedHeapValue
            let iterableVal = JsValue.FromBits(int32 iterableBits)
            if iterableBits = int64 jsNull || iterableBits = int64 jsUndefined then
                raise (System.Exception("TypeError: Cannot iterate over null/undefined"))
            elif iterableVal.IsArray then
                iterableBits
            elif iterableVal.IsString then
                let text = Js.Runtime.NetRuntime.valueToString iterableVal
                arrayValue (text |> Seq.map (fun ch -> stringValue (string ch)) |> Seq.toArray)
            else
                let iterFnBits = NetRuntime.getNamedProperty iterableBits "@@1"
                let iterFnVal = JsValue.FromBits(int32 iterFnBits)
                if iterFnVal.IsFunction then
                    let iterBits = Compile.invokeFnApplyManaged jit iterFnBits iterableBits (arrayValue [||]) |> Js.Runtime.NetRuntime.normalizeForwardedHeapValue
                    let nextFnBits = NetRuntime.getNamedProperty iterBits "next" |> Js.Runtime.NetRuntime.normalizeForwardedHeapValue
                    let resultBits = arrayValue [||]
                    let mutable doneIter = false
                    while not doneIter do
                        let stepBits = Compile.invokeFnApplyManaged jit nextFnBits iterBits (arrayValue [||]) |> Js.Runtime.NetRuntime.normalizeForwardedHeapValue
                        let doneBits = NetRuntime.getNamedProperty stepBits "done" |> Js.Runtime.NetRuntime.normalizeForwardedHeapValue
                        if doneBits <> int64 jsFalse && doneBits <> int64 jsUndefined && doneBits <> 0L then
                            doneIter <- true
                        else
                            let valueBits = NetRuntime.getNamedProperty stepBits "value" |> Js.Runtime.NetRuntime.normalizeForwardedHeapValue
                            ignore (arrayPushValue resultBits valueBits)
                    resultBits
                else
                    let lenBits = NetRuntime.getNamedProperty iterableBits "length" |> Js.Runtime.NetRuntime.normalizeForwardedHeapValue
                    let lenVal = JsValue.FromBits(int32 lenBits)
                    if lenVal.IsNumber || lenVal.IsInt32 || lenVal.IsSmi then
                        let len =
                            if lenVal.IsSmi then int (lenBits >>> 3)
                            elif lenVal.IsInt32 then lenVal.ToInt32()
                            else int lenVal.AsDouble
                        let resultBits = arrayValue [||]
                        for i = 0 to max 0 (len - 1) do
                            ignore (arrayPushValue resultBits (NetRuntime.getNamedProperty iterableBits (string i)))
                        resultBits
                    else
                        raise (System.Exception("TypeError: object is not iterable")))
    publishGlobal "forOfIter" forOfFn

    let arraySpreadFn =
        defineMethodValue jit "arraySpreadNative" (fun _ args ->
            let items = ResizeArray<int64>()
            let appendArrayLike bits =
                let bits = Js.Runtime.NetRuntime.normalizeForwardedHeapValue bits
                let value = JsValue.FromBits(int32 bits)
                if value.IsArray then
                    let ptr = objectPtrFromVal bits |> resolveForwardedPtr
                    let len = (Marshal.ReadInt32(ptr) >>> 16) &&& 0xFFFF
                    for i = 0 to len - 1 do
                        let elem =
                            int64 (Marshal.ReadInt32(ptr + nativeint (8 + i * 4)))
                            |> Js.Runtime.NetRuntime.normalizeForwardedHeapValue
                        items.Add(if elem = 0L || elem = 3L || elem = 7L then int64 jsUndefined else elem)
                elif value.IsString then
                    let text = Js.Runtime.NetRuntime.valueToString value
                    for ch in text do
                        items.Add(stringValue (string ch))
                else
                    items.Add(bits)
            let mutable i = 0
            while i + 1 < args.Length do
                let isSpread = (args[i] |> Js.Runtime.NetRuntime.normalizeForwardedHeapValue) = int64 jsTrue
                let valueBits = args[i + 1] |> Js.Runtime.NetRuntime.normalizeForwardedHeapValue
                if isSpread then appendArrayLike valueBits
                else items.Add valueBits
                i <- i + 2
            arrayValue (items.ToArray()))
    publishGlobal "arraySpreadNative" arraySpreadFn

    if baselineV4Enabled () then
        let uriIdentity name =
            defineMethodValue jit name (fun _ args ->
                if args.Length = 0 || args[0] = int64 jsUndefined then stringValue ""
                else stringValue (Js.Runtime.NetRuntime.valueToString (JsValue.FromBits(int32 (Js.Runtime.NetRuntime.normalizeForwardedHeapValue args[0])))))
        publishGlobal "encodeURIComponent" (uriIdentity "encodeURIComponent")
        publishGlobal "decodeURIComponent" (uriIdentity "decodeURIComponent")
        publishGlobal "encodeURI" (uriIdentity "encodeURI")
        publishGlobal "decodeURI" (uriIdentity "decodeURI")
    else
        let encodeDecodeUriBits =
            defineMethodValueFromSource jit """((function() { var hexChars = '0123456789ABCDEF'; function byteToHex(b) { return '%' + hexChars.charAt((b >> 4) & 15) + hexChars.charAt(b & 15); } function hexVal(c) { if (c >= 48 && c <= 57) return c - 48; if (c >= 65 && c <= 70) return c - 55; if (c >= 97 && c <= 102) return c - 87; return -1; } var encodeURIComponent = function(str) { str = '' + str; var result = ''; for (var i = 0; i < str.length; i++) { var c = str.charCodeAt(i); if ((c >= 65 && c <= 90) || (c >= 97 && c <= 122) || (c >= 48 && c <= 57) || c === 45 || c === 95 || c === 46 || c === 33 || c === 126 || c === 42 || c === 39 || c === 40 || c === 41) result = result + str.charAt(i); else if (c < 128) result = result + byteToHex(c); else if (c < 2048) result = result + byteToHex(192 | (c >> 6)) + byteToHex(128 | (c & 63)); else result = result + byteToHex(224 | (c >> 12)) + byteToHex(128 | ((c >> 6) & 63)) + byteToHex(128 | (c & 63)); } return result; }; var decodeURIComponent = function(str) { str = '' + str; var result = ''; var i = 0; while (i < str.length) { if (str.charAt(i) === '%' && i + 2 < str.length) { var h1 = hexVal(str.charCodeAt(i + 1)); var h2 = hexVal(str.charCodeAt(i + 2)); if (h1 >= 0 && h2 >= 0) { var b = h1 * 16 + h2; if (b < 128) { result = result + String.fromCharCode(b); i = i + 3; } else if ((b & 224) === 192 && i + 5 < str.length) { var b2 = hexVal(str.charCodeAt(i + 4)) * 16 + hexVal(str.charCodeAt(i + 5)); result = result + String.fromCharCode(((b & 31) << 6) | (b2 & 63)); i = i + 6; } else if ((b & 240) === 224 && i + 8 < str.length) { var b2b = hexVal(str.charCodeAt(i + 4)) * 16 + hexVal(str.charCodeAt(i + 5)); var b3 = hexVal(str.charCodeAt(i + 7)) * 16 + hexVal(str.charCodeAt(i + 8)); result = result + String.fromCharCode(((b & 15) << 12) | ((b2b & 63) << 6) | (b3 & 63)); i = i + 9; } else { result = result + String.fromCharCode(b); i = i + 3; } } else { result = result + '%'; i = i + 1; } } else { result = result + str.charAt(i); i = i + 1; } } return result; }; var uriReserved = ';/?:@&=+$,#'; var encodeURI = function(str) { str = '' + str; var result = ''; for (var i = 0; i < str.length; i++) { var ch = str.charAt(i); if (uriReserved.indexOf(ch) >= 0) result = result + ch; else result = result + encodeURIComponent(ch); } return result; }; this.encodeURIComponent = encodeURIComponent; this.decodeURIComponent = decodeURIComponent; this.encodeURI = encodeURI; this.decodeURI = decodeURIComponent; return 0; })())"""
        ignore encodeDecodeUriBits

    let typeErrorCtorBits = NetRuntime.getGlobalProperty "TypeError"
    let typeErrorProtoBits =
        if typeErrorCtorBits <> 0L && typeErrorCtorBits <> int64 jsUndefined then
            let protoBits = NetRuntime.getNamedProperty typeErrorCtorBits "prototype"
            if protoBits <> 0L && protoBits <> int64 jsUndefined then protoBits else objectProto
        else
            objectProto

    let typeErrorNullObj =
        defineObjectRaw {
            DebugName = Some "TypeErrorNullObject"
            Prototype = Some typeErrorProtoBits
            SlotCapacity = Some 4
            Properties = [
                { Name = "name"; Value = stringValue "TypeError"; Flags = PropertyFlags.data }
                { Name = "message"; Value = stringValue "Cannot read properties of null"; Flags = PropertyFlags.data }
            ]
        }
    publishGlobal "typeErrorNullObj" typeErrorNullObj
    publishContext ContextOffsets.TypeErrorNullValue typeErrorNullObj
    let typeErrorUndefinedObj =
        defineObjectRaw {
            DebugName = Some "TypeErrorUndefinedObject"
            Prototype = Some typeErrorProtoBits
            SlotCapacity = Some 4
            Properties = [
                { Name = "name"; Value = stringValue "TypeError"; Flags = PropertyFlags.data }
                { Name = "message"; Value = stringValue "Cannot read properties of undefined"; Flags = PropertyFlags.data }
            ]
        }
    publishGlobal "typeErrorUndefinedObj" typeErrorUndefinedObj
    publishContext ContextOffsets.TypeErrorUndefinedValue typeErrorUndefinedObj

    let referenceErrorCtorBits = NetRuntime.getGlobalProperty "ReferenceError"
    let referenceErrorProtoBits =
        if referenceErrorCtorBits <> 0L && referenceErrorCtorBits <> int64 jsUndefined then
            let protoBits = NetRuntime.getNamedProperty referenceErrorCtorBits "prototype"
            if protoBits <> 0L && protoBits <> int64 jsUndefined then protoBits else objectProto
        else
            objectProto

    let referenceErrorObj =
        defineObjectRaw {
            DebugName = Some "ReferenceErrorObject"
            Prototype = Some referenceErrorProtoBits
            SlotCapacity = Some 4
            Properties = [
                { Name = "name"; Value = stringValue "ReferenceError"; Flags = PropertyFlags.data }
                { Name = "message"; Value = stringValue "Unresolved binding"; Flags = PropertyFlags.data }
            ]
        }
    publishGlobal "referenceErrorObj" referenceErrorObj

    let mathObj =
        defineObjectRaw {
            DebugName = Some "Math"
            Prototype = Some objectProto
            SlotCapacity = Some 64
            Properties = []
        }
    defineProperty mathObj { Name = "PI"; Value = Compile.domFloat Math.PI; Flags = PropertyFlags.data }
    defineProperty mathObj { Name = "E"; Value = Compile.domFloat Math.E; Flags = PropertyFlags.data }
    defineProperty mathObj { Name = "LN2"; Value = Compile.domFloat (Math.Log(2.0)); Flags = PropertyFlags.data }
    defineProperty mathObj { Name = "LN10"; Value = Compile.domFloat (Math.Log(10.0)); Flags = PropertyFlags.data }
    defineProperty mathObj { Name = "LOG2E"; Value = Compile.domFloat (1.0 / Math.Log(2.0)); Flags = PropertyFlags.data }
    defineProperty mathObj { Name = "LOG10E"; Value = Compile.domFloat (1.0 / Math.Log(10.0)); Flags = PropertyFlags.data }
    defineProperty mathObj { Name = "SQRT2"; Value = Compile.domFloat (Math.Sqrt(2.0)); Flags = PropertyFlags.data }
    defineProperty mathObj { Name = "SQRT1_2"; Value = Compile.domFloat (Math.Sqrt 0.5); Flags = PropertyFlags.data }
    let defineMath1 name fn =
        defineProperty mathObj { Name = name; Value = fn; Flags = PropertyFlags.method_ }
    let defineMath2 name fn =
        defineProperty mathObj { Name = name; Value = fn; Flags = PropertyFlags.method_ }
    defineMath1 "abs" mathAbsFn
    defineMath1 "floor" mathFloorFn
    defineMath1 "ceil" mathCeilFn
    defineMath1 "round" mathRoundFn
    defineMath2 "pow" mathPowFn
    defineMath1 "sqrt" mathSqrtFn
    defineMath1 "log" mathLogFn
    defineMath1 "log2" mathLog2Fn
    defineMath1 "log10" mathLog10Fn
    defineMath1 "exp" mathExpFn
    defineMath1 "sin" mathSinFn
    defineMath1 "cos" mathCosFn
    defineMath1 "tan" mathTanFn
    defineMath1 "cbrt" mathCbrtFn
    defineMath2 "atan2" mathAtan2Fn
    defineMath2 "hypot" mathHypotFn
    defineMath1 "asin" mathAsinFn
    defineMath1 "acos" mathAcosFn
    defineMath1 "atan" mathAtanFn
    defineMath1 "sinh" mathSinhFn
    defineMath1 "cosh" mathCoshFn
    defineMath1 "tanh" mathTanhFn
    defineMath1 "log1p" mathLog1pFn
    defineMath1 "expm1" mathExpm1Fn
    defineMath1 "asinh" mathAsinhFn
    defineMath1 "acosh" mathAcoshFn
    defineMath1 "atanh" mathAtanhFn
    defineMath1 "clz32" mathClz32Fn
    defineMath2 "imul" mathImulFn
    defineProperty mathObj { Name = "random"; Value = mathRandomFn; Flags = PropertyFlags.method_ }
    ignore (defineMethodProperty jit mathObj "max" PropertyFlags.method_ (fun _ args ->
        if args.Length = 0 then Compile.domFloat Double.NegativeInfinity
        else
            let mutable result = valueBitsToNumber args[0]
            for i = 1 to args.Length - 1 do
                let v = valueBitsToNumber args[i]
                if v > result then result <- v
            Compile.domFloat result))
    ignore (defineMethodProperty jit mathObj "min" PropertyFlags.method_ (fun _ args ->
        if args.Length = 0 then Compile.domFloat Double.PositiveInfinity
        else
            let mutable result = valueBitsToNumber args[0]
            for i = 1 to args.Length - 1 do
                let v = valueBitsToNumber args[i]
                if v < result then result <- v
            Compile.domFloat result))
    ignore (defineMethodProperty jit mathObj "trunc" PropertyFlags.method_ (fun _ args ->
        let x = if args.Length > 0 then valueBitsToNumber args[0] else nan
        Compile.domFloat (if x > 0.0 then Math.Floor x else Math.Ceiling x)))
    ignore (defineMethodProperty jit mathObj "sign" PropertyFlags.method_ (fun _ args ->
        let x = if args.Length > 0 then valueBitsToNumber args[0] else nan
        Compile.domFloat (if x > 0.0 then 1.0 elif x < 0.0 then -1.0 else 0.0)))
    ignore (defineMethodProperty jit mathObj "fround" PropertyFlags.method_ (fun _ args ->
        let x = if args.Length > 0 then valueBitsToNumber args[0] else nan
        Compile.domFloat x))
    publishGlobal "Math" mathObj

    let forInKeysFn =
        defineMethodValue jit "forInKeysIter" (fun _ args ->
            let targetBits = if args.Length > 0 then args[0] else int64 jsUndefined
            let keys = Js.Runtime.NetRuntime.enumerateEnumerableKeysIncludingPrototypes targetBits
            arrayValue keys)
    publishGlobal "forInKeysIter" forInKeysFn

    let dynamicImportFn =
        defineMethodValue jit "dynamicImportImpl" (fun _ args ->
            let specifierBits = if args.Length > 0 then args[0] else int64 jsUndefined
            let moduleBits = invokeMethod jit dynamicImportNativeFn (int64 jsUndefined) [| specifierBits |]
            let promiseCtorBits = NetRuntime.getGlobalProperty "Promise"
            let resolveBits = NetRuntime.getNamedProperty promiseCtorBits "resolve"
            if JsValue.FromBits(int32 resolveBits).IsFunction then
                invokeMethod jit resolveBits promiseCtorBits [| moduleBits |]
            else
                moduleBits)
    publishGlobal "dynamicImportImpl" dynamicImportFn

    let esmCacheObj =
        defineObjectRaw {
            DebugName = Some "esmCache"
            Prototype = Some objectProto
            SlotCapacity = Some 8
            Properties = []
        }
    publishGlobal "esmCache" esmCacheObj

    let messageChannelCtor =
        defineMethodValue jit "MessageChannel" (fun thisBits _ ->
            let target =
                if isObjectLikeValueBits thisBits then thisBits
                else defineObjectRaw { DebugName = Some "MessageChannel"; Prototype = Some objectProto; SlotCapacity = Some 8; Properties = [] }
            let createPort localName peerName =
                let portBits =
                    defineObjectRaw {
                        DebugName = Some localName
                        Prototype = Some objectProto
                        SlotCapacity = Some 8
                        Properties = [ { Name = "onmessage"; Value = int64 jsNull; Flags = PropertyFlags.data } ]
                    }
                ignore (defineMethodProperty jit portBits "close" PropertyFlags.method_ (fun _ _ -> int64 jsUndefined))
                ignore (defineMethodProperty jit portBits "postMessage" PropertyFlags.method_ (fun _ args ->
                    let dataBits = if args.Length > 0 then args[0] else int64 jsUndefined
                    let peerBits = NetRuntime.getNamedProperty portBits peerName |> Js.Runtime.NetRuntime.normalizeForwardedHeapValue
                    let deliverBits =
                        defineMethodValue jit (localName + ".deliver") (fun _ _ ->
                            let onmessageBits = NetRuntime.getNamedProperty peerBits "onmessage" |> Js.Runtime.NetRuntime.normalizeForwardedHeapValue
                            if JsValue.FromBits(int32 onmessageBits).IsFunction then
                                let evtBits =
                                    defineObjectRaw {
                                        DebugName = Some (localName + ".messageEvent")
                                        Prototype = Some objectProto
                                        SlotCapacity = Some 4
                                        Properties = [ { Name = "data"; Value = dataBits; Flags = PropertyFlags.data } ]
                                    }
                                Compile.invokeFnApplyManaged jit onmessageBits peerBits (arrayValue [| evtBits |]) |> ignore
                            int64 jsUndefined)
                    invokeMethod jit queueMicrotaskFn (int64 jsUndefined) [| deliverBits |] |> ignore
                    int64 jsUndefined))
                portBits
            let port1Bits = createPort "MessagePort1" "peerPort"
            let port2Bits = createPort "MessagePort2" "peerPort"
            defineProperty port1Bits { Name = "peerPort"; Value = port2Bits; Flags = PropertyFlags.frozen }
            defineProperty port2Bits { Name = "peerPort"; Value = port1Bits; Flags = PropertyFlags.frozen }
            defineProperty target { Name = "port1"; Value = port1Bits; Flags = PropertyFlags.data }
            defineProperty target { Name = "port2"; Value = port2Bits; Flags = PropertyFlags.data }
            target)
    publishGlobal "MessageChannel" messageChannelCtor

    let performanceObj =
        let timingBits =
            defineObjectRaw {
                DebugName = Some "performance.timing"
                Prototype = Some objectProto
                SlotCapacity = Some 4
                Properties = [ { Name = "navigationStart"; Value = int64 (mkSmi 1000); Flags = PropertyFlags.data } ]
            }
        let pBits =
            defineObjectRaw {
                DebugName = Some "performance"
                Prototype = Some objectProto
                SlotCapacity = Some 8
                Properties = [ { Name = "timing"; Value = timingBits; Flags = PropertyFlags.data } ]
            }
        ignore (defineMethodProperty jit pBits "now" PropertyFlags.method_ (fun _ _ ->
            invokeMethod jit dateCtor (int64 jsUndefined) [||] |> ignore
            Compile.domFloat (float (DateTimeOffset.UtcNow.ToUnixTimeMilliseconds()))))
        pBits
    publishGlobal "performance" performanceObj

    let requestAnimationFrameFn =
        defineMethodValue jit "requestAnimationFrame" (fun _ args ->
            let cbBits = if args.Length > 0 then args[0] else int64 jsUndefined
            let idBits = int64 (mkSmi (int (DateTimeOffset.UtcNow.ToUnixTimeMilliseconds())))
            if JsValue.FromBits(int32 cbBits).IsFunction then
                let invokeBits =
                    defineMethodValue jit "requestAnimationFrame.invoke" (fun _ _ ->
                        Compile.invokeFnApplyManaged jit cbBits (int64 jsUndefined) (arrayValue [| Compile.domFloat (float (DateTimeOffset.UtcNow.ToUnixTimeMilliseconds())) |]) |> ignore
                        int64 jsUndefined)
                invokeMethod jit queueMicrotaskFn (int64 jsUndefined) [| invokeBits |] |> ignore
            idBits)
    publishGlobal "requestAnimationFrame" requestAnimationFrameFn
    let cancelAnimationFrameFn =
        defineMethodValue jit "cancelAnimationFrame" (fun _ _ -> int64 jsUndefined)
    publishGlobal "cancelAnimationFrame" cancelAnimationFrameFn
    let requestIdleCallbackFn =
        defineMethodValue jit "requestIdleCallback" (fun _ args ->
            let cbBits = if args.Length > 0 then args[0] else int64 jsUndefined
            let idBits = int64 (mkSmi (int (DateTimeOffset.UtcNow.ToUnixTimeMilliseconds())))
            if JsValue.FromBits(int32 cbBits).IsFunction then
                let invokeBits =
                    defineMethodValue jit "requestIdleCallback.invoke" (fun _ _ ->
                        let idleDeadlineBits =
                            defineObjectRaw {
                                DebugName = Some "IdleDeadline"
                                Prototype = Some objectProto
                                SlotCapacity = Some 4
                                Properties = [ { Name = "didTimeout"; Value = int64 jsFalse; Flags = PropertyFlags.data } ]
                            }
                        ignore (defineMethodProperty jit idleDeadlineBits "timeRemaining" PropertyFlags.method_ (fun _ _ -> int64 (mkSmi 50)))
                        Compile.invokeFnApplyManaged jit cbBits (int64 jsUndefined) (arrayValue [| idleDeadlineBits |]) |> ignore
                        int64 jsUndefined)
                invokeMethod jit queueMicrotaskFn (int64 jsUndefined) [| invokeBits |] |> ignore
            idBits)
    publishGlobal "requestIdleCallback" requestIdleCallbackFn
    let cancelIdleCallbackFn =
        defineMethodValue jit "cancelIdleCallback" (fun _ _ -> int64 jsUndefined)
    publishGlobal "cancelIdleCallback" cancelIdleCallbackFn
    let reportErrorFn =
        defineMethodValue jit "reportError" (fun _ args ->
            let errBits = if args.Length > 0 then args[0] else int64 jsUndefined
            try
                let consoleBits = NetRuntime.getGlobalProperty "console"
                let errorBits = NetRuntime.getNamedProperty consoleBits "error" |> Js.Runtime.NetRuntime.normalizeForwardedHeapValue
                if JsValue.FromBits(int32 errorBits).IsFunction then
                    Compile.invokeFnApplyManaged jit errorBits consoleBits (arrayValue [| errBits |]) |> ignore
            with _ -> ()
            int64 jsUndefined)
    publishGlobal "reportError" reportErrorFn

    let globalThisBits = Context.readCtx64 (int ContextOffsets.GlobalThis)
    publishGlobal "globalThis" globalThisBits
    publishGlobal "self" globalThisBits
    publishGlobal "global" globalThisBits
    publishGlobal "NaN" (Compile.domFloat Double.NaN)
    publishGlobal "Infinity" (Compile.domFloat Double.PositiveInfinity)


let installArrayPushOverride (jit: Js.Asm.Jit.JitCompiler) =
    let arrayProtoBits = readCtx64 (int ContextOffsets.ArrayProtoAddr)
    defineMethodProperty
        jit
        arrayProtoBits
        "push"
        PropertyFlags.method_
        (fun selfBits args ->
            let mutable resultBits = Js.Runtime.Builtins.arr_len_smi selfBits
            for value in args do
                resultBits <- arrayPushValue selfBits value
            resultBits)
    |> ignore

let installArrayJoinOverride (jit: Js.Asm.Jit.JitCompiler) =
    let arrayProtoBits = readCtx64 (int ContextOffsets.ArrayProtoAddr)
    defineMethodProperty
        jit
        arrayProtoBits
        "join"
        PropertyFlags.method_
        (fun selfBits args ->
            let arrBits = Js.Runtime.NetRuntime.normalizeForwardedHeapValue selfBits
            let arrPtr = objectPtrFromVal arrBits |> resolveForwardedPtr
            let isRawArray = ((int64 (Marshal.ReadInt32(arrPtr)) &&& 0xFFL) = int64 HeapTag.Array)
            let len =
                if isRawArray then
                    (Marshal.ReadInt32(arrPtr) >>> 16) &&& 0xFFFF
                else
                    let lenBits = Js.Runtime.NetRuntime.getNamedProperty arrBits "length"
                    if JsValue.FromBits(int32 lenBits).IsSmi then JsValue.FromBits(int32 lenBits).ToSmi() else 0
            let sep =
                if args.Length > 0 then
                    let sepBits = Js.Runtime.NetRuntime.normalizeForwardedHeapValue args.[0]
                    if sepBits <> int64 jsUndefined then Js.Runtime.NetRuntime.valueToString (JsValue.FromBits(int32 sepBits))
                    else ","
                else ","
            let parts =
                Array.init len (fun i ->
                    let valueBits =
                        if isRawArray then
                            int64 (Marshal.ReadInt32(arrPtr + nativeint (8 + i * 4)))
                        else
                            Js.Runtime.NetRuntime.getNamedProperty arrBits (string i)
                        |> Js.Runtime.NetRuntime.normalizeForwardedHeapValue
                    if valueBits = int64 jsUndefined || valueBits = int64 jsNull then ""
                    else Js.Runtime.NetRuntime.valueToString (JsValue.FromBits(int32 valueBits)))
            stringValue (String.Join(sep, parts)))
    |> ignore

let repairArrayPrototypeAfterReset (jit: Js.Asm.Jit.JitCompiler) =
    installArrayPushOverride jit
    installArrayJoinOverride jit

let repairFunctionPrototypeAfterReset (jit: Js.Asm.Jit.JitCompiler) =
    let functionProtoBits = readCtx64 (int ContextOffsets.FunctionProtoAddr)
    defineMethodProperty
        jit
        functionProtoBits
        "call"
        PropertyFlags.method_
        (fun fnBits args ->
            let thisArg = if args.Length > 0 then args[0] else int64 jsUndefined
            let callArgs = if args.Length <= 1 then [||] else args[1..]
            Compile.invokeFnApplyManaged jit fnBits thisArg (arrayValue callArgs)
            |> Js.Runtime.NetRuntime.normalizeForwardedHeapValue)
    |> ignore
    defineMethodProperty
        jit
        functionProtoBits
        "apply"
        PropertyFlags.method_
        (fun fnBits args ->
            let thisArg = if args.Length > 0 then args[0] else int64 jsUndefined
            let argsArrayBits = if args.Length > 1 then args[1] else arrayValue [||]
            Compile.invokeFnApplyManaged jit fnBits thisArg argsArrayBits
            |> Js.Runtime.NetRuntime.normalizeForwardedHeapValue)
    |> ignore
    defineMethodProperty
        jit
        functionProtoBits
        "bind"
        PropertyFlags.method_
        (fun fnBits args ->
            let thisArg = if args.Length > 0 then args.[0] else int64 jsUndefined
            let boundArgs = if args.Length <= 1 then [||] else args.[1..]
            Compile.createManagedBoundFunctionValue jit fnBits thisArg boundArgs)
    |> ignore

let repairCorePrototypesAfterReset (jit: Js.Asm.Jit.JitCompiler) =
    repairArrayPrototypeAfterReset jit
    repairFunctionPrototypeAfterReset jit

let installArrayCallbackOverrides (jit: Js.Asm.Jit.JitCompiler) =
    let arrayProtoBits = readCtx64 (int ContextOffsets.ArrayProtoAddr)
    let invokeManagedCallbackWithArgsArray (callbackBits: int64) (thisArgBits: int64) (argsArrayBits: int64) =
        Compile.invokeFnApplyManaged
            jit
            (callbackBits |> Js.Runtime.NetRuntime.normalizeForwardedHeapValue)
            (thisArgBits |> Js.Runtime.NetRuntime.normalizeForwardedHeapValue)
            (argsArrayBits |> Js.Runtime.NetRuntime.normalizeForwardedHeapValue)
        |> Js.Runtime.NetRuntime.normalizeForwardedHeapValue
    let allocReusableArgsArray (items: int64 array) =
        arrayValue items |> Js.Runtime.NetRuntime.normalizeForwardedHeapValue
    let setReusableArg (argsArrayBits: int64) (idx: int) (valueBits: int64) =
        let liveArgs = argsArrayBits |> Js.Runtime.NetRuntime.normalizeForwardedHeapValue
        let rawArgs = int32 liveArgs
        let mutable wrote = false
        if isHeap rawArgs && rawArgs <> 0 then
            let ptr = objectPtrFromVal liveArgs |> resolveForwardedPtr
            if ptr <> 0n then
                let header = Marshal.ReadInt32(ptr)
                if (header &&& 0xFF) = int HeapTag.Array then
                    let len = (header >>> 16) &&& 0xFFFF
                    if idx >= 0 && idx < len then
                        let liveValue = valueBits |> Js.Runtime.NetRuntime.normalizeForwardedHeapValue
                        Marshal.WriteInt32(ptr + nativeint (8 + idx * 4), int32 liveValue)
                        wrote <- true
        if not wrote then
            Compile.invokeObjSetByValManaged jit liveArgs (int64 (mkSmi idx)) valueBits |> ignore
    let invokeManagedCallback3
        (callbackBits: int64)
        (thisArgBits: int64)
        (argsArrayBits: int64)
        (arg0: int64)
        (arg1: int64)
        (arg2: int64)
        =
        let callArgsBits = arrayValue [| arg0; arg1; arg2 |]
        invokeManagedCallbackWithArgsArray callbackBits thisArgBits callArgsBits
    let invokeManagedCallback4
        (callbackBits: int64)
        (thisArgBits: int64)
        (argsArrayBits: int64)
        (arg0: int64)
        (arg1: int64)
        (arg2: int64)
        (arg3: int64)
        =
        let callArgsBits = arrayValue [| arg0; arg1; arg2; arg3 |]
        invokeManagedCallbackWithArgsArray callbackBits thisArgBits callArgsBits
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
        p.MethodV("keys", fun this _ ->
            let thisBits = this.Bits |> Js.Runtime.NetRuntime.normalizeForwardedHeapValue
            let len = arrayLikeLengthOf thisBits
            Array.init len (fun i -> int64 (mkSmi i))
            |> arrayValue
            |> JsVal.FromBits)
        p.MethodV("values", fun this _ ->
            let thisBits = this.Bits |> Js.Runtime.NetRuntime.normalizeForwardedHeapValue
            let len = arrayLikeLengthOf thisBits
            Array.init len (fun i -> arrayLikeIndexBits thisBits i)
            |> arrayValue
            |> JsVal.FromBits)
        p.MethodV("entries", fun this _ ->
            let thisBits = this.Bits |> Js.Runtime.NetRuntime.normalizeForwardedHeapValue
            let len = arrayLikeLengthOf thisBits
            let rootStart = Js.Runtime.NetRuntime.pushTemporaryRoots (Array.create len (int64 jsUndefined))
            try
                for i = 0 to len - 1 do
                    let pairBits = arrayValue [| int64 (mkSmi i); arrayLikeIndexBits thisBits i |]
                    Js.Runtime.NetRuntime.writeTemporaryRoot (rootStart + i) pairBits
                Js.Runtime.NetRuntime.readTemporaryRoots rootStart len
                |> arrayValue
                |> JsVal.FromBits
            finally
                Js.Runtime.NetRuntime.popTemporaryRoots rootStart)
        p.MethodV("concat", fun this args ->
            let isArrayBits bits =
                let bits = bits |> Js.Runtime.NetRuntime.normalizeForwardedHeapValue
                let raw = int32 bits
                if raw <> 0 && Js.Value.Tagged.isHeap raw then
                    let ptr = objectPtrFromVal bits |> resolveForwardedPtr
                    ((int64 (Marshal.ReadInt32(ptr)) &&& 0xFFL) = int64 HeapTag.Array)
                else
                    false
            let appendArrayLike resultBits sourceBits =
                let len = arrayLikeLengthOf sourceBits
                for i = 0 to len - 1 do
                    arrayPushValue resultBits (arrayLikeIndexBits sourceBits i) |> ignore
            let resultBits = arrayValue [||]
            appendArrayLike resultBits (this.Bits |> Js.Runtime.NetRuntime.normalizeForwardedHeapValue)
            for i = 0 to args.Length - 1 do
                let argBits = args.[i] |> Js.Runtime.NetRuntime.normalizeForwardedHeapValue
                if isArrayBits argBits then
                    appendArrayLike resultBits argBits
                else
                    arrayPushValue resultBits argBits |> ignore
            JsVal.FromBits resultBits)
        p.ArrayMethod("forEach", fun arr args ->
            let callbackBits = callbackBitsOf args
            let thisArgBits = callbackThisOf args
            let selfBits = arr.Bits |> Js.Runtime.NetRuntime.normalizeForwardedHeapValue
            for i = 0 to arr.Length - 1 do
                let callArgsBits = arrayValue [| arr.Item(i).Bits; int64 (mkSmi i); selfBits |]
                invokeManagedCallbackWithArgsArray callbackBits thisArgBits callArgsBits |> ignore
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
        p.ArrayMethod("flatMap", fun arr args ->
            let callbackBits = callbackBitsOf args
            let thisArgBits = callbackThisOf args
            let selfBits = arr.Bits |> Js.Runtime.NetRuntime.normalizeForwardedHeapValue
            let callArgsBits =
                allocReusableArgsArray [| int64 jsUndefined; int64 jsUndefined; int64 jsUndefined |]
            let items = ResizeArray<int64>()
            for i = 0 to arr.Length - 1 do
                let mapped =
                    invokeManagedCallback3 callbackBits thisArgBits callArgsBits (arr.Item(i).Bits) (int64 (mkSmi i)) selfBits
                    |> Js.Runtime.NetRuntime.normalizeForwardedHeapValue
                if JsValue.FromBits(int32 mapped).IsArray then
                    let inner = JsArrayHandle(p.Jit, mapped)
                    for j = 0 to inner.Length - 1 do
                        items.Add(inner.Item(j).Bits)
                else
                    items.Add(mapped)
            JsVal.FromBits(arrayValue (items.ToArray())))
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
        p.ArrayMethod("reduceRight", fun arr args ->
            let callbackBits = callbackBitsOf args
            let selfBits = arr.Bits |> Js.Runtime.NetRuntime.normalizeForwardedHeapValue
            let callArgsBits =
                allocReusableArgsArray [| int64 jsUndefined; int64 jsUndefined; int64 jsUndefined; int64 jsUndefined |]
            let mutable idx = arr.Length - 1
            let mutable hasAcc = args.Length > 1
            let mutable accBits =
                if hasAcc then args.[1] |> Js.Runtime.NetRuntime.normalizeForwardedHeapValue
                else int64 jsUndefined
            while idx >= 0 && not hasAcc do
                accBits <- arr.Item(idx).Bits |> Js.Runtime.NetRuntime.normalizeForwardedHeapValue
                hasAcc <- true
                idx <- idx - 1
            if not hasAcc then
                raise (System.Exception("TypeError: Reduce of empty array with no initial value"))
            while idx >= 0 do
                let valueBits = arr.Item(idx).Bits
                accBits <- invokeManagedCallback4 callbackBits (int64 jsUndefined) callArgsBits accBits valueBits (int64 (mkSmi idx)) selfBits
                idx <- idx - 1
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
        p.ArrayMethod("at", fun arr args ->
            let rawIdx =
                if args.Length > 0 then int (valueBitsToNumber args[0])
                else 0
            let idx = if rawIdx < 0 then arr.Length + rawIdx else rawIdx
            if idx >= 0 && idx < arr.Length then arr.Item(idx)
            else JsVal.Undefined)
        p.ArrayMethod("findLast", fun arr args ->
            let callbackBits = callbackBitsOf args
            let thisArgBits = callbackThisOf args
            let selfBits = arr.Bits |> Js.Runtime.NetRuntime.normalizeForwardedHeapValue
            let callArgsBits =
                allocReusableArgsArray [| int64 jsUndefined; int64 jsUndefined; int64 jsUndefined |]
            let mutable foundBits = int64 jsUndefined
            let mutable found = false
            let mutable i = arr.Length - 1
            while i >= 0 && not found do
                let valueBits = arr.Item(i).Bits
                let keepBits = invokeManagedCallback3 callbackBits thisArgBits callArgsBits valueBits (int64 (mkSmi i)) selfBits
                if JsValue.FromBits(int32 keepBits).IsTruthy then
                    found <- true
                    foundBits <- valueBits
                i <- i - 1
            JsVal.FromBits foundBits)
        p.ArrayMethod("findLastIndex", fun arr args ->
            let callbackBits = callbackBitsOf args
            let thisArgBits = callbackThisOf args
            let selfBits = arr.Bits |> Js.Runtime.NetRuntime.normalizeForwardedHeapValue
            let callArgsBits =
                allocReusableArgsArray [| int64 jsUndefined; int64 jsUndefined; int64 jsUndefined |]
            let mutable foundIdx = -1
            let mutable i = arr.Length - 1
            while i >= 0 && foundIdx < 0 do
                let keepBits = invokeManagedCallback3 callbackBits thisArgBits callArgsBits (arr.Item(i).Bits) (int64 (mkSmi i)) selfBits
                if JsValue.FromBits(int32 keepBits).IsTruthy then
                    foundIdx <- i
                i <- i - 1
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
            JsVal.Bool any)
        p.ArrayMethod("sort", fun arr args ->
            let selfBits = arr.Bits |> Js.Runtime.NetRuntime.normalizeForwardedHeapValue
            let arrPtr = objectPtrFromVal selfBits |> resolveForwardedPtr
            let isRawArray = arrPtr <> 0n && ((int64 (Marshal.ReadInt32(arrPtr)) &&& 0xFFL) = int64 HeapTag.Array)
            let len =
                if isRawArray then
                    (Marshal.ReadInt32(arrPtr) >>> 16) &&& 0xFFFF
                else
                    arr.Length
            let values =
                Array.init len (fun i ->
                    if isRawArray then
                        int64 (Marshal.ReadInt32(arrPtr + nativeint (8 + i * 4)))
                        |> Js.Runtime.NetRuntime.normalizeForwardedHeapValue
                    else
                        arr.Item(i).Bits |> Js.Runtime.NetRuntime.normalizeForwardedHeapValue)
            let compareBits = callbackBitsOf args
            let hasCompare = JsValue.FromBits(int32 compareBits).IsFunction
            let callArgsBits =
                allocReusableArgsArray [| int64 jsUndefined; int64 jsUndefined |]
            let compareValues a b =
                if hasCompare then
                    setReusableArg callArgsBits 0 a
                    setReusableArg callArgsBits 1 b
                    let resultBits =
                        invokeManagedCallbackWithArgsArray compareBits (int64 jsUndefined) callArgsBits
                    let n = valueBitsToNumber resultBits
                    if Double.IsNaN n || n = 0.0 then 0
                    elif n < 0.0 then -1
                    else 1
                else
                    let sa = Js.Runtime.NetRuntime.valueToString (JsValue.FromBits(int32 a))
                    let sb = Js.Runtime.NetRuntime.valueToString (JsValue.FromBits(int32 b))
                    StringComparer.Ordinal.Compare(sa, sb)
            for i = 0 to len - 2 do
                for j = i + 1 to len - 1 do
                    if compareValues values[i] values[j] > 0 then
                        let tmp = values[i]
                        values[i] <- values[j]
                        values[j] <- tmp
            for i = 0 to len - 1 do
                if isRawArray then
                    Marshal.WriteInt32(arrPtr + nativeint (8 + i * 4), int32 values[i])
                else
                    Compile.invokeObjSetByValManaged jit selfBits (int64 (mkSmi i)) values[i] |> ignore
            JsVal.FromBits selfBits))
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
                p.Method("isArray", fun _ args ->
                    if args.Length > 0 && args.Value(0).Value.IsArray then int64 jsTrue
                    else int64 jsFalse)
                // Array.from is installed on the live Array constructor during
                // object initialization as a managed shared-runtime method. Do
                // not overwrite it with the older QuoteLang builtin here; that
                // path currently loses iterator results under baseline exec.
                p.Method("of", fun _ args -> arrayValue (Array.copy args.Values))

        definePrototype ArrayPrototype <|
            fun p ->
                // Keep the public mutators on the shared builtin ABI rather than
                // source-method or JS-call trampoline wrappers. Temporary bring-up
                // note: the old trampoline path was still double-invoking mutators
                // under baseline runtime-exec.
                p.ArrayNativeBuiltinMethod1("push", "method_arr_push")
                p.ArrayNativeBuiltinMethod0("pop", "method_arr_pop")
                p.ArrayNativeBuiltinMethod0("shift", "method_arr_shift")
                p.ArrayMethod("unshift", fun arr args -> arr.UnshiftAll args)
                p.ArrayMethod("splice", fun arr args ->
                    let arrBits = Js.Runtime.NetRuntime.normalizeForwardedHeapValue arr.Bits
                    let arrPtr = objectPtrFromVal arrBits |> resolveForwardedPtr
                    let oldHeader = Marshal.ReadInt32(arrPtr)
                    let len = (oldHeader >>> 16) &&& 0xFFFF
                    let argIndex idx fallback =
                        if idx >= args.Length || args.[idx] = int64 jsUndefined then
                            fallback
                        else
                            let n = valueBitsToNumber args.[idx]
                            if Double.IsNaN n then 0 else int (Math.Truncate n)
                    let mutable start = argIndex 0 0
                    if start < 0 then start <- len + start
                    if start < 0 then start <- 0
                    if start > len then start <- len
                    let mutable deleteCount =
                        if args.Length <= 1 then len - start
                        else argIndex 1 0
                    if deleteCount < 0 then deleteCount <- 0
                    if deleteCount > len - start then deleteCount <- len - start
                    let insertCount = max 0 (args.Length - 2)
                    let removed =
                        Array.init deleteCount (fun i ->
                            int64 (Marshal.ReadInt32(arrPtr + nativeint (8 + (start + i) * 4)))
                            |> Js.Runtime.NetRuntime.normalizeForwardedHeapValue)
                    if insertCount <= deleteCount then
                        for i = 0 to insertCount - 1 do
                            Marshal.WriteInt32(arrPtr + nativeint (8 + (start + i) * 4), int32 (Js.Runtime.NetRuntime.normalizeForwardedHeapValue args.[i + 2]))
                        let tailStart = start + deleteCount
                        let newTailStart = start + insertCount
                        let mutable i = tailStart
                        while i < len do
                            let value = Marshal.ReadInt32(arrPtr + nativeint (8 + i * 4))
                            Marshal.WriteInt32(arrPtr + nativeint (8 + (newTailStart + i - tailStart) * 4), value)
                            i <- i + 1
                        let newLen = len - deleteCount + insertCount
                        for j = newLen to len - 1 do
                            Marshal.WriteInt32(arrPtr + nativeint (8 + j * 4), int32 jsUndefined)
                        Marshal.WriteInt32(arrPtr, (oldHeader &&& 0xFFFF) ||| (newLen <<< 16))
                    JsVal.FromBits(arrayValue removed))
                p.ArrayNativeBuiltinMethod1("fill", "method_arr_fill")
                p.ArrayMethod("flat", fun arr _ ->
                    let items = ResizeArray<int64>()
                    for i = 0 to arr.Length - 1 do
                        let item = arr.Item(i).Bits |> Js.Runtime.NetRuntime.normalizeForwardedHeapValue
                        if JsValue.FromBits(int32 item).IsArray then
                            let inner = JsArrayHandle(p.Jit, item)
                            for j = 0 to inner.Length - 1 do
                                items.Add(inner.Item(j).Bits)
                        else
                            items.Add(item)
                    JsVal.FromBits(arrayValue (items.ToArray())))

        definePrototype ArrayPrototype <|
            fun p ->
                p.NativeBuiltinMethod2("indexOf", "js_array_index_of")
                p.MethodV("join", fun this args ->
                    let arrBits = Js.Runtime.NetRuntime.normalizeForwardedHeapValue this.Bits
                    let arrPtr = objectPtrFromVal arrBits |> resolveForwardedPtr
                    let isRawArray = ((int64 (Marshal.ReadInt32(arrPtr)) &&& 0xFFL) = int64 HeapTag.Array)
                    let len =
                        if isRawArray then
                            (Marshal.ReadInt32(arrPtr) >>> 16) &&& 0xFFFF
                        else
                            let lenBits = Js.Runtime.NetRuntime.getNamedProperty arrBits "length"
                            if JsValue.FromBits(int32 lenBits).IsSmi then JsValue.FromBits(int32 lenBits).ToSmi() else 0
                    let sep =
                        if args.Length > 0 && not (args.Value(0).IsUndefined) then
                            Js.Runtime.NetRuntime.valueToString
                                (JsValue.FromBits(int32 (Js.Runtime.NetRuntime.normalizeForwardedHeapValue args.[0])))
                        else
                            ","
                    let parts =
                        Array.init len (fun i ->
                            let valueBits =
                                if isRawArray then
                                    int64 (Marshal.ReadInt32(arrPtr + nativeint (8 + i * 4)))
                                else
                                    Js.Runtime.NetRuntime.getNamedProperty arrBits (string i)
                                |> Js.Runtime.NetRuntime.normalizeForwardedHeapValue
                            if valueBits = int64 jsUndefined || valueBits = int64 jsNull then
                                ""
                            else
                                Js.Runtime.NetRuntime.valueToString (JsValue.FromBits(int32 valueBits)))
                    JsVal.FromBits(stringValue (String.Join(sep, parts))))
                p.MethodV("includes", fun this args ->
                    let arrBits = Js.Runtime.NetRuntime.normalizeForwardedHeapValue this.Bits
                    let searchBits =
                        if args.Length > 0 then
                            Js.Runtime.NetRuntime.normalizeForwardedHeapValue args.[0]
                        else
                            int64 jsUndefined
                    let arrPtr = objectPtrFromVal arrBits |> resolveForwardedPtr
                    let isRawArray = ((int64 (Marshal.ReadInt32(arrPtr)) &&& 0xFFL) = int64 HeapTag.Array)
                    let len =
                        if isRawArray then
                            (Marshal.ReadInt32(arrPtr) >>> 16) &&& 0xFFFF
                        else
                            let lenBits = Js.Runtime.NetRuntime.getNamedProperty arrBits "length"
                            if JsValue.FromBits(int32 lenBits).IsSmi then JsValue.FromBits(int32 lenBits).ToSmi() else 0
                    let sameValueZero leftBits rightBits =
                        let leftBits = Js.Runtime.NetRuntime.normalizeForwardedHeapValue leftBits
                        let rightBits = Js.Runtime.NetRuntime.normalizeForwardedHeapValue rightBits
                        if leftBits = rightBits then true
                        else
                            let left = JsValue.FromBits(int32 leftBits)
                            let right = JsValue.FromBits(int32 rightBits)
                            left.IsNumber && right.IsNumber && Double.IsNaN(left.AsDouble) && Double.IsNaN(right.AsDouble)
                    let mutable found = false
                    let mutable i = 0
                    while i < len && not found do
                        let valueBits =
                            if isRawArray then
                                int64 (Marshal.ReadInt32(arrPtr + nativeint (8 + i * 4)))
                            else
                                Js.Runtime.Builtins.obj_get_by_val arrBits (int64 (mkSmi i))
                            |> Js.Runtime.NetRuntime.normalizeForwardedHeapValue
                        if sameValueZero valueBits searchBits then found <- true
                        i <- i + 1
                    JsVal.Bool found)
                p.MethodV("fill", fun this args ->
                    let arrBits = Js.Runtime.NetRuntime.normalizeForwardedHeapValue this.Bits
                    let arrPtr = objectPtrFromVal arrBits |> resolveForwardedPtr
                    let isRawArray = arrPtr <> 0n && ((int64 (Marshal.ReadInt32(arrPtr)) &&& 0xFFL) = int64 HeapTag.Array)
                    let len =
                        if isRawArray then
                            (Marshal.ReadInt32(arrPtr) >>> 16) &&& 0xFFFF
                        else
                            let lenBits = Js.Runtime.NetRuntime.getNamedProperty arrBits "length"
                            if JsValue.FromBits(int32 lenBits).IsSmi then JsValue.FromBits(int32 lenBits).ToSmi() else 0
                    let valueBits =
                        if args.Length > 0 then Js.Runtime.NetRuntime.normalizeForwardedHeapValue args.[0]
                        else int64 jsUndefined
                    let toIndex defaultValue index =
                        if index >= args.Length || args.[index] = int64 jsUndefined then
                            defaultValue
                        else
                            let n = valueBitsToNumber args.[index]
                            if Double.IsNaN n then 0
                            else
                                let mutable i = int (Math.Truncate n)
                                if i < 0 then i <- len + i
                                if i < 0 then i <- 0
                                if i > len then i <- len
                                i
                    let startIndex = toIndex 0 1
                    let endIndex = toIndex len 2
                    let mutable i = startIndex
                    while i < endIndex do
                        if isRawArray then
                            Marshal.WriteInt32(arrPtr + nativeint (8 + i * 4), int32 valueBits)
                        else
                            Js.Runtime.Builtins.obj_set_by_val arrBits (int64 (mkSmi i)) valueBits |> ignore
                        i <- i + 1
                    JsVal.FromBits arrBits)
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
                    "reduceRight",
                    "(function(callback, initialValue) { var self = this; var len = self.length >>> 0; var i = len - 1; var acc; if (arguments.length > 1) acc = initialValue; else { while (i >= 0 && !(i in self)) i--; if (i < 0) throw new TypeError('Reduce of empty array with no initial value'); acc = self[i--]; } while (i >= 0) { if (i in self) acc = callback(acc, self[i], i, self); i--; } return acc; })")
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
                p.MethodV("slice", fun this args ->
                    let thisBits = Js.Runtime.NetRuntime.normalizeForwardedHeapValue this.Bits
                    let raw = int32 thisBits
                    let isHeap = raw <> 0 && Js.Value.Tagged.isHeap raw
                    let ptr =
                        if isHeap then objectPtrFromVal thisBits |> resolveForwardedPtr
                        else 0n
                    let isRawArray =
                        isHeap && ((int64 (Marshal.ReadInt32(ptr)) &&& 0xFFL) = int64 HeapTag.Array)
                    let len =
                        if isRawArray then
                            (Marshal.ReadInt32(ptr) >>> 16) &&& 0xFFFF
                        elif isHeap then
                            let lenBits =
                                Js.Runtime.NetRuntime.getNamedProperty thisBits "length"
                                |> Js.Runtime.NetRuntime.normalizeForwardedHeapValue
                            let lenValue = JsValue.FromBits(int32 lenBits)
                            if lenBits = int64 jsUndefined || lenBits = int64 jsNull then 0
                            elif lenValue.IsSmi then max 0 (lenValue.ToSmi())
                            elif lenValue.IsInt32 then max 0 (lenValue.ToInt32())
                            elif lenValue.IsNumber then max 0 (int lenValue.AsDouble)
                            else 0
                        else 0
                    let clampIndex fallback (bits: int64) =
                        let bits = Js.Runtime.NetRuntime.normalizeForwardedHeapValue bits
                        let value = JsValue.FromBits(int32 bits)
                        let mutable idx =
                            if bits = int64 jsUndefined || bits = int64 jsNull then fallback
                            elif value.IsSmi then value.ToSmi()
                            elif value.IsInt32 then value.ToInt32()
                            elif value.IsNumber then int value.AsDouble
                            else fallback
                        if idx < 0 then idx <- max 0 (len + idx)
                        else idx <- min idx len
                        idx
                    let startIdx =
                        if args.Length > 0 then clampIndex 0 args.[0]
                        else 0
                    let endIdx =
                        if args.Length > 1 then clampIndex len args.[1]
                        else len
                    let count = max 0 (endIdx - startIdx)
                    let items =
                        Array.init count (fun i ->
                            let sourceIdx = startIdx + i
                            let valueBits =
                                if isRawArray then
                                    int64 (Marshal.ReadInt32(ptr + nativeint (8 + sourceIdx * 4)))
                                elif isHeap then
                                    Js.Runtime.Builtins.obj_get_by_val thisBits (int64 (mkSmi sourceIdx))
                                else
                                    int64 jsUndefined
                            Js.Runtime.NetRuntime.normalizeForwardedHeapValue valueBits)
                    JsVal.FromBits(arrayValue items))
                p.SourceMethod(
                    "concat",
                    "(function() { var self = this; var result = []; for (var i = 0; i < self.length; i++) result.push(self[i]); for (var ai = 0; ai < arguments.length; ai++) { var arg = arguments[ai]; if (Array.isArray(arg)) { for (var j = 0; j < arg.length; j++) result.push(arg[j]); } else result.push(arg); } return result; })")
                p.MethodV("reverse", fun this _ ->
                    let arrBits = Js.Runtime.NetRuntime.normalizeForwardedHeapValue this.Bits
                    let arrPtr = objectPtrFromVal arrBits |> resolveForwardedPtr
                    let isRawArray = ((int64 (Marshal.ReadInt32(arrPtr)) &&& 0xFFL) = int64 HeapTag.Array)
                    let len =
                        if isRawArray then
                            (Marshal.ReadInt32(arrPtr) >>> 16) &&& 0xFFFF
                        else
                            let lenBits = Js.Runtime.NetRuntime.getNamedProperty arrBits "length"
                            if JsValue.FromBits(int32 lenBits).IsSmi then JsValue.FromBits(int32 lenBits).ToSmi() else 0
                    let mutable i = 0
                    let mutable j = len - 1
                    while i < j do
                        if isRawArray then
                            let left = Marshal.ReadInt32(arrPtr + nativeint (8 + i * 4))
                            let right = Marshal.ReadInt32(arrPtr + nativeint (8 + j * 4))
                            Marshal.WriteInt32(arrPtr + nativeint (8 + i * 4), right)
                            Marshal.WriteInt32(arrPtr + nativeint (8 + j * 4), left)
                        else
                            let left = Js.Runtime.NetRuntime.getNamedProperty arrBits (string i)
                            let right = Js.Runtime.NetRuntime.getNamedProperty arrBits (string j)
                            Js.Runtime.NetRuntime.setNamedPropertySafe arrBits (string i) right
                            Js.Runtime.NetRuntime.setNamedPropertySafe arrBits (string j) left
                        i <- i + 1
                        j <- j - 1
                    JsVal.FromBits arrBits)

        definePrototype ObjectPrototype <|
            fun p ->
                p.Method(
                    "hasOwnProperty",
                    (fun this args ->
                        if args.Length = 0 || args.[0] = int64 jsUndefined then
                            int64 jsFalse
                        else
                            let key =
                                if (args.[0] &&& 7L) = int64 Js.Value.Tagged.Tag.Smi then
                                    string (args.[0] >>> 3)
                                else
                                    propertyKeyToInternalName args.[0]
                            if key = "length" then
                                let selfVal = JsValue.FromBits(int32 this.Bits)
                                if selfVal.IsArray || selfVal.IsString || hasOwnNamedProperty this.Bits key then
                                    int64 jsTrue
                                else
                                    int64 jsFalse
                            elif hasOwnNamedProperty this.Bits key then
                                int64 jsTrue
                            else
                                int64 jsFalse
                            ))
                p.SourceMethod(
                    "toString",
                    "(function() { if (this === undefined) return '[object Undefined]'; if (this === null) return '[object Null]'; if (Array.isArray(this)) return '[object Array]'; if (typeof this === 'function') return '[object Function]'; if (typeof this === 'string' || this instanceof String) return '[object String]'; if (typeof this === 'number' || this instanceof Number) return '[object Number]'; if (typeof this === 'boolean' || this instanceof Boolean) return '[object Boolean]'; if (isRegexValue(this)) return '[object RegExp]'; return '[object Object]'; })")

        definePrototype FunctionPrototype <|
            fun p ->
                p.Method(
                    "call",
                    (fun self args ->
                        let thisArg =
                            if args.Length > 0 then args[0]
                            else int64 Js.Value.Tagged.jsUndefined
                        let callArgs =
                            if args.Length <= 1 then [||]
                            else args.Values.[1..]
                        Compile.invokeFnApplyManaged p.Jit self.Bits thisArg (arrayValue callArgs)
                        |> Js.Runtime.NetRuntime.normalizeForwardedHeapValue))
                p.Method(
                    "apply",
                    (fun self args ->
                        let thisArg =
                            if args.Length > 0 then args[0]
                            else int64 Js.Value.Tagged.jsUndefined
                        let argsArrayBits =
                            if args.Length > 1 then args[1]
                            else arrayValue [||]
                        Compile.invokeFnApplyManaged p.Jit self.Bits thisArg argsArrayBits
                        |> Js.Runtime.NetRuntime.normalizeForwardedHeapValue))
                p.Method(
                    "bind",
                    (fun self args ->
                        let thisArg =
                            if args.Length > 0 then args.[0]
                            else int64 Js.Value.Tagged.jsUndefined
                        let boundArgs =
                            if args.Length <= 1 then [||]
                            else args.Values.[1..]
                        Compile.createManagedBoundFunctionValue p.Jit self.Bits thisArg boundArgs))

        definePrototype StringPrototype <|
            fun p ->
                let stringOfBits bits =
                    Js.Runtime.NetRuntime.valueToString
                        (JsValue.FromBits(int32 (Js.Runtime.NetRuntime.normalizeForwardedHeapValue bits)))
                let selfString (this: JsReceiver) = stringOfBits this.Bits
                let argString (args: JsArgs) idx fallback =
                    if args.Length > idx then stringOfBits args.[idx]
                    else fallback
                let argNumber (args: JsArgs) idx fallback =
                    if args.Length > idx then
                        let n = valueBitsToNumber args.[idx]
                        if Double.IsNaN n then fallback else n
                    else fallback
                let argInt (args: JsArgs) idx fallback = int (argNumber args idx (float fallback))
                let clampIndex (lo: int) (hi: int) (value: int) = Math.Max(lo, Math.Min(hi, value))
                let repeatFill (fill: string) count =
                    if count <= 0 then ""
                    else
                        let pad = if fill = "" then " " else fill
                        let mutable text = ""
                        while text.Length < count do
                            text <- text + pad
                        text.Substring(0, count)

                p.MethodV("at", fun this args ->
                    let s = selfString this
                    let raw = argInt args 0 0
                    let idx = if raw < 0 then s.Length + raw else raw
                    if idx < 0 || idx >= s.Length then JsVal.FromBits(int64 jsUndefined)
                    else JsVal.FromBits(stringValue (string s.[idx])))
                p.MethodV("charAt", fun this args ->
                    let s = selfString this
                    let idx = argInt args 0 0
                    if idx < 0 || idx >= s.Length then JsVal.FromBits(stringValue "")
                    else JsVal.FromBits(stringValue (string s.[idx])))
                p.MethodV("charCodeAt", fun this args ->
                    let s = selfString this
                    let idx = argInt args 0 0
                    if idx < 0 || idx >= s.Length then JsVal.FromBits(Compile.domFloat Double.NaN)
                    else JsVal.FromBits(int64 (mkSmi (int s.[idx]))))
                p.NativeBuiltinMethod1("normalize", "unicode_normalize")
                p.MethodV("substring", fun this args ->
                    let s = selfString this
                    let start = clampIndex 0 s.Length (argInt args 0 0)
                    let finish = clampIndex 0 s.Length (argInt args 1 s.Length)
                    let lo = Math.Min(start, finish)
                    let hi = Math.Max(start, finish)
                    JsVal.FromBits(stringValue (s.Substring(lo, hi - lo))))
                p.MethodV("slice", fun this args ->
                    let s = selfString this
                    let rawStart = argInt args 0 0
                    let rawEnd = argInt args 1 s.Length
                    let start = if rawStart < 0 then clampIndex 0 s.Length (s.Length + rawStart) else clampIndex 0 s.Length rawStart
                    let finish = if rawEnd < 0 then clampIndex 0 s.Length (s.Length + rawEnd) else clampIndex 0 s.Length rawEnd
                    let len = Math.Max(0, finish - start)
                    JsVal.FromBits(stringValue (s.Substring(start, len))))
                p.MethodV("substr", fun this args ->
                    let s = selfString this
                    let rawStart = argInt args 0 0
                    let start = if rawStart < 0 then clampIndex 0 s.Length (s.Length + rawStart) else clampIndex 0 s.Length rawStart
                    let requested = argInt args 1 (s.Length - start)
                    let len = clampIndex 0 (s.Length - start) requested
                    JsVal.FromBits(stringValue (s.Substring(start, len))))
                p.MethodV("indexOf", fun this args ->
                    let s = selfString this
                    let needle = argString args 0 "undefined"
                    let start = clampIndex 0 s.Length (argInt args 1 0)
                    JsVal.FromBits(int64 (mkSmi (s.IndexOf(needle, start, StringComparison.Ordinal)))))
                p.MethodV("lastIndexOf", fun this args ->
                    let s = selfString this
                    let needle = argString args 0 "undefined"
                    let from =
                        if args.Length > 1 then clampIndex 0 s.Length (argInt args 1 s.Length)
                        else s.Length
                    let idx =
                        if needle = "" then from
                        elif from = 0 then
                            if s.StartsWith(needle, StringComparison.Ordinal) then 0 else -1
                        else
                            let start = Math.Min(from, s.Length - 1)
                            s.LastIndexOf(needle, start, StringComparison.Ordinal)
                    JsVal.FromBits(int64 (mkSmi idx)))
                p.MethodV("toUpperCase", fun this _ ->
                    JsVal.FromBits(stringValue ((selfString this).ToUpperInvariant())))
                p.MethodV("toLowerCase", fun this _ ->
                    JsVal.FromBits(stringValue ((selfString this).ToLowerInvariant())))
                p.MethodV("trim", fun this _ ->
                    JsVal.FromBits(stringValue ((selfString this).Trim())))
                p.MethodV("trimStart", fun this _ ->
                    JsVal.FromBits(stringValue ((selfString this).TrimStart())))
                p.MethodV("trimEnd", fun this _ ->
                    JsVal.FromBits(stringValue ((selfString this).TrimEnd())))
                p.MethodV("trimLeft", fun this _ ->
                    JsVal.FromBits(stringValue ((selfString this).TrimStart())))
                p.MethodV("trimRight", fun this _ ->
                    JsVal.FromBits(stringValue ((selfString this).TrimEnd())))
                p.MethodV("startsWith", fun this args ->
                    let s = selfString this
                    let needle = argString args 0 "undefined"
                    let start = clampIndex 0 s.Length (argInt args 1 0)
                    JsVal.Bool(s.Substring(start).StartsWith(needle, StringComparison.Ordinal)))
                p.MethodV("endsWith", fun this args ->
                    let s = selfString this
                    let needle = argString args 0 "undefined"
                    let len = clampIndex 0 s.Length (argInt args 1 s.Length)
                    JsVal.Bool(s.Substring(0, len).EndsWith(needle, StringComparison.Ordinal)))
                p.MethodV("includes", fun this args ->
                    let s = selfString this
                    let needle = argString args 0 "undefined"
                    let start = clampIndex 0 s.Length (argInt args 1 0)
                    JsVal.Bool(s.IndexOf(needle, start, StringComparison.Ordinal) >= 0))
                p.NativeBuiltinMethod1("codePointAt", "method_str_codePointAt")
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
                    let replacementIsCallable = isCallableBits replacementBits
                    let callReplacement (m: Match) =
                        let callArgs = Array.zeroCreate<int64> (m.Groups.Count + 2)
                        callArgs[0] <- stringValue m.Value
                        for gi = 1 to m.Groups.Count - 1 do
                            let g = m.Groups.[gi]
                            callArgs[gi] <- if g.Success then stringValue g.Value else int64 jsUndefined
                        callArgs[m.Groups.Count] <- int64 (mkSmi m.Index)
                        callArgs[m.Groups.Count + 1] <- stringValue self
                        let resultBits =
                            invokeMethod p.Jit replacementBits (int64 jsUndefined) callArgs
                            |> Js.Runtime.NetRuntime.normalizeForwardedHeapValue
                        Js.Runtime.NetRuntime.valueToString (JsValue.FromBits(int32 resultBits))
                    let mapReplacement (m: Match) =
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
                            let evaluator =
                                MatchEvaluator(fun m ->
                                    if replacementIsCallable then callReplacement m
                                    else mapReplacement m)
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
                                let replacementText =
                                    if replacementIsCallable then
                                        let callArgs =
                                            [| stringValue searchText
                                               int64 (mkSmi pos)
                                               stringValue self |]
                                        let resultBits =
                                            invokeMethod p.Jit replacementBits (int64 jsUndefined) callArgs
                                            |> Js.Runtime.NetRuntime.normalizeForwardedHeapValue
                                        Js.Runtime.NetRuntime.valueToString (JsValue.FromBits(int32 resultBits))
                                    else
                                        replacementText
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
                                    let values = ResizeArray<int64>()
                                    for m in ms do
                                        values.Add(stringValue m.Value)
                                    Marshal.WriteInt32(ptr + 4n, 0)
                                    JsVal.FromBits (arrayValue (values.ToArray()))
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
                p.MethodV("concat", fun this args ->
                    let mutable self = Js.Runtime.NetRuntime.valueToString (JsValue.FromBits(int32 this.Bits))
                    for i = 0 to args.Length - 1 do
                        self <- self + Js.Runtime.NetRuntime.valueToString (JsValue.FromBits(int32 args[i]))
                    JsVal.FromBits(stringValue self))
                p.MethodV("repeat", fun this args ->
                    let s = selfString this
                    let count = Math.Max(0, argInt args 0 0)
                    JsVal.FromBits(stringValue (String.Concat(Array.create count s))))
                p.MethodV("padStart", fun this args ->
                    let s = selfString this
                    let targetLen = Math.Max(0, argInt args 0 0)
                    let fill = argString args 1 " "
                    let missing = targetLen - s.Length
                    JsVal.FromBits(stringValue (repeatFill fill missing + s)))
                p.MethodV("padEnd", fun this args ->
                    let s = selfString this
                    let targetLen = Math.Max(0, argInt args 0 0)
                    let fill = argString args 1 " "
                    let missing = targetLen - s.Length
                    JsVal.FromBits(stringValue (s + repeatFill fill missing)))
                p.MethodV("split", fun this args -> JsVal.FromBits(managedStringSplitBits this.Bits args.Values))

        definePrototype RegExpPrototype <|
            fun p ->
                p.MethodV("test", fun this args ->
                    let input =
                        if args.Length > 0 then
                            Js.Runtime.NetRuntime.valueToString
                                (JsValue.FromBits(int32 (Js.Runtime.NetRuntime.normalizeForwardedHeapValue args.[0])))
                        else
                            ""
                    match tryGetRegexState (Js.Runtime.NetRuntime.normalizeForwardedHeapValue this.Bits) with
                    | Some(ptr, source, flags) ->
                        let isGlobal = (flags &&& 1) <> 0
                        let fromPos = if isGlobal then max 0 (Marshal.ReadInt32(ptr + 4n)) else 0
                        let regex = createRegexForFlags source flags
                        let m = regex.Match(input, min fromPos input.Length)
                        if m.Success then
                            if isGlobal then Marshal.WriteInt32(ptr + 4n, m.Index + m.Length)
                            JsVal.FromBits(int64 jsTrue)
                        else
                            if isGlobal then Marshal.WriteInt32(ptr + 4n, 0)
                            JsVal.FromBits(int64 jsFalse)
                    | None ->
                        JsVal.FromBits(int64 jsFalse))
                p.MethodV("exec", fun this args ->
                    let input =
                        if args.Length > 0 then
                            Js.Runtime.NetRuntime.valueToString
                                (JsValue.FromBits(int32 (Js.Runtime.NetRuntime.normalizeForwardedHeapValue args.[0])))
                        else
                            ""
                    match tryGetRegexState (Js.Runtime.NetRuntime.normalizeForwardedHeapValue this.Bits) with
                    | Some(ptr, source, flags) ->
                        let isGlobal = (flags &&& 1) <> 0
                        let fromPos = if isGlobal then max 0 (Marshal.ReadInt32(ptr + 4n)) else 0
                        let regex = createRegexForFlags source flags
                        let m = regex.Match(input, min fromPos input.Length)
                        if m.Success then
                            if isGlobal then Marshal.WriteInt32(ptr + 4n, m.Index + m.Length)
                            JsVal.FromBits(buildRegexMatchArray input m)
                        else
                            if isGlobal then Marshal.WriteInt32(ptr + 4n, 0)
                            JsVal.FromBits(int64 jsNull)
                    | None ->
                        JsVal.FromBits(int64 jsNull))

        definePrototype NumberPrototype <|
            fun p ->
                p.MethodV("toString", fun this args ->
                    let nBits = numberPrimitiveBits this.Bits
                    let radix = args.Value(0)
                    let numberText () =
                        Js.Runtime.NetRuntime.valueToString (JsValue.FromBits(int32 nBits))
                    if radix.IsUndefined then
                        JsVal.FromBits(stringValue (numberText()))
                    else
                        let radixInt = radix.AsInt()
                        if radixInt < 2 || radixInt > 36 then
                            raise (System.Exception("RangeError: radix must be between 2 and 36"))
                        elif radixInt = 10 then
                            JsVal.FromBits(stringValue (numberText()))
                        else
                            let n = valueBitsToNumber nBits
                            if Double.IsNaN n || Double.IsInfinity n || Math.Truncate n <> n then
                                JsVal.FromBits(stringValue (numberText()))
                            else
                                JsVal.FromBits(stringValue (Convert.ToString(int64 n, radixInt))))
                p.MethodV("toLocaleString", fun this _ ->
                    let nBits = numberPrimitiveBits this.Bits
                    JsVal.FromBits(stringValue (Js.Runtime.NetRuntime.valueToString (JsValue.FromBits(int32 nBits)))))
                p.MethodV("toFixed", fun this args ->
                    let n = valueBitsToNumber this.Bits
                    let digits =
                        if args.Length > 0 then
                            let raw = args.Value(0).AsInt()
                            if raw < 0 then 0 elif raw > 20 then 20 else raw
                        else
                            0
                    let text = n.ToString("F" + string digits, System.Globalization.CultureInfo.InvariantCulture)
                    JsVal.FromBits(stringValue text))
                p.MethodV("valueOf", fun this _ ->
                    JsVal.FromBits(numberPrimitiveBits this.Bits))

        definePrototype BooleanPrototype <|
            fun p ->
                p.SourceMethod("toString", "(function() { return this ? 'true' : 'false'; })")
                p.SourceMethod("valueOf", "(function() { return !!this; })")

        definePrototype (GlobalBinding "Object") <|
            fun p ->
                let objectArg (args: JsArgs) =
                    args.Value(0).Bits |> Js.Runtime.NetRuntime.normalizeForwardedHeapValue
                let enumerableKeysOf objBits =
                    if objBits = int64 jsNull || objBits = int64 jsUndefined || objBits = 0L then
                        [||]
                    else
                        Js.Runtime.NetRuntime.enumerateEnumerableKeys objBits
                        |> Array.map Js.Runtime.NetRuntime.normalizeForwardedHeapValue
                p.MethodV("keys", fun _this args ->
                    objectArg args
                    |> enumerableKeysOf
                    |> arrayValue
                    |> JsVal.FromBits)
                p.MethodV("values", fun _this args ->
                    let objBits = objectArg args
                    let keys = enumerableKeysOf objBits
                    let values =
                        keys
                        |> Array.map (fun keyBits ->
                            let keyStr = Js.Runtime.NetRuntime.valueToString (JsValue.FromBits(int32 keyBits))
                            Js.Runtime.NetRuntime.getNamedProperty objBits keyStr
                            |> Js.Runtime.NetRuntime.normalizeForwardedHeapValue)
                    arrayValue values |> JsVal.FromBits)
                p.MethodV("entries", fun _this args ->
                    let objBits = objectArg args
                    let keys = enumerableKeysOf objBits
                    let rootStart = Js.Runtime.NetRuntime.pushTemporaryRoots (Array.create keys.Length (int64 jsUndefined))
                    try
                        for i = 0 to keys.Length - 1 do
                            let keyBits = keys.[i]
                            let keyStr = Js.Runtime.NetRuntime.valueToString (JsValue.FromBits(int32 keyBits))
                            let valueBits =
                                Js.Runtime.NetRuntime.getNamedProperty objBits keyStr
                                |> Js.Runtime.NetRuntime.normalizeForwardedHeapValue
                            Js.Runtime.NetRuntime.writeTemporaryRoot (rootStart + i) (arrayValue [| keyBits; valueBits |])
                        Js.Runtime.NetRuntime.readTemporaryRoots rootStart keys.Length
                        |> arrayValue
                        |> JsVal.FromBits
                    finally
                        Js.Runtime.NetRuntime.popTemporaryRoots rootStart)
                p.MethodV("assign", fun _this args ->
                    let targetObj =
                        args.Value(0).Bits
                        |> Js.Runtime.NetRuntime.normalizeForwardedHeapValue
                    if targetObj = int64 jsNull || targetObj = int64 jsUndefined then
                        raise (System.Exception("TypeError: Cannot convert undefined or null to object"))
                    let mutable sourceIdx = 1
                    while sourceIdx < args.Length do
                        let sourceObj =
                            args.Value(sourceIdx).Bits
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
                    JsVal.FromBits targetObj)
                p.MethodV("defineProperty", fun _this args ->
                    let targetBits = args.Value(0).Bits |> Js.Runtime.NetRuntime.normalizeForwardedHeapValue
                    let propBits = args.Value(1).Bits |> Js.Runtime.NetRuntime.normalizeForwardedHeapValue
                    let descBits = args.Value(2).Bits |> Js.Runtime.NetRuntime.normalizeForwardedHeapValue
                    if System.Environment.GetEnvironmentVariable("JS_TRACE_OBJECT_DEFINE_PROPERTY_LIVE") = "1" then
                        eprintfn "[object.defineProperty.live] this=0x%X argc=%d obj=0x%X prop=0x%X desc=0x%X"
                            _this.Bits args.Length targetBits propBits descBits
                    JsVal.FromBits(applyDefinePropertyDirect targetBits propBits descBits))
                p.MethodV("defineProperties", fun _this args ->
                    let objBits = args.Value(0).Bits
                    let propsBits = args.Value(1).Bits
                    if objBits = int64 jsNull || objBits = int64 jsUndefined then
                        raise (System.Exception("TypeError: Cannot convert undefined or null to object"))
                    if propsBits <> int64 jsUndefined && propsBits <> int64 jsNull then
                        let propsVal = JsValue.FromBits(int32 propsBits)
                        if propsVal.IsObject || propsVal.IsFunction then
                            let keys = Js.Runtime.NetRuntime.enumerateEnumerableKeys propsBits
                            for keyBits in keys do
                                let keyBits = Js.Runtime.NetRuntime.normalizeForwardedHeapValue keyBits
                                let keyStr = Js.Runtime.NetRuntime.valueToString (JsValue.FromBits(int32 keyBits))
                                let descBits = Js.Runtime.NetRuntime.getNamedProperty propsBits keyStr
                                applyDefinePropertyDirect objBits keyBits descBits |> ignore
                    JsVal.FromBits(objBits))
                p.MethodV("getPrototypeOf", fun _this args ->
                    let targetBits = args.Value(0).Bits |> Js.Runtime.NetRuntime.normalizeForwardedHeapValue
                    JsVal.FromBits(tryGetDirectPrototypeBits targetBits |> Option.defaultValue (int64 jsNull)))
                p.NativeBuiltinFunction2("setPrototypeOf", "js_object_set_prototype_static")
                p.MethodV("create", fun this args ->
                    let protoBits = args.Value(0).Bits
                    let propsBits = args.Value(1).Bits
                    JsVal.FromBits(applyObjectCreate this.Bits protoBits propsBits))
                p.MethodV("getOwnPropertyDescriptor", fun _this args ->
                    let objectProtoBits = readCtx64 (int ContextOffsets.ObjectProtoAddr)
                    let targetBits = args.Value(0).Bits |> Js.Runtime.NetRuntime.normalizeForwardedHeapValue
                    let propBits = args.Value(1).Bits |> Js.Runtime.NetRuntime.normalizeForwardedHeapValue
                    JsVal.FromBits(applyGetOwnPropertyDescriptorDirect objectProtoBits targetBits propBits))
                p.MethodV("getOwnPropertySymbols", fun this args ->
                    JsVal.FromBits(objectGetOwnPropertySymbolsImpl this.Bits args.Values))
                p.MethodV("getOwnPropertyNames", fun _this args ->
                    objectArg args
                    |> enumerableKeysOf
                    |> arrayValue
                    |> JsVal.FromBits)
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
                p.JsMethodCode("fromEntries", Compile.compileJsObjectFromEntriesMethodAdapter)
                p.NativeBuiltinFunction2("is", "js_same_value")
                p.MethodV("preventExtensions", fun _this args ->
                    let objBits = args.Value(0).Bits
                    if isObjectLikeValueBits objBits then
                        setHiddenObjectFlag objBits Js.Runtime.NetRuntime.HiddenSlot.ObjectNonExtensible (int64 jsTrue)
                    JsVal.FromBits(objBits))
                p.MethodV("isExtensible", fun _this args ->
                    let objBits = args.Value(0).Bits
                    let nonExtensibleBits = getHiddenObjectFlag objBits Js.Runtime.NetRuntime.HiddenSlot.ObjectNonExtensible
                    JsVal.FromBits(if nonExtensibleBits <> 0L && nonExtensibleBits <> int64 jsUndefined && nonExtensibleBits <> int64 jsFalse then int64 jsFalse else int64 jsTrue))
                p.JsMethodCode("hasOwn", Compile.compileJsObjectHasOwnMethodAdapter)

let reinstallRegisteredPrototypesAfterReset (jit: Js.Asm.Jit.JitCompiler) =
    installRegisteredPrototypes jit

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
    publishGlobal "runtimeDefinerProto" proto
    publishGlobal "runtimeDefinerObj" obj
    (proto, obj)
