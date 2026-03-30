/// Declarative runtime-side object/prototype builder.
///
/// This is a small managed API for defining JS objects, prototypes, and
/// constructor/prototype links without going through JS prelude code.
module Js.Runtime.ObjectDef

open System
open System.Runtime.InteropServices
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

let private actualTargetPtr (objBits: int64) =
    let ptr = objectPtrFromVal objBits
    let headerTag = int64 (Marshal.ReadInt32(ptr)) &&& 0xFFL
    if headerTag = int64 HeapTag.Function then
        let companionRaw = int64 (Marshal.ReadInt32(ptr + 8n))
        if (companionRaw &&& Tag.Mask) = Tag.Heap && companionRaw <> 0L then
            objectPtrFromVal companionRaw
        else
            ptr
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

let private setPrototypeNative (objBits: int64) (protoBits: int64) =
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

let private setPropertyFlagsNative (objBits: int64) (propertyName: string) (flags: PropertyFlags) =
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

    let rawFlagBits = PropertyFlags.rawDescriptorBits flags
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

let private defineObjectInternal (spec: ObjectSpec) =
    syncHeapFromContext ()
    let heapBase = Heap.get().FromSpaceBase()
    let initialSlots =
        spec.SlotCapacity
        |> Option.defaultValue (max 8 (spec.Properties.Length + 2))
    let ptr = Heap.get().AllocObject(initialSlots)
    let bits = int64 (int32 (int64 ptr - int64 heapBase))
    match spec.Prototype with
    | Some protoBits -> setPrototypeNative bits protoBits
    | None -> ()
    for prop in spec.Properties do
        NetRuntime.setPropertyNative (actualTargetPtr bits) prop.Name (int32 prop.Value)
        setPropertyFlagsNative bits prop.Name prop.Flags
    syncAllocPtrToContext ()
    bits

let defineObjectRaw (spec: ObjectSpec) =
    defineObjectInternal spec

let definePrototypeRaw (spec: ObjectSpec) =
    defineObjectInternal spec

let defineProperty (targetBits: int64) (property: PropertySpec) =
    syncHeapFromContext ()
    NetRuntime.setPropertyNative (actualTargetPtr targetBits) property.Name (int32 property.Value)
    setPropertyFlagsNative targetBits property.Name property.Flags
    syncAllocPtrToContext ()

let defineProperties (targetBits: int64) (properties: PropertySpec list) =
    for property in properties do
        defineProperty targetBits property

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
    let func = Compile.compileWithFunctions jit source
    Compile.runWithHeap func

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

let linkConstructorAndPrototype (ctorBits: int64) (protoBits: int64) =
    NetRuntime.setPropertyNative (actualTargetPtr ctorBits) "prototype" (int32 protoBits)
    setPropertyFlagsNative ctorBits "prototype" PropertyFlags.method_
    NetRuntime.setPropertyNative (actualTargetPtr protoBits) "constructor" (int32 ctorBits)
    setPropertyFlagsNative protoBits "constructor" PropertyFlags.method_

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
    syncHeapFromContext ()
    let heap = Heap.get()
    let heapBase = heap.FromSpaceBase()
    let len = items.Length
    let ptr = heap.AllocRaw(8 + len * 4)
    let header = 4 ||| (0x42 <<< 8) ||| (len <<< 16)
    Marshal.WriteInt32(ptr, header)
    Marshal.WriteInt32(ptr + 4n, 0)
    let mutable i = 0
    while i < len do
        Marshal.WriteInt32(ptr + nativeint (8 + i * 4), int32 items.[i])
        i <- i + 1
    let bits = int64 (int32 (int64 ptr - int64 heapBase))
    syncAllocPtrToContext ()
    bits

let arrayPushValue (arrBits: int64) (valueBits: int64) =
    if System.Environment.GetEnvironmentVariable("JS_BASELINE_RUNTIME_EXEC_TRACE_PUSH") = "1" then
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
    else
        Marshal.WriteInt32(writePos, int32 valueBits)
        Marshal.WriteInt32(arrPtr, (oldHeader &&& 0xFFFF) ||| (newLen <<< 16))
        heap.SyncWithJitAllocPtr(alignedEnd)

    syncAllocPtrToContext ()
    int64 (mkSmi newLen)

let invokeMethod (jit: Js.Asm.Jit.JitCompiler) (fnBits: int64) (thisBits: int64) (args: int64 array) =
    let argsArrayBits = arrayValue args
    Compile.invokeFnApplyManaged jit fnBits thisBits argsArrayBits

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
        JsVal.FromBits (Compile.invokeMethodArrPopManaged jit bits)
    member _.Shift() =
        JsVal.FromBits (Compile.invokeMethodArrShiftManaged jit bits)
    member _.Unshift(valueBits: int64) =
        JsVal.FromBits (Compile.invokeMethodArrUnshiftManaged jit bits valueBits)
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
    defineMethodValueFromSource jit source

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
    publishGlobal "Object" objectCtor

    let arrayCtor =
        defineConstructorValueFromSource jit "(function Array() { if (arguments.length === 1 && typeof arguments[0] === 'number') { var a = []; a.length = arguments[0]; return a; } var a = []; for (var i = 0; i < arguments.length; i++) a[i] = arguments[i]; return a; })"
    setPrototypeBits arrayCtor functionProto
    linkConstructorAndPrototype arrayCtor arrayProto
    publishGlobal "Array" arrayCtor

    let functionCtor =
        defineConstructorValueFromSource jit "(function Function() { var args = []; for (var i = 0; i < arguments.length; i++) args.push(arguments[i] !== undefined ? '' + arguments[i] : ''); if (args.length === 0) args.push(''); return __dynCompileNative(args); })"
    setPrototypeBits functionCtor functionProto
    linkConstructorAndPrototype functionCtor functionProto
    publishGlobal "Function" functionCtor

    let stringCtor =
        defineConstructorValueFromSource jit "(function String(x) { if (arguments.length === 0) return ''; return '' + x; })"
    setPrototypeBits stringCtor functionProto
    linkConstructorAndPrototype stringCtor stringProto
    publishGlobal "String" stringCtor

    let numberCtor =
        defineConstructorValueFromSource jit "(function Number(x) { if (arguments.length === 0) return 0; return +x; })"
    setPrototypeBits numberCtor functionProto
    linkConstructorAndPrototype numberCtor numberProto
    publishGlobal "Number" numberCtor

    let booleanCtor =
        defineConstructorValueFromSource jit "(function Boolean(x) { return !!x; })"
    setPrototypeBits booleanCtor functionProto
    linkConstructorAndPrototype booleanCtor booleanProto
    publishGlobal "Boolean" booleanCtor

    let regexpCtor =
        defineConstructorValueFromSource jit "(function RegExp(pattern, flags) { if (flags === undefined) flags = ''; return __regexCompile(pattern, flags); })"
    setPrototypeBits regexpCtor functionProto
    linkConstructorAndPrototype regexpCtor regexpProto
    publishGlobal "RegExp" regexpCtor

    let dateCtor =
        defineConstructorValueFromSource jit "(function Date(a, b, c, d, e, f, g) { var obj = {}; obj.__proto__ = __DateProto; if (a === undefined) { obj.__ts = __dateNowNative(); } else if (typeof a === 'string') { obj.__ts = __dateNowNative(); } else if (b !== undefined) { var year = a; var month = b; var dy = c !== undefined ? c : 1; var hr = d !== undefined ? d : 0; var mn = e !== undefined ? e : 0; var sc = f !== undefined ? f : 0; var ms = g !== undefined ? g : 0; var days = 0; for (var yi = 1970; yi < year; yi++) { var isLeap = (yi % 4 === 0 && yi % 100 !== 0) || (yi % 400 === 0); days = days + (isLeap ? 366 : 365); } var isLeapY = (year % 4 === 0 && year % 100 !== 0) || (year % 400 === 0); var dim = [31, isLeapY ? 29 : 28, 31, 30, 31, 30, 31, 31, 30, 31, 30, 31]; for (var mi = 0; mi < month; mi++) days = days + dim[mi]; days = days + dy - 1; obj.__ts = days * 86400000 + hr * 3600000 + mn * 60000 + sc * 1000 + ms; } else { obj.__ts = a; } return obj; })"
    setPrototypeBits dateCtor functionProto
    linkConstructorAndPrototype dateCtor dateProto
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
    publishGlobal "__regexExecFrom" (defineBuiltinFunctionValue3 jit "regex_exec_from")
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
    publishGlobal "__strSplit" (defineBuiltinFunctionValue2 jit "method_str_split")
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

    let symbolCtor =
        defineConstructorValueFromSource jit """((function() { var __symbolRegistry = {}; var __SymbolProto = { toString: function() { var d = this.description; if (d === undefined) return 'Symbol()'; return 'Symbol(' + d + ')'; }, valueOf: function() { return this; } }; var Symbol = function Symbol(description) { var sym = __symbolAlloc(); if (description !== undefined) sym.description = '' + description; else sym.description = undefined; sym.__proto__ = __SymbolProto; return sym; }; Symbol.iterator = __symbolWellKnown(1); Symbol.toPrimitive = __symbolWellKnown(2); Symbol.toStringTag = __symbolWellKnown(3); Symbol.hasInstance = __symbolWellKnown(4); Symbol.for = function(key) { key = '' + key; if (__symbolRegistry[key] !== undefined) return __symbolRegistry[key]; var s = Symbol(key); __symbolRegistry[key] = s; return s; }; Symbol.keyFor = function(sym) { var keys = Object.keys(__symbolRegistry); for (var i = 0; i < keys.length; i++) if (__symbolRegistry[keys[i]] === sym) return keys[i]; return undefined; }; Symbol.prototype = __SymbolProto; this.__SymbolProto = __SymbolProto; return Symbol; })())"""
    setPrototypeBits symbolCtor functionProto
    publishGlobal "Symbol" symbolCtor

    let jsonObj =
        defineMethodValueFromSource jit """((function() { return { stringify: function(x, replacer, space) { if (replacer === undefined && space === undefined && (x === null || (typeof x !== 'object' && typeof x !== 'function'))) return __jsonStringifyNative(x); var indent = ''; if (typeof space === 'number') { for (var si = 0; si < space; si++) indent = indent + ' '; } else if (typeof space === 'string') { indent = space; } var allowedKeys = null; if (Array.isArray(replacer)) { allowedKeys = {}; for (var ri = 0; ri < replacer.length; ri++) allowedKeys[replacer[ri]] = true; } var seen = []; function ser(key, val, depth) { if (val !== null && typeof val === 'object' && typeof val.toJSON === 'function') val = val.toJSON(key); if (typeof replacer === 'function') val = replacer(key, val); if (val === undefined || typeof val === 'function') return undefined; if (val === null) return 'null'; if (typeof val === 'boolean') return val ? 'true' : 'false'; if (typeof val === 'number') return '' + val; if (typeof val === 'string') return '\"' + val.replace(/\\\\/g, '\\\\\\\\').replace(/\"/g, '\\\\\"').replace(/\\n/g, '\\\\n').replace(/\\r/g, '\\\\r').replace(/\\t/g, '\\\\t') + '\"'; if (Array.isArray(val)) { for (var ci = 0; ci < seen.length; ci++) if (seen[ci] === val) throw new TypeError('Converting circular structure to JSON'); seen.push(val); if (val.length === 0) { seen.pop(); return '[]'; } var parts = []; for (var i = 0; i < val.length; i++) { var item = ser('' + i, val[i], depth + 1); parts.push(item === undefined ? 'null' : item); } seen.pop(); if (indent) { var pad = ''; for (var pi = 0; pi < depth + 1; pi++) pad = pad + indent; var pad0 = ''; for (var pj = 0; pj < depth; pj++) pad0 = pad0 + indent; return '[\\n' + pad + parts.join(',\\n' + pad) + '\\n' + pad0 + ']'; } return '[' + parts.join(',') + ']'; } if (typeof val === 'object') { for (var cj = 0; cj < seen.length; cj++) if (seen[cj] === val) throw new TypeError('Converting circular structure to JSON'); seen.push(val); var keys = allowedKeys !== null ? replacer : Object.keys(val); if (keys.length === 0) { seen.pop(); return '{}'; } var entries = []; for (var ki = 0; ki < keys.length; ki++) { if (!(keys[ki] in val)) continue; var v = ser(keys[ki], val[keys[ki]], depth + 1); if (v !== undefined) entries.push('\"' + keys[ki] + '\":' + (indent ? ' ' : '') + v); } seen.pop(); if (entries.length === 0) return '{}'; if (indent) { var pad2 = ''; for (var pk = 0; pk < depth + 1; pk++) pad2 = pad2 + indent; var pad3 = ''; for (var pl = 0; pl < depth; pl++) pad3 = pad3 + indent; return '{\\n' + pad2 + entries.join(',\\n' + pad2) + '\\n' + pad3 + '}'; } return '{' + entries.join(',') + '}'; } return undefined; } return ser('', x, 0); }, parse: function(s, reviver) { var pos = 0; var len = s.length; function skipWs() { while (pos < len) { var c = s.charCodeAt(pos); if (c === 32 || c === 9 || c === 10 || c === 13) pos = pos + 1; else return; } } function parseValue() { skipWs(); if (pos >= len) throw new SyntaxError('Unexpected end of JSON input'); var c = s.charCodeAt(pos); if (c === 123) return parseObject(); if (c === 91) return parseArray(); if (c === 34) return parseString(); if (c === 116 && s.substring(pos, pos + 4) === 'true') { pos = pos + 4; return true; } if (c === 102 && s.substring(pos, pos + 5) === 'false') { pos = pos + 5; return false; } if (c === 110 && s.substring(pos, pos + 4) === 'null') { pos = pos + 4; return null; } if (c === 45 || (c >= 48 && c <= 57)) return parseNumber(); throw new SyntaxError('Unexpected token ' + s.charAt(pos) + ' in JSON'); } function parseString() { pos = pos + 1; var result = ''; while (pos < len) { var c = s.charCodeAt(pos); if (c === 34) { pos = pos + 1; return result; } if (c === 92) { pos = pos + 1; var esc = s.charCodeAt(pos); if (esc === 110) result = result + '\\n'; else if (esc === 116) result = result + '\\t'; else if (esc === 114) result = result + '\\r'; else if (esc === 92) result = result + '\\\\'; else if (esc === 34) result = result + '\"'; else if (esc === 47) result = result + '/'; else if (esc === 117) { var hex = s.substring(pos + 1, pos + 5); result = result + String.fromCharCode(parseInt(hex, 16)); pos = pos + 4; } else result = result + s.charAt(pos); pos = pos + 1; } else { result = result + s.charAt(pos); pos = pos + 1; } } return result; } function parseNumber() { var neg = false; if (s.charCodeAt(pos) === 45) { neg = true; pos = pos + 1; } var intPart = 0; while (pos < len && s.charCodeAt(pos) >= 48 && s.charCodeAt(pos) <= 57) { intPart = intPart * 10 + (s.charCodeAt(pos) - 48); pos = pos + 1; } if (pos < len && s.charCodeAt(pos) === 46) { pos = pos + 1; var mantissa = intPart; var divisor = 1; while (pos < len && s.charCodeAt(pos) >= 48 && s.charCodeAt(pos) <= 57) { mantissa = mantissa * 10 + (s.charCodeAt(pos) - 48); divisor = divisor * 10; pos = pos + 1; } var result = mantissa / divisor; if (neg) result = 0 - result; return result; } if (neg) intPart = 0 - intPart; return intPart; } function parseArray() { pos = pos + 1; skipWs(); var arr = []; if (pos < len && s.charCodeAt(pos) === 93) { pos = pos + 1; return arr; } while (pos < len) { arr.push(parseValue()); skipWs(); if (pos < len && s.charCodeAt(pos) === 44) pos = pos + 1; else break; } skipWs(); if (pos < len && s.charCodeAt(pos) === 93) pos = pos + 1; return arr; } function parseObject() { pos = pos + 1; skipWs(); var obj = {}; if (pos < len && s.charCodeAt(pos) === 125) { pos = pos + 1; return obj; } while (pos < len) { skipWs(); var key = parseString(); skipWs(); if (pos < len && s.charCodeAt(pos) === 58) pos = pos + 1; obj[key] = parseValue(); skipWs(); if (pos < len && s.charCodeAt(pos) === 44) pos = pos + 1; else break; } skipWs(); if (pos < len && s.charCodeAt(pos) === 125) pos = pos + 1; return obj; } var result = parseValue(); if (typeof reviver === 'function') { function walk(holder, key) { var val = holder[key]; if (val !== null && typeof val === 'object') { if (Array.isArray(val)) { for (var wi = 0; wi < val.length; wi++) { var newVal = walk(val, '' + wi); if (newVal === undefined) delete val[wi]; else val[wi] = newVal; } } else { var wks = Object.keys(val); for (var wj = 0; wj < wks.length; wj++) { var nv = walk(val, wks[wj]); if (nv === undefined) delete val[wks[wj]]; else val[wks[wj]] = nv; } } } return reviver(key, val); } var wrapper = {'': result}; result = walk(wrapper, ''); } return result; } }; })())"""
    publishGlobal "JSON" jsonObj

    let promiseCtor =
        defineConstructorValueFromSource jit """((function() { var _PromProto = {}; function _promRes(p, value) { if (p.__state !== 1) return; if (value !== null && value !== undefined && typeof value === 'object' && value.__state !== undefined) { if (value.__state === 0) { _promRes(p, value.__value); return; } if (value.__state === 2) { _promRej(p, value.__value); return; } if (value.__children === undefined) value.__children = []; p.__onFulfilled = undefined; p.__onRejected = undefined; value.__children.push(p); return; } p.__state = 0; p.__value = value; var children = p.__children; if (children !== undefined) { for (var ci = 0; ci < children.length; ci++) { var ch = children[ci]; var onF = ch.__onFulfilled; if (typeof onF === 'function') { try { _promRes(ch, onF(value)); } catch(e) { _promRej(ch, e); } } else _promRes(ch, value); } } } function _promRej(p, reason) { if (p.__state !== 1) return; p.__state = 2; p.__value = reason; var children = p.__children; if (children !== undefined) { for (var ci = 0; ci < children.length; ci++) { var ch = children[ci]; var onR = ch.__onRejected; if (typeof onR === 'function') { try { _promRes(ch, onR(reason)); } catch(e) { _promRej(ch, e); } } else _promRej(ch, reason); } } } _PromProto.then = function(onFulfilled, onRejected) { var self = this; var child = {__state: 1, __value: undefined, __children: undefined, __onFulfilled: onFulfilled, __onRejected: onRejected}; child.__proto__ = _PromProto; var state = self.__state; if (state === 0) { __microtaskEnqueue(function() { var val = self.__value; if (typeof onFulfilled === 'function') { try { _promRes(child, onFulfilled(val)); } catch(e) { _promRej(child, e); } } else _promRes(child, val); }); } if (state === 2) { __microtaskEnqueue(function() { var reason = self.__value; if (typeof onRejected === 'function') { try { _promRes(child, onRejected(reason)); } catch(e) { _promRej(child, e); } } else _promRej(child, reason); }); } if (state === 1) { if (self.__children === undefined) self.__children = []; self.__children.push(child); } return child; }; _PromProto.catch = function(onRejected) { return this.then(undefined, onRejected); }; _PromProto.finally = function(onFinally) { var self = this; return self.then(function(v) { if (typeof onFinally === 'function') onFinally(); return v; }, function(r) { if (typeof onFinally === 'function') onFinally(); throw r; }); }; var _makePromResolveCb = function(p) { return function(v) { _promRes(p, v); }; }; var _makePromRejectCb = function(p) { return function(r) { _promRej(p, r); }; }; var Promise = function Promise(executor) { var p = {__state: 1, __value: undefined, __children: undefined, __onFulfilled: undefined, __onRejected: undefined}; p.__proto__ = _PromProto; if (typeof executor === 'function') executor(_makePromResolveCb(p), _makePromRejectCb(p)); return p; }; Promise.resolve = function(value) { var p = {__state: 0, __value: value, __children: undefined, __onFulfilled: undefined, __onRejected: undefined}; p.__proto__ = _PromProto; return p; }; Promise.reject = function(reason) { var p = {__state: 2, __value: reason, __children: undefined, __onFulfilled: undefined, __onRejected: undefined}; p.__proto__ = _PromProto; return p; }; Promise.all = function(promises) { var results = []; var count = promises.length; var resolved = 0; var child = {__state: 1, __value: undefined, __children: undefined, __onFulfilled: undefined, __onRejected: undefined}; child.__proto__ = _PromProto; if (count === 0) { _promRes(child, results); return child; } for (var i = 0; i < count; i++) { var p = promises[i]; if (p !== null && p !== undefined && typeof p === 'object' && p.__state !== undefined) { if (p.__state === 0) { results.push(p.__value); resolved = resolved + 1; } else if (p.__state === 2) { _promRej(child, p.__value); return child; } else { results.push(undefined); if (p.__children === undefined) p.__children = []; p.__children.push(child); } } else { results.push(p); resolved = resolved + 1; } } if (resolved === count) _promRes(child, results); return child; }; Promise.race = function(promises) { var child = {__state: 1, __value: undefined, __children: undefined, __onFulfilled: undefined, __onRejected: undefined}; child.__proto__ = _PromProto; for (var i = 0; i < promises.length; i++) { var p = promises[i]; if (p !== null && p !== undefined && typeof p === 'object' && p.__state !== undefined) { if (p.__state === 0) { _promRes(child, p.__value); return child; } if (p.__state === 2) { _promRej(child, p.__value); return child; } if (p.__children === undefined) p.__children = []; p.__children.push(child); } else { _promRes(child, p); return child; } } return child; }; Promise.allSettled = function(promises) { var results = []; var count = promises.length; if (count === 0) return Promise.resolve(results); for (var i = 0; i < count; i++) { var p = promises[i]; if (p !== null && p !== undefined && typeof p === 'object' && p.__state !== undefined) { if (p.__state === 0) results.push({status: 'fulfilled', value: p.__value}); else if (p.__state === 2) results.push({status: 'rejected', reason: p.__value}); else results.push({status: 'pending'}); } else results.push({status: 'fulfilled', value: p}); } return Promise.resolve(results); }; Promise.any = function(promises) { var count = promises.length; if (count === 0) return Promise.reject(new TypeError('All promises were rejected')); for (var i = 0; i < count; i++) { var p = promises[i]; if (p !== null && p !== undefined && typeof p === 'object' && p.__state !== undefined) { if (p.__state === 0) return Promise.resolve(p.__value); } else return Promise.resolve(p); } return Promise.reject(new TypeError('All promises were rejected')); }; Promise.prototype = _PromProto; this._PromProto = _PromProto; this._promRes = _promRes; this._promRej = _promRej; this._promResolveCb = _makePromResolveCb; this._promRejectCb = _makePromRejectCb; this._pendingPromise = undefined; this.__awaitSync = function(v) { if (v !== null && v !== undefined && typeof v === 'object' && v.__state !== undefined) { if (v.__state === 0) return v.__value; if (v.__state === 2) throw v.__value; return undefined; } return v; }; return Promise; })())"""
    setPrototypeBits promiseCtor functionProto
    publishGlobal "Promise" promiseCtor

    ignore (defineConstructorValueFromSource jit """((function() { function Error(msg) { var self = (this instanceof Error) ? this : Object.create(Error.prototype); self.name = 'Error'; self.message = msg !== undefined ? msg : ''; self.stack = ''; return self; } function TypeError(msg) { var self = (this instanceof TypeError) ? this : Object.create(TypeError.prototype); self.name = 'TypeError'; self.message = msg !== undefined ? msg : ''; self.stack = ''; return self; } TypeError.prototype = Object.create(Error.prototype); TypeError.prototype.constructor = TypeError; function RangeError(msg) { var self = (this instanceof RangeError) ? this : Object.create(RangeError.prototype); self.name = 'RangeError'; self.message = msg !== undefined ? msg : ''; self.stack = ''; return self; } RangeError.prototype = Object.create(Error.prototype); RangeError.prototype.constructor = RangeError; function SyntaxError(msg) { var self = (this instanceof SyntaxError) ? this : Object.create(SyntaxError.prototype); self.name = 'SyntaxError'; self.message = msg !== undefined ? msg : ''; self.stack = ''; return self; } SyntaxError.prototype = Object.create(Error.prototype); SyntaxError.prototype.constructor = SyntaxError; function ReferenceError(msg) { var self = (this instanceof ReferenceError) ? this : Object.create(ReferenceError.prototype); self.name = 'ReferenceError'; self.message = msg !== undefined ? msg : ''; self.stack = ''; return self; } ReferenceError.prototype = Object.create(Error.prototype); ReferenceError.prototype.constructor = ReferenceError; function URIError(msg) { var self = (this instanceof URIError) ? this : Object.create(URIError.prototype); self.name = 'URIError'; self.message = msg !== undefined ? msg : ''; self.stack = ''; return self; } URIError.prototype = Object.create(Error.prototype); URIError.prototype.constructor = URIError; function EvalError(msg) { var self = (this instanceof EvalError) ? this : Object.create(EvalError.prototype); self.name = 'EvalError'; self.message = msg !== undefined ? msg : ''; self.stack = ''; return self; } EvalError.prototype = Object.create(Error.prototype); EvalError.prototype.constructor = EvalError; Error.prototype.toString = function() { var name = this.name !== undefined ? this.name : 'Error'; var msg = this.message !== undefined ? this.message : ''; if (name === '') return msg; if (msg === '') return name; return name + ': ' + msg; }; this.Error = Error; this.TypeError = TypeError; this.RangeError = RangeError; this.SyntaxError = SyntaxError; this.ReferenceError = ReferenceError; this.URIError = URIError; this.EvalError = EvalError; return Error; })())""")
    for name in [ "Error"; "TypeError"; "RangeError"; "SyntaxError"; "ReferenceError"; "URIError"; "EvalError" ] do
        let bits = resolvePrototypeTarget (GlobalBinding name)
        if bits <> 0L then setPrototypeBits bits functionProto

    let mapCtor =
        defineConstructorValueFromSource jit "(function Map(entries) { this.__keys = []; this.__vals = []; this.size = 0; if (entries !== undefined && entries !== null) { for (var mi = 0; mi < entries.length; mi++) this.set(entries[mi][0], entries[mi][1]); } })"
    publishGlobal "Map" mapCtor
    setPrototypeBits mapCtor functionProto
    ignore (defineMethodValueFromSource jit "((function(){ Map.prototype = {}; Map.prototype.set = function(key, value) { var i = 0; while (i < this.__keys.length) { var k = this.__keys[i]; if (k === key || (k !== k && key !== key)) { this.__vals[i] = value; return this; } i = i + 1; } this.__keys.push(key); this.__vals.push(value); this.size = this.__keys.length; return this; }; Map.prototype.get = function(key) { var i = 0; while (i < this.__keys.length) { var k = this.__keys[i]; if (k === key || (k !== k && key !== key)) return this.__vals[i]; i = i + 1; } return undefined; }; Map.prototype.has = function(key) { var i = 0; while (i < this.__keys.length) { var k = this.__keys[i]; if (k === key || (k !== k && key !== key)) return true; i = i + 1; } return false; }; Map.prototype.delete = function(key) { var i = 0; while (i < this.__keys.length) { var k = this.__keys[i]; if (k === key || (k !== k && key !== key)) { this.__keys.splice(i, 1); this.__vals.splice(i, 1); this.size = this.__keys.length; return true; } i = i + 1; } return false; }; Map.prototype.forEach = function(fn) { var i = 0; while (i < this.__keys.length) { fn(this.__vals[i], this.__keys[i], this); i = i + 1; } }; Map.prototype.entries = function() { var keys = this.__keys; var vals = this.__vals; var idx = 0; var iter = { next: function() { if (idx < keys.length) { var pair = [keys[idx], vals[idx]]; idx = idx + 1; return {value: pair, done: false}; } return {value: undefined, done: true}; } }; iter[Symbol.iterator] = function() { return iter; }; return iter; }; Map.prototype[Symbol.iterator] = function() { return this.entries(); }; Map.prototype.keys = function() { var keys = this.__keys; var idx = 0; var iter = { next: function() { if (idx < keys.length) { var v = keys[idx]; idx = idx + 1; return {value: v, done: false}; } return {value: undefined, done: true}; } }; iter[Symbol.iterator] = function() { return iter; }; return iter; }; Map.prototype.values = function() { var vals = this.__vals; var idx = 0; var iter = { next: function() { if (idx < vals.length) { var v = vals[idx]; idx = idx + 1; return {value: v, done: false}; } return {value: undefined, done: true}; } }; iter[Symbol.iterator] = function() { return iter; }; return iter; }; Map.prototype.clear = function() { this.__keys = []; this.__vals = []; this.size = 0; }; return 0; })())")

    let setCtor =
        defineConstructorValueFromSource jit "(function Set(items) { this.__items = []; this.size = 0; if (items !== undefined && items !== null) for (var si = 0; si < items.length; si++) this.add(items[si]); })"
    publishGlobal "Set" setCtor
    setPrototypeBits setCtor functionProto
    ignore (defineMethodValueFromSource jit "((function(){ Set.prototype = {}; Set.prototype.add = function(value) { var i = 0; while (i < this.__items.length) { if (this.__items[i] === value || (this.__items[i] !== this.__items[i] && value !== value)) return this; i = i + 1; } this.__items.push(value); this.size = this.__items.length; return this; }; Set.prototype.has = function(value) { var i = 0; while (i < this.__items.length) { var item = this.__items[i]; if (item === value || (item !== item && value !== value)) return true; i = i + 1; } return false; }; Set.prototype.delete = function(value) { var i = 0; while (i < this.__items.length) { var item = this.__items[i]; if (item === value || (item !== item && value !== value)) { this.__items.splice(i, 1); this.size = this.__items.length; return true; } i = i + 1; } return false; }; Set.prototype.forEach = function(fn) { var i = 0; while (i < this.__items.length) { fn(this.__items[i], this.__items[i], this); i = i + 1; } }; Set.prototype.values = function() { var items = this.__items; var idx = 0; var iter = { next: function() { if (idx < items.length) { var v = items[idx]; idx = idx + 1; return {value: v, done: false}; } return {value: undefined, done: true}; } }; iter[Symbol.iterator] = function() { return iter; }; return iter; }; Set.prototype.keys = function() { return this.values(); }; Set.prototype.entries = function() { var items = this.__items; var idx = 0; var iter = { next: function() { if (idx < items.length) { var v = items[idx]; idx = idx + 1; return {value: [v, v], done: false}; } return {value: undefined, done: true}; } }; iter[Symbol.iterator] = function() { return iter; }; return iter; }; Set.prototype[Symbol.iterator] = function() { return this.values(); }; Set.prototype.clear = function() { this.__items = []; this.size = 0; }; return 0; })())")

    let weakMapCtor =
        defineConstructorValueFromSource jit "(function WeakMap(entries) { this.__keys = []; this.__vals = []; if (entries) { for (var i = 0; i < entries.length; i++) this.set(entries[i][0], entries[i][1]); } })"
    publishGlobal "WeakMap" weakMapCtor
    setPrototypeBits weakMapCtor functionProto
    ignore (defineMethodValueFromSource jit "((function(){ WeakMap.prototype = {}; WeakMap.prototype.set = function(key, value) { var i = 0; while (i < this.__keys.length) { if (this.__keys[i] === key) { this.__vals[i] = value; return this; } i = i + 1; } this.__keys.push(key); this.__vals.push(value); return this; }; WeakMap.prototype.get = function(key) { var i = 0; while (i < this.__keys.length) { if (this.__keys[i] === key) return this.__vals[i]; i = i + 1; } return undefined; }; WeakMap.prototype.has = function(key) { var i = 0; while (i < this.__keys.length) { if (this.__keys[i] === key) return true; i = i + 1; } return false; }; WeakMap.prototype.delete = function(key) { var i = 0; while (i < this.__keys.length) { if (this.__keys[i] === key) { this.__keys.splice(i, 1); this.__vals.splice(i, 1); return true; } i = i + 1; } return false; }; return 0; })())")

    let weakSetCtor =
        defineConstructorValueFromSource jit "(function WeakSet(entries) { this.__items = []; if (entries) { for (var i = 0; i < entries.length; i++) this.add(entries[i]); } })"
    publishGlobal "WeakSet" weakSetCtor
    setPrototypeBits weakSetCtor functionProto
    ignore (defineMethodValueFromSource jit "((function(){ WeakSet.prototype = {}; WeakSet.prototype.add = function(value) { var i = 0; while (i < this.__items.length) { if (this.__items[i] === value) return this; i = i + 1; } this.__items.push(value); return this; }; WeakSet.prototype.has = function(value) { var i = 0; while (i < this.__items.length) { if (this.__items[i] === value) return true; i = i + 1; } return false; }; WeakSet.prototype.delete = function(value) { var i = 0; while (i < this.__items.length) { if (this.__items[i] === value) { this.__items.splice(i, 1); return true; } i = i + 1; } return false; }; return 0; })())")

    let proxyCtor =
        defineConstructorValueFromSource jit """((function() { var Proxy = function(target, handler) { if (target === undefined || target === null) throw new TypeError('Cannot create proxy with a non-object as target'); if (handler === undefined || handler === null) throw new TypeError('Cannot create proxy with a non-object as handler'); var getTrap = typeof handler.get === 'function' ? handler.get : function(t, p) { return t[p]; }; var setTrap = typeof handler.set === 'function' ? handler.set : function(t, p, v) { t[p] = v; return true; }; var hasTrap = typeof handler.has === 'function' ? handler.has : function(t, p) { return p in t; }; var proxy = __proxyCreateNative(target, handler, getTrap, setTrap, hasTrap); if (typeof handler.deleteProperty === 'function') __proxySetDeleteTrapNative(proxy, handler.deleteProperty); return proxy; }; return Proxy; })())"""
    setPrototypeBits proxyCtor functionProto
    publishGlobal "Proxy" proxyCtor

    let reflectObj =
        defineMethodValueFromSource jit """((function() { return { get: function(target, prop, receiver) { if (receiver === undefined) receiver = target; return target[prop]; }, set: function(target, prop, value, receiver) { target[prop] = value; return true; }, has: function(target, prop) { return prop in target; }, deleteProperty: function(target, prop) { delete target[prop]; return true; }, ownKeys: function(target) { return Object.getOwnPropertyNames(target); }, apply: function(target, thisArg, args) { return __fnApplyNative(target, thisArg, args); }, construct: function(target, args, newTarget) { if (newTarget === undefined) newTarget = target; var obj = Object.create(newTarget.prototype || Object.prototype); var result = __fnApplyNative(target, obj, args); if (typeof result === 'object' && result !== null) return result; return obj; }, getPrototypeOf: function(target) { return target.__proto__; }, defineProperty: function(target, prop, desc) { Object.defineProperty(target, prop, desc); return true; }, getOwnPropertyDescriptor: function(target, prop) { return Object.getOwnPropertyDescriptor(target, prop); }, isExtensible: function(target) { return Object.isExtensible(target); }, preventExtensions: function(target) { Object.preventExtensions(target); return true; } }; })())"""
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

    let jsInstanceOfFn =
        defineConstructorValueFromSource jit "(function(obj, ctor) { if (obj === null || obj === undefined) return false; var objType = typeof obj; if (objType !== 'object' && objType !== 'function') return false; if (ctor === null || ctor === undefined) return false; var ctorProto = ctor.prototype; if (ctorProto === null || ctorProto === undefined) return false; var cur = Object.getPrototypeOf(obj); while (cur !== null && cur !== undefined) { if (cur === ctorProto) return true; cur = Object.getPrototypeOf(cur); } return false; })"
    publishGlobal "__js_instanceof" jsInstanceOfFn
    let jsInFn =
        defineConstructorValueFromSource jit "(function(prop, obj) { return prop in obj; })"
    publishGlobal "__js_in" jsInFn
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
        defineMethodValueFromSource jit "({ now: function() { return Date.now(); } })"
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
                p.NativeBuiltinMethod3("from", "js_array_from")
                p.JsMethodCode("of", Compile.compileJsArrayOfAdapter)

        definePrototype ArrayPrototype <|
            prototype {
                method_ "push" (Builtin1 "method_arr_push")
                method_ "pop" (Builtin0 "method_arr_pop")
                method_ "shift" (Builtin0 "method_arr_shift")
                method_ "unshift" (Builtin1 "method_arr_unshift")
            }

        definePrototype ArrayPrototype <|
            fun p ->
                p.NativeBuiltinMethod2("indexOf", "js_array_index_of")
                p.NativeBuiltinMethod1("join", "method_arr_join")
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

        definePrototype FunctionPrototype <|
            fun p ->
                p.CallMethod("call")
                p.SourceMethod(
                    "apply",
                    "(function(thisArg, argsArray) { return __fnApplyNative(this, thisArg, argsArray); })")
                p.SourceMethod(
                    "bind",
                    "(function(thisArg) { var fn = this; var boundArgs = []; for (var i = 1; i < arguments.length; i++) boundArgs.push(arguments[i]); return function() { var callArgs = []; for (var j = 0; j < boundArgs.length; j++) callArgs.push(boundArgs[j]); for (var k = 0; k < arguments.length; k++) callArgs.push(arguments[k]); return fn.apply(thisArg, callArgs); }; })")
                p.NativeBuiltinMethod0("toString", "to_string")

        definePrototype (GlobalBinding "__RegExpProto") <|
            fun p ->
                p.SourceMethod("toString", "(function() { var re = this; return \"/\" + __regexSource(re) + \"/\" + re.flags; })")
                p.SourceMethod("test", "(function(str) { var re = this; return __regexTest(re, str); })")
                p.SourceMethod(
                    "exec",
                    "(function(str) { var re = this; var fromPos = 0; if (__regexIsGlobal(re)) fromPos = __regexGetLastIndex(re); var result = __regexExecFrom(re, str, fromPos); if (result !== null) { result.index = fromPos + __strSearchRegex(str.substring(fromPos), re); result.input = str; if (__regexIsGlobal(re)) { __regexSetLastIndex(re, result.index + result[0].length); } } else { if (__regexIsGlobal(re)) __regexSetLastIndex(re, 0); } return result; })")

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
                p.SourceMethod("replace", "(function(search, replacement) { var self = __toStringNative(this); if (__isRegex(search)) { var isGlobal = __regexIsGlobal(search); var result = ''; var lastEnd = 0; for (;;) { var m = __regexExecFrom(search, self, lastEnd); if (m === null) { result = result + self.substring(lastEnd); break; } var matched = m[0]; var mlen = matched.length; var pos = mlen > 0 ? self.indexOf(matched, lastEnd) : lastEnd; if (pos < lastEnd) pos = lastEnd; result = result + self.substring(lastEnd, pos); if (typeof replacement === 'function') { var args = [matched]; for (var gi = 1; gi < m.length; gi++) args.push(m[gi]); args.push(pos); args.push(self); result = result + replacement.apply(undefined, args); } else { var r = __toStringNative(replacement); var rout = ''; var ri = 0; while (ri < r.length) { if (r.charCodeAt(ri) === 36 && ri + 1 < r.length) { var nc = r.charCodeAt(ri + 1); if (nc === 38) { rout = rout + matched; ri = ri + 2; } else if (nc === 96) { rout = rout + self.substring(0, pos); ri = ri + 2; } else if (nc === 39) { rout = rout + self.substring(pos + mlen); ri = ri + 2; } else if (nc >= 49 && nc <= 57) { var gn = nc - 48; if (ri + 2 < r.length && r.charCodeAt(ri + 2) >= 48 && r.charCodeAt(ri + 2) <= 57) { var gn2 = gn * 10 + (r.charCodeAt(ri + 2) - 48); if (gn2 < m.length) { rout = rout + (m[gn2] !== undefined ? m[gn2] : ''); ri = ri + 3; } else if (gn < m.length) { rout = rout + (m[gn] !== undefined ? m[gn] : ''); ri = ri + 2; } else { rout = rout + '$'; ri = ri + 1; } } else { if (gn < m.length) rout = rout + (m[gn] !== undefined ? m[gn] : ''); else rout = rout + '$' + r.charAt(ri + 1); ri = ri + 2; } } else if (nc === 36) { rout = rout + '$'; ri = ri + 2; } else { rout = rout + '$'; ri = ri + 1; } } else { rout = rout + r.charAt(ri); ri = ri + 1; } } result = result + rout; } if (mlen === 0) { if (pos < self.length) result = result + self.charAt(pos); lastEnd = pos + 1; } else { lastEnd = pos + mlen; } if (!isGlobal) { result = result + self.substring(lastEnd); break; } } return result; } if (typeof replacement === 'function') { var pos = self.indexOf(search); if (pos === -1) return self; return self.substring(0, pos) + replacement(search, pos, self) + self.substring(pos + search.length); } return __strReplace(self, search, __toStringNative(replacement)); })")
                p.NativeBuiltinMethod1("split", "method_str_split")
                p.SourceMethod("match", "(function(re) { if (typeof re === 'string') re = RegExp(re); var self = __toStringNative(this); var result = __strMatchRegex(self, re); if (result !== null) { result.index = __strSearchRegex(self, re); result.input = self; } return result; })")
                p.SourceMethod("search", "(function(re) { if (typeof re === 'string') re = RegExp(re); return __strSearchRegex(__toStringNative(this), re); })")
                p.SourceMethod("concat", "(function() { var self = __toStringNative(this); for (var i = 0; i < arguments.length; i++) self = self + arguments[i]; return self; })")

        definePrototype (GlobalBinding "__NumberProto") <|
            fun p ->
                p.SourceMethod("toString", "(function(_radix) { return '' + (+this); })")
                p.SourceMethod("valueOf", "(function() { return +this; })")

        definePrototype (GlobalBinding "__BooleanProto") <|
            fun p ->
                p.SourceMethod("toString", "(function() { return this ? 'true' : 'false'; })")
                p.SourceMethod("valueOf", "(function() { return !!this; })")

        definePrototype (GlobalBinding "Object") <|
            fun p ->
                p.SourceMethod(
                    "keys",
                    "(function(obj) { if (obj === null || obj === undefined) throw new TypeError('Cannot convert undefined or null to object'); var src = obj; var out = []; for (var key in src) out.push(key); return out; })")
                p.SourceMethod(
                    "values",
                    "(function(obj) { if (obj === null || obj === undefined) throw new TypeError('Cannot convert undefined or null to object'); var src = obj; var out = []; for (var key in src) out.push(src[key]); return out; })")
                p.SourceMethod(
                    "entries",
                    "(function(obj) { if (obj === null || obj === undefined) throw new TypeError('Cannot convert undefined or null to object'); var src = obj; var out = []; for (var key in src) out.push([key, src[key]]); return out; })")
                p.NativeBuiltinFoldMethod1("assign", "js_object_assign")
                p.NativeBuiltinMethod3("defineProperty", "js_object_define_property")
                p.NativeBuiltinMethod1("getPrototypeOf", "js_object_get_prototype")
                p.NativeBuiltinMethod2("setPrototypeOf", "js_object_set_prototype")
                p.NativeBuiltinMethod2("create", "js_object_create")
                p.NativeBuiltinMethod2("getOwnPropertyDescriptor", "js_object_get_own_property_descriptor")
                p.NativeBuiltinMethod1("getOwnPropertySymbols", "js_object_get_own_property_symbols")
                p.NativeBuiltinMethod1("getOwnPropertyNames", "obj_keys")
                p.NativeBuiltinMethod1("freeze", "js_object_freeze")
                p.NativeBuiltinMethod1("seal", "js_object_seal")
                p.NativeBuiltinMethod1("isFrozen", "js_object_is_frozen")
                p.NativeBuiltinMethod1("isSealed", "js_object_is_sealed")
                p.NativeBuiltinMethod1("fromEntries", "js_object_from_entries")
                p.NativeBuiltinMethod2("is", "js_same_value")
                p.NativeBuiltinMethod1("preventExtensions", "js_object_prevent_extensions")
                p.NativeBuiltinMethod1("isExtensible", "js_object_is_extensible")
                p.NativeBuiltinMethod2("hasOwn", "js_object_has_own")
                p.NativeBuiltinMethod2("defineProperties", "js_object_define_properties")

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
