/// BridgeClass: Create prototype objects programmatically from F#.
/// Produces real heap objects with native shapes, going through the same IC path
/// as JS-created objects. No JS string generation needed for method bodies.
///
/// Methods use JsCall convention: when called as closures via JsCallIndirect,
/// the handler receives a stack frame pointer and reads this/args via MethodFrame.
module Js.Compile.BridgeClass

open System
open System.Runtime.InteropServices
open Js.Value.Tagged
open Js.Runtime

/// Method definition for a bridge class
type MethodDef = {
    Name: string                       // JS method name
    Handler: nativeint -> int64        // frame pointer → return value (use MethodFrame to read args)
    Arity: int                         // Number of JS args (excluding 'this')
}

/// Property definition (getter/setter) for a bridge class
type PropDef = {
    Name: string
    Getter: (int64 -> int64) option    // self → value
    Setter: (int64 -> int64 -> unit) option  // self, value → ()
}

/// High-level class definition
type ClassDef = {
    Name: string
    Methods: MethodDef list
    Properties: PropDef list
    ParentProto: int32 option      // compressed bits of parent prototype
    StaticMethods: (string * (nativeint -> int64) * int) list  // name, handler, arity
}

/// Sync the heap's managed FreePtr from the context's AllocPtr.
/// The JIT bumps R12 (AllocPtr) directly without updating the managed Heap object.
/// Must be called BEFORE any F# heap allocation inside a JIT builtin handler.
let syncHeapFromContext () : unit =
    let jitAllocPtr = Marshal.ReadInt64(Context.contextPtr)
    if jitAllocPtr > 0L then
        let heap = Heap.get()
        heap.SyncWithJitAllocPtr(nativeint jitAllocPtr)

/// Sync the context's AllocPtr with the Heap's current free pointer.
/// Must be called after F# heap allocations (createObject, createFunctionFromIndex, etc.)
/// that occur inside a JIT builtin, BEFORE returning to JIT code that might allocate.
let syncAllocPtr () : unit =
    let heap = Heap.get()
    let freePtr = heap.FreePtr()
    Marshal.WriteInt64(Context.contextPtr, int64 freePtr)

/// Allocate a JS object on the heap with the given number of slots.
/// Returns the compressed heap offset (tagged value with tag=0).
let createObject (slots: int) : int32 =
    syncHeapFromContext()
    let heap = Heap.get()
    let ptr = heap.AllocObject(slots)
    let offset = int32 (int64 ptr - int64 heapBase)
    syncAllocPtr()
    offset  // tag=0 (heap pointer, low 3 bits = 0 due to 8-byte alignment)

/// Create a function value from a FuncTable index.
/// Allocates a closure on heap: [tag=3][magic=0x42][gcSlotCount=2][funcIdx:SMI][companion=undefined]
/// Returns compressed heap offset.
let createFunctionFromIndex (funcTableIdx: int) : int32 =
    syncHeapFromContext()
    let heap = Heap.get()
    // Minimal closure: 12 bytes (header + funcIdx + companion), aligned to 16
    let ptr = heap.AllocRaw(16)
    // Uniform header: tag=3, magic=0x42, gcSlotCount=3 (bytes 4..15 = 3 int32 slots)
    let gcSlotCount = 3  // (16 - 4) / 4
    let header = 3 ||| (0x42 <<< 8) ||| (gcSlotCount <<< 16)
    Marshal.WriteInt32(ptr, header)
    // FuncIdx as SMI at offset 4: (idx << 3) | 1
    let smi = (funcTableIdx <<< 3) ||| 1
    Marshal.WriteInt32(ptr + 4n, smi)
    // Companion = undefined (0x03) at offset 8
    Marshal.WriteInt32(ptr + 8n, int32 jsUndefined)
    // Pad at offset 12
    Marshal.WriteInt32(ptr + 12n, 0)
    // Return compressed pointer
    let offset = int32 (int64 ptr - int64 heapBase)
    syncAllocPtr()
    offset

/// Create a function value by registering a code address in FuncTable.
/// Returns compressed heap offset.
let createFunction (codeAddr: int64) : int32 =
    let idx = FuncTable.register codeAddr
    createFunctionFromIndex idx

/// Set a property on a heap object using native shape table (IC-compatible).
/// objBits: compressed heap offset, name: property name, valueBits: compressed value
let setProperty (objBits: int32) (name: string) (valueBits: int32) : unit =
    let objPtr = nativeint (int64 objBits + int64 heapBase)
    StructuredClone.registerPropertyName name
    NetRuntime.setPropertyNative objPtr name valueBits

/// Set __proto__ on an object.
/// Creates a native shape with HAS_PROTO flag and writes proto to slot 0.
let setProto (objBits: int32) (protoBits: int32) : unit =
    NetRuntime.setHiddenSlot (int64 objBits) NetRuntime.HiddenSlot.ProtoShadow (int64 protoBits)
    let mutable objPtr = nativeint (int64 objBits + int64 heapBase)
    let mutable tag = Marshal.ReadInt32(objPtr) &&& 0xFF
    let mutable guard = 0
    while tag = 7 && guard < 32 do
        let forwarded = Marshal.ReadInt32(objPtr + 4n)
        objPtr <- nativeint (int64 forwarded + int64 heapBase)
        tag <- Marshal.ReadInt32(objPtr) &&& 0xFF
        guard <- guard + 1
    let ctx = Context.contextPtr
    let shapeTableBase = Marshal.ReadInt64(ctx + nativeint (int Context.ContextOffsets.ShapeTableBase))
    let shapeTable = Context.ShapeTable(shapeTableBase)
    let maxPB = Context.MaxPropsPerBlock

    let objectSlotCapacity (ptr: nativeint) =
        let header = Marshal.ReadInt32(ptr)
        max 0 ((header >>> 16) - 1)

    let ensureCapacity requiredSlot =
        let capacity = objectSlotCapacity objPtr
        if requiredSlot >= capacity then
            let newCapacity = max (requiredSlot + 1) (max 8 (capacity * 2))
            let oldPtr = objPtr
            let oldShape = Marshal.ReadInt32(oldPtr + 4n)
            let newPtr = Heap.get().AllocObject(newCapacity)
            Marshal.WriteInt32(newPtr + 4n, oldShape)
            for slot = 0 to capacity - 1 do
                Marshal.WriteInt32(newPtr + nativeint (8 + slot * 4), Marshal.ReadInt32(oldPtr + nativeint (8 + slot * 4)))
            let newOffset = int32 (int64 newPtr - int64 heapBase)
            Marshal.WriteInt32(oldPtr, 7)
            Marshal.WriteInt32(oldPtr + 4n, newOffset)
            objPtr <- newPtr
            syncAllocPtr()

    // Read current shape
    let curShapeId = int64 (Marshal.ReadInt32(objPtr + 4n))
    let curTableIdx = curShapeId >>> 8
    let curBlock = shapeTable.Block(curTableIdx)
    let curPropCount = curBlock.PropCount
    let curFlags = curBlock.Flags

    if curFlags &&& 1 = 1 then
        // Already has proto slot — just write to slot 0
        ensureCapacity curPropCount
        Marshal.WriteInt32(objPtr + 8n, protoBits)
    else
        // Need to create new shape with HAS_PROTO flag
        let shapeCount = Marshal.ReadInt64(ctx + nativeint (int Context.ContextOffsets.ShapeCount))
        Marshal.WriteInt64(ctx + nativeint (int Context.ContextOffsets.ShapeCount), shapeCount + 1L)
        let newShapeId = (shapeCount <<< 8) ||| 2L
        let newBlock = shapeTable.Block(shapeCount)
        let newFlags = curFlags ||| 1  // HAS_PROTO
        // With HAS_PROTO, slot 0 is reserved for proto, other slots shift by 1
        let newPropCount = curPropCount
        newBlock.WritePropCount(newPropCount)
        let rawSize = 8 + (newPropCount + 1) * 4  // +1 for proto slot
        newBlock.WriteObjectSize((rawSize + 7) &&& ~~~7)
        newBlock.WriteFlags(newFlags)
        newBlock.WriteValidityCellIdx(0)

        // Copy existing property descriptors, incrementing slot indices by 1
        let mutable srcBlk = curBlock
        let mutable srcJ = 0
        let mutable dstBlk = newBlock
        let mutable dstJ = 0
        let mutable ci = 0
        while ci < curPropCount do
            if srcJ >= maxPB then
                srcBlk <- srcBlk.NextBlock.Value
                srcJ <- 0
            if dstJ >= maxPB then
                let ovIdx = Marshal.ReadInt64(ctx + nativeint (int Context.ContextOffsets.ShapeCount))
                Marshal.WriteInt64(ctx + nativeint (int Context.ContextOffsets.ShapeCount), ovIdx + 1L)
                let ovBlk = shapeTable.Block(ovIdx)
                dstBlk.SetNextBlock(ovBlk)
                dstBlk <- ovBlk
                dstJ <- 0
            let srcPd = srcBlk.Prop(srcJ)
            let dstPd = dstBlk.Prop(dstJ)
            dstPd.WriteNameHash(srcPd.NameHash)
            let oldSlot = int srcPd.SlotIndex &&& 0xFFFF
            dstPd.WriteSlotIndex(oldSlot + 1)
            dstPd.WriteNameStr(srcPd.NameStr)
            srcJ <- srcJ + 1
            dstJ <- dstJ + 1
            ci <- ci + 1

        // Update object's shape and write proto to slot 0
        ensureCapacity curPropCount
        Marshal.WriteInt32(objPtr + 4n, int32 newShapeId)
        // Shift existing slot data right by 4 bytes to make room for proto at slot 0
        // Move from end to start to avoid overwriting
        for si in curPropCount - 1 .. -1 .. 0 do
            let v = Marshal.ReadInt32(objPtr + nativeint (8 + si * 4))
            Marshal.WriteInt32(objPtr + nativeint (8 + (si + 1) * 4), v)
        Marshal.WriteInt32(objPtr + 8n, protoBits)

/// Register a JsCall-convention trampoline and return the FuncTable index.
/// Uses Compile.registerJsCallTrampoline for the correct stack frame layout.
let private registerMethodTrampoline (jit: Js.Asm.Jit.JitCompiler) (name: string) (handler: nativeint -> int64) : int64 =
    Compile.registerJsCallTrampoline jit name handler

/// Cached trampoline info for a registered class.
/// Trampoline code lives in JIT code memory and FuncTable — both survive resetForNavigation().
/// Heap objects (prototypes, closures) must be re-created after each reset.
type RegisteredClass = {
    TotalSlots: int
    ParentProto: int32 option
    /// (propertyName, funcTableIdx) for each method
    MethodEntries: (string * int) list
    /// (propName, "__get_" prefixed name, funcTableIdx) for getters
    GetterEntries: (string * string * int) list
    /// (propName, "__set_" prefixed name, funcTableIdx) for setters
    SetterEntries: (string * string * int) list
    /// (name, funcTableIdx) for static methods on the constructor
    StaticEntries: (string * int) list
    HasStatics: bool
}

/// Phase 1: Register JIT trampolines and FuncTable entries for a class definition.
/// This is safe to call before resetForNavigation() — JIT code and FuncTable survive reset.
/// Returns a RegisteredClass that can be materialized after reset.
let registerClass (jit: Js.Asm.Jit.JitCompiler) (def: ClassDef) : RegisteredClass =
    let totalSlots = def.Methods.Length + def.Properties.Length + 10

    let methodEntries =
        def.Methods |> List.map (fun meth ->
            let builtinName = sprintf "bc_%s_%s" def.Name meth.Name
            let codeAddr = registerMethodTrampoline jit builtinName meth.Handler
            let idx = FuncTable.register codeAddr
            (meth.Name, idx))

    let getterEntries =
        def.Properties |> List.choose (fun prop ->
            match prop.Getter with
            | Some getter ->
                let getterName = sprintf "bc_%s_get_%s" def.Name prop.Name
                // Accessor glue calls: proto.__get_X(this)
                // In JsCall convention: thisArg=proto, arg0=self
                let getterHandler (frame: nativeint) =
                    let self = Compile.MethodFrame.arg frame 0
                    getter self
                let codeAddr = registerMethodTrampoline jit getterName getterHandler
                let idx = FuncTable.register codeAddr
                Some (prop.Name, sprintf "__get_%s" prop.Name, idx)
            | None -> None)

    let setterEntries =
        def.Properties |> List.choose (fun prop ->
            match prop.Setter with
            | Some setter ->
                let setterName = sprintf "bc_%s_set_%s" def.Name prop.Name
                // Accessor glue calls: proto.__set_X(this, value)
                // In JsCall convention: thisArg=proto, arg0=self, arg1=value
                let setterHandler (frame: nativeint) =
                    let self = Compile.MethodFrame.arg frame 0
                    let value = Compile.MethodFrame.arg frame 1
                    setter self value
                    int64 jsUndefined
                let codeAddr = registerMethodTrampoline jit setterName setterHandler
                let idx = FuncTable.register codeAddr
                Some (prop.Name, sprintf "__set_%s" prop.Name, idx)
            | None -> None)

    let staticEntries =
        def.StaticMethods |> List.map (fun (name, handler, _arity) ->
            let builtinName = sprintf "bc_%s_static_%s" def.Name name
            let codeAddr = registerMethodTrampoline jit builtinName handler
            let idx = FuncTable.register codeAddr
            (name, idx))

    { TotalSlots = totalSlots
      ParentProto = def.ParentProto
      MethodEntries = methodEntries
      GetterEntries = getterEntries
      SetterEntries = setterEntries
      StaticEntries = staticEntries
      HasStatics = not def.StaticMethods.IsEmpty }

/// Phase 2: Create heap objects for a previously registered class.
/// Must be called AFTER resetForNavigation() since it allocates on the heap.
let materializeClass (reg: RegisteredClass) : int32 * int32 option =
    let protoBits = createObject reg.TotalSlots

    match reg.ParentProto with
    | Some parentBits -> setProto protoBits parentBits
    | None -> ()

    for (name, funcIdx) in reg.MethodEntries do
        let funcBits = createFunctionFromIndex funcIdx
        setProperty protoBits name funcBits

    for (_, propName, funcIdx) in reg.GetterEntries do
        let funcBits = createFunctionFromIndex funcIdx
        setProperty protoBits propName funcBits

    for (_, propName, funcIdx) in reg.SetterEntries do
        let funcBits = createFunctionFromIndex funcIdx
        setProperty protoBits propName funcBits

    let ctorBits =
        if not reg.HasStatics then
            None
        else
            let ctorObjBits = createObject (reg.StaticEntries.Length + 4)
            for (name, funcIdx) in reg.StaticEntries do
                let funcBits = createFunctionFromIndex funcIdx
                setProperty ctorObjBits name funcBits
            setProperty ctorObjBits "prototype" protoBits
            Some ctorObjBits

    (protoBits, ctorBits)

/// Define a bridge class from a declarative definition (convenience wrapper).
/// Registers trampolines AND creates heap objects in one call.
/// For code that needs to survive resetForNavigation(), use registerClass + materializeClass separately.
let defineClass (jit: Js.Asm.Jit.JitCompiler) (def: ClassDef) : int32 * int32 option =
    let reg = registerClass jit def
    materializeClass reg

/// Generate minimal JS glue for accessor properties (Object.defineProperty calls).
/// These can't be set from F# without accessor shape support, so we generate
/// a tiny JS snippet that wires up getters/setters.
let generateAccessorGlue (def: ClassDef) (protoVarName: string) : string =
    let sb = System.Text.StringBuilder()
    for prop in def.Properties do
        let hasGetter = prop.Getter.IsSome
        let hasSetter = prop.Setter.IsSome
        if hasGetter || hasSetter then
            sb.Append(sprintf "Object.defineProperty(%s, \"%s\", {" protoVarName prop.Name) |> ignore
            if hasGetter then
                sb.Append(sprintf "get: function() { return %s.__get_%s(this); }" protoVarName prop.Name) |> ignore
                if hasSetter then sb.Append(", ") |> ignore
            if hasSetter then
                sb.Append(sprintf "set: function(v) { %s.__set_%s(this, v); }" protoVarName prop.Name) |> ignore
            sb.AppendLine(", configurable: true});") |> ignore
    sb.ToString()

/// Register a prototype object as a global variable accessible from JS.
let registerGlobal (name: string) (bits: int32) : unit =
    NetRuntime.setGlobalProperty name (int64 bits)
