/// JavaScript object representation with shape pointer
///
/// Object memory layout:
///   +0:  shape ID (int64)
///   +8:  slot 0 (compressed 32-bit value)
///   +12: slot 1
///   ...
///
/// The shape tells us which property maps to which slot.
module Js.Object.JsObject

open System
open System.Runtime.InteropServices
open Js.Value.Tagged
open Js.Object.Shape

/// Context base address (set during heap initialization)
/// Used by getPropertyNative to read the shape table from native memory
let mutable contextBaseAddr : nativeint = 0n

/// Size of object header (shape ID)
[<Literal>]
let HEADER_SIZE = 8

/// Size of each slot in heap (compressed 32-bit values)
[<Literal>]
let SLOT_SIZE = 4

/// Maximum number of slots per object (for initial allocation)
[<Literal>]
let MAX_SLOTS = 256

/// Read the shape ID from an object pointer (32-bit at offset 4, after uniform header)
let readShapeId (objPtr: nativeint) : int64 =
    int64 (Marshal.ReadInt32(objPtr + 4n))

/// Write the shape ID to an object pointer (32-bit at offset 4, after uniform header)
let writeShapeId (objPtr: nativeint) (shapeId: int64) =
    Marshal.WriteInt32(objPtr + 4n, int32 shapeId)

/// Get the shape from an object pointer
let getShape (objPtr: nativeint) : Shape option =
    let id = readShapeId objPtr
    registry.GetShape(id)

/// Read a slot value from an object (direct int32 read — no compression needed)
let readSlot (objPtr: nativeint) (slotIndex: int) : JsValue =
    let offset = HEADER_SIZE + slotIndex * SLOT_SIZE
    let bits = Marshal.ReadInt32(objPtr + nativeint offset)
    JsValue.FromBits(bits)

/// Write a slot value to an object (direct int32 write — no compression needed)
let writeSlot (objPtr: nativeint) (slotIndex: int) (value: JsValue) =
    let offset = HEADER_SIZE + slotIndex * SLOT_SIZE
    Marshal.WriteInt32(objPtr + nativeint offset, value.Bits)

/// Get property value by name (slow path)
/// Follows prototype chain via [[Prototype]] at slot 0 when HasProto
let rec getProperty (objPtr: nativeint) (propertyName: string) : JsValue =
    match getShape objPtr with
    | Some shape ->
        // Handle __proto__ access directly
        if propertyName = "__proto__" && shape.HasProto then
            readSlot objPtr 0
        else
            match lookupSlot shape propertyName with
            | Some slotIndex -> readSlot objPtr slotIndex
            | None ->
                // Property not found, check prototype via slot 0
                if shape.HasProto then
                    let protoValue = readSlot objPtr 0
                    if protoValue.IsObject then
                        getProperty (protoValue.ToPointer()) propertyName
                    else
                        Undefined()
                else Undefined()
    | None ->
        // Managed registry doesn't know this shape — try native shape table
        getPropertyNative objPtr propertyName

/// Hash a property name using FNV-1a (matches runtime hash)
and hashPropertyNameFNV (name: string) : int64 =
    let mutable hash = 0xcbf29ce484222325UL
    for c in name do
        hash <- hash ^^^ uint64 c
        hash <- hash * 0x100000001b3UL
    int64 hash

/// Look up a slot index from the native shape table
/// Returns Some slotIndex or None
and lookupSlotNative (objPtr: nativeint) (propertyName: string) : int option =
    let shapeId = int64 (Marshal.ReadInt32(objPtr + 4n))
    let tableIdx = shapeId >>> 8
    let ctxBase = contextBaseAddr
    if ctxBase = 0n then None
    else
        let shapeTableBase = Marshal.ReadInt64(ctxBase + 16n)
        if shapeTableBase = 0L || tableIdx < 0L then None
        else
            let shapeDescSize = 4096L  // must match Context.ShapeDescriptorSize
            let descAddr = nativeint (shapeTableBase + tableIdx * shapeDescSize)
            let propCount = Marshal.ReadInt32(descAddr)
            let nameHash = hashPropertyNameFNV propertyName
            let headerSize = 16
            let propDescSize = 16
            let maxPB = 254  // must match Context.MaxPropsPerBlock
            let mutable blk = descAddr
            let mutable bj = 0
            let mutable i = 0
            let mutable result = None
            while i < propCount && result.IsNone do
                if bj >= maxPB then
                    blk <- nativeint (Marshal.ReadInt64(blk + nativeint (headerSize + maxPB * propDescSize)))
                    bj <- 0
                let pd = blk + nativeint (headerSize + bj * propDescSize)
                let h = Marshal.ReadInt64(pd)
                if h = nameHash then
                    let si = int (Marshal.ReadInt32(pd + 8n)) &&& 0xFFFF
                    result <- Some si
                bj <- bj + 1
                i <- i + 1
            result

/// Read property from native shape table (for runtime-created shapes)
and getPropertyNative (objPtr: nativeint) (propertyName: string) : JsValue =
    match lookupSlotNative objPtr propertyName with
    | Some si -> readSlot objPtr si
    | None -> Undefined()

/// Set property value by name (may transition shape)
/// Returns the new shape ID if shape changed
let setProperty (objPtr: nativeint) (propertyName: string) (value: JsValue) : int64 =
    match getShape objPtr with
    | Some currentShape ->
        // Handle __proto__ SET directly to slot 0
        if propertyName = "__proto__" && currentShape.HasProto then
            writeSlot objPtr 0 value
            currentShape.Id
        else
            match lookupSlot currentShape propertyName with
            | Some slotIndex ->
                // Property exists, just update the slot
                writeSlot objPtr slotIndex value
                currentShape.Id
            | None ->
                // Property doesn't exist, transition shape
                let newShape = addProperty currentShape propertyName
                writeShapeId objPtr newShape.Id
                // Write to the new slot
                writeSlot objPtr newShape.PropertyIndex value
                newShape.Id
    | None ->
        // Managed registry doesn't know this shape — try native shape table
        match lookupSlotNative objPtr propertyName with
        | Some slotIndex ->
            writeSlot objPtr slotIndex value
            readShapeId objPtr
        | None ->
            // Property doesn't exist in native shape either
            -1L

/// Calculate object size for a given number of slots
let objectSize (slotCount: int) =
    HEADER_SIZE + slotCount * SLOT_SIZE

/// Initialize an object at the given pointer with empty shape
/// Writes uniform header at offset 0 so GC can correctly size/forward the object.
/// gcSlotCount = (totalObjectBytes - 4) / 4  (includes shapeId + all property slots)
let initObject (objPtr: nativeint) (gcSlotCount: int) =
    // Write uniform header: tag=2 (object), magic=0x42, slotCount
    let header = 2 ||| (0x42 <<< 8) ||| (gcSlotCount <<< 16)
    Marshal.WriteInt32(objPtr, header)
    writeShapeId objPtr (Shape.empty().Id)

/// Initialize object slots to undefined
let initSlots (objPtr: nativeint) (slotCount: int) =
    for i = 0 to slotCount - 1 do
        writeSlot objPtr i (Undefined())

/// Object representation for managed code (wrapper around native pointer)
[<Struct>]
type JsObjectRef =
    val Ptr: nativeint

    new(ptr: nativeint) = { Ptr = ptr }

    member this.ShapeId = readShapeId this.Ptr
    member this.Shape = getShape this.Ptr

    member this.Get(propertyName: string) =
        getProperty this.Ptr propertyName

    member this.Set(propertyName: string, value: JsValue) =
        setProperty this.Ptr propertyName value |> ignore

    member this.GetSlot(index: int) =
        readSlot this.Ptr index

    member this.SetSlot(index: int, value: JsValue) =
        writeSlot this.Ptr index value

    override this.ToString() =
        let ptr = this.Ptr
        match this.Shape with
        | Some shape ->
            let props =
                shape.PropertyMap
                |> Seq.map (fun kv ->
                    let value = readSlot ptr kv.Value
                    sprintf "%s: %O" kv.Key value)
                |> String.concat ", "
            sprintf "{ %s }" props
        | None -> "[invalid object]"
