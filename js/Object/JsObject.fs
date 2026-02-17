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
/// Follows prototype chain via __proto__ property
let rec getProperty (objPtr: nativeint) (propertyName: string) : JsValue =
    match getShape objPtr with
    | Some shape ->
        match lookupSlot shape propertyName with
        | Some slotIndex -> readSlot objPtr slotIndex
        | None ->
            // Property not found, check prototype
            match lookupSlot shape "__proto__" with
            | Some protoSlot ->
                let protoValue = readSlot objPtr protoSlot
                if protoValue.IsObject then
                    getProperty (protoValue.ToPointer()) propertyName
                else
                    Undefined()
            | None -> Undefined()
    | None -> Undefined()

/// Set property value by name (may transition shape)
/// Returns the new shape ID if shape changed
let setProperty (objPtr: nativeint) (propertyName: string) (value: JsValue) : int64 =
    match getShape objPtr with
    | Some currentShape ->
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
        // Invalid object, shouldn't happen
        -1L

/// Calculate object size for a given number of slots
let objectSize (slotCount: int) =
    HEADER_SIZE + slotCount * SLOT_SIZE

/// Initialize an object at the given pointer with empty shape
let initObject (objPtr: nativeint) =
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
