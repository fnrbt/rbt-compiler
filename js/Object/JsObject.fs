/// Object allocation constants shared by the heap allocator and JIT runtime.
module Js.Object.JsObject

open System.Runtime.InteropServices

let HEADER_SIZE =
    Marshal.SizeOf<Js.QuoteLang.TypedPtr.JsObjectHeader>()

let SLOT_SIZE =
    Marshal.SizeOf<Js.QuoteLang.TypedPtr.JsObjectSlot>()

let private shapeIdOffset =
    int (Marshal.OffsetOf<Js.QuoteLang.TypedPtr.JsObjectHeader>("ShapeId"))

let objectAllocationAlignment = 8
let objectAllocationAlignmentMask = objectAllocationAlignment - 1

/// Maximum number of slots per object (for initial allocation)
[<Literal>]
let MAX_SLOTS = 256

/// New layout: the object is a FIXED 20-byte struct [packed][shapeId][props*][dynMap*][hidden*].
/// Named-prop values live out-of-line in a JsPropsArray that `props*` points to. The object never
/// grows; adding props reallocs the props array. gcSlotCount is always 4 (shapeId + 3 refs).
let OBJECT_FIXED_SIZE = HEADER_SIZE              // = 20 (whole object struct)
let GC_SLOT_COUNT = (OBJECT_FIXED_SIZE - 4) / 4  // = 4

/// Props-array header tag + sizing. [packed:4 = tag|magic|capacity:16][slot0][slot1]...
let PropsArrayTag = 8
let PropsArrayDataOffset = 4                     // first slot byte offset
let propsArrayBytes (capacity: int) = PropsArrayDataOffset + capacity * SLOT_SIZE
let alignedPropsArrayBytes (capacity: int) =
    (propsArrayBytes capacity + objectAllocationAlignmentMask) &&& ~~~objectAllocationAlignmentMask

let reservedSlotCount = 0  // no in-object reserved slots in the new layout

let objectSize (_publicSlotCount: int) = OBJECT_FIXED_SIZE
let alignedObjectSize (_publicSlotCount: int) =
    (OBJECT_FIXED_SIZE + objectAllocationAlignmentMask) &&& ~~~objectAllocationAlignmentMask
let objectSizeOverheadBeforeAlign = OBJECT_FIXED_SIZE + objectAllocationAlignmentMask

let shapeIdAddress (objPtr: nativeint) =
    objPtr + nativeint shapeIdOffset

let readShapeId (objPtr: nativeint) =
    Marshal.ReadInt32(shapeIdAddress objPtr)

let writeShapeId (objPtr: nativeint) (shapeId: int32) =
    Marshal.WriteInt32(shapeIdAddress objPtr, shapeId)

// Fixed object pointer fields (compressed offsets).
let propsRefAddress (objPtr: nativeint) = objPtr + nativeint 8
let dynMapRefAddress (objPtr: nativeint) = objPtr + nativeint 12
let hiddenRefAddress (objPtr: nativeint) = objPtr + nativeint 16
let readPropsRef (objPtr: nativeint) = Marshal.ReadInt32(propsRefAddress objPtr)
let writePropsRef (objPtr: nativeint) (v: int32) = Marshal.WriteInt32(propsRefAddress objPtr, v)

// Props-array value-slot access (propsPtr = props-array base address).
let propsSlotAddress (propsPtr: nativeint) (slotIndex: int) =
    propsPtr + nativeint (PropsArrayDataOffset + slotIndex * SLOT_SIZE)
let readPropsSlot (propsPtr: nativeint) (slotIndex: int) =
    Marshal.ReadInt32(propsSlotAddress propsPtr slotIndex)
let writePropsSlot (propsPtr: nativeint) (slotIndex: int) (value: int32) =
    Marshal.WriteInt32(propsSlotAddress propsPtr slotIndex, value)
let copyPropsSlots (srcProps: nativeint) (dstProps: nativeint) (count: int) =
    for slot = 0 to count - 1 do
        writePropsSlot dstProps slot (readPropsSlot srcProps slot)

/// Initialize an object header (fixed 20-byte struct): tag=2, magic, gcSlotCount=4,
/// empty shape, and null props/dynMap/hidden refs.
let initObject (objPtr: nativeint) (_gcSlotCount: int) =
    let header = 2 ||| (0x42 <<< 8) ||| (GC_SLOT_COUNT <<< 16)
    Marshal.WriteInt32(objPtr, header)
    writeShapeId objPtr (int32 (Js.Object.Shape.empty().Id))
    writePropsRef objPtr 0
    Marshal.WriteInt32(dynMapRefAddress objPtr, 0)
    Marshal.WriteInt32(hiddenRefAddress objPtr, 0)

/// Initialize a props array's header (tag, capacity) and its value slots to undefined.
let initPropsArray (propsPtr: nativeint) (capacity: int) =
    let header = PropsArrayTag ||| (0x42 <<< 8) ||| (capacity <<< 16)
    Marshal.WriteInt32(propsPtr, header)
    let undefinedBits = Js.Value.Tagged.jsUndefined
    for i = 0 to capacity - 1 do
        writePropsSlot propsPtr i undefinedBits
