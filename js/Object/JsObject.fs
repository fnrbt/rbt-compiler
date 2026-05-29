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

/// Calculate object size for a given number of slots.
/// Two trailing value slots are reserved, in order: the dynamic-property-map
/// reference, then the engine-private hidden-storage reference.
let reservedSlotCount = 2
let hiddenStorageSlotCount = reservedSlotCount  // back-compat alias

let storageSlotCount (publicSlotCount: int) =
    publicSlotCount + reservedSlotCount

let publicSlotCapacityFromGcSlotCount (gcSlotCount: int) =
    // gcSlotCount includes shape id plus value slots. Two value slots are reserved
    // (dynamic-map ref, then hidden-storage ref).
    max 0 (gcSlotCount - 3)

let dynMapSlotIndexFromGcSlotCount (gcSlotCount: int) =
    publicSlotCapacityFromGcSlotCount gcSlotCount

let hiddenStorageSlotIndexFromGcSlotCount (gcSlotCount: int) =
    publicSlotCapacityFromGcSlotCount gcSlotCount + 1

let objectSize (publicSlotCount: int) =
    HEADER_SIZE + storageSlotCount publicSlotCount * SLOT_SIZE

let alignedObjectSize (publicSlotCount: int) =
    (objectSize publicSlotCount + objectAllocationAlignmentMask) &&& ~~~objectAllocationAlignmentMask

let objectSizeOverheadBeforeAlign =
    objectSize 0 + objectAllocationAlignmentMask

let shapeIdAddress (objPtr: nativeint) =
    objPtr + nativeint shapeIdOffset

let storageSlotAddress (objPtr: nativeint) (slotIndex: int) =
    objPtr + nativeint (HEADER_SIZE + slotIndex * SLOT_SIZE)

let readShapeId (objPtr: nativeint) =
    Marshal.ReadInt32(shapeIdAddress objPtr)

let writeShapeId (objPtr: nativeint) (shapeId: int32) =
    Marshal.WriteInt32(shapeIdAddress objPtr, shapeId)

let readStorageSlot (objPtr: nativeint) (slotIndex: int) =
    Marshal.ReadInt32(storageSlotAddress objPtr slotIndex)

let writeStorageSlot (objPtr: nativeint) (slotIndex: int) (value: int32) =
    Marshal.WriteInt32(storageSlotAddress objPtr slotIndex, value)

let copyStorageSlots (srcPtr: nativeint) (dstPtr: nativeint) (publicSlotCount: int) =
    for slot = 0 to storageSlotCount publicSlotCount - 1 do
        writeStorageSlot dstPtr slot (readStorageSlot srcPtr slot)

/// Initialize an object at the given pointer with empty shape
/// Writes uniform header at offset 0 so GC can correctly size/forward the object.
/// gcSlotCount = (totalObjectBytes - 4) / 4  (includes shapeId + all property slots)
let initObject (objPtr: nativeint) (gcSlotCount: int) =
    // Write uniform header: tag=2 (object), magic=0x42, slotCount
    let header = 2 ||| (0x42 <<< 8) ||| (gcSlotCount <<< 16)
    Marshal.WriteInt32(objPtr, header)
    writeShapeId objPtr (int32 (Js.Object.Shape.empty().Id))

/// Initialize public slots and the engine-private hidden-storage reference slot.
let initSlots (objPtr: nativeint) (publicSlotCount: int) =
    let undefinedBits = Js.Value.Tagged.jsUndefined
    for i = 0 to storageSlotCount publicSlotCount - 1 do
        writeStorageSlot objPtr i undefinedBits
