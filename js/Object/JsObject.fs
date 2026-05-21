/// Object allocation constants shared by the heap allocator and JIT runtime.
module Js.Object.JsObject

open System.Runtime.InteropServices

/// Size of object header (shape ID)
[<Literal>]
let HEADER_SIZE = 8

/// Size of each slot in heap (compressed 32-bit values)
[<Literal>]
let SLOT_SIZE = 4

/// Maximum number of slots per object (for initial allocation)
[<Literal>]
let MAX_SLOTS = 256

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
    Marshal.WriteInt32(objPtr + 4n, int32 (Js.Object.Shape.empty().Id))

/// Initialize object slots to undefined
let initSlots (objPtr: nativeint) (slotCount: int) =
    let undefinedBits = Js.Value.Tagged.jsUndefined
    for i = 0 to slotCount - 1 do
        let offset = HEADER_SIZE + i * SLOT_SIZE
        Marshal.WriteInt32(objPtr + nativeint offset, undefinedBits)
