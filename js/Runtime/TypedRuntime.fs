/// JS Runtime operations using typed pointers
/// These are quotation-compatible - QuoteLang compiles them to efficient machine code
module Js.Runtime.TypedRuntime

open Js.QuoteLang.TypedPtr

// ============================================================================
// Array Operations
// Layout: [packed:4 = tag:8|magic:8|length:16][companion:4][elem0:4][elem1:4]...
// ============================================================================

/// Get array length (from packed header bits 16-31)
let arrayLen (arrPtr: Ptr<JsArrayHeader>) : int32 =
    JsArray.length arrPtr

/// Get pointer to array element i
let arrayElemPtr (arrPtr: Ptr<JsArrayHeader>) (i: int64) : Ptr<JsArrayElem> =
    // Elements start after header (8 bytes)
    let elemsBase: Ptr<JsArrayElem> = arrPtr |> ptrAdd Sizes.ArrayHeader |> cast<JsArrayHeader, JsArrayElem>
    elemsBase |> ptrAdd (i * Sizes.ArrayElem)

/// Get array element
let arrayGet (arrPtr: Ptr<JsArrayHeader>) (i: int64) : int32 =
    arrayElemPtr arrPtr i |> fieldPtr (fun e -> e.Value) |> deref

/// Set array element
let arraySet (arrPtr: Ptr<JsArrayHeader>) (i: int64) (v: int32) : unit =
    let elemPtr = arrayElemPtr arrPtr i |> fieldPtr (fun e -> e.Value)
    store elemPtr v

/// Get array element with bounds check (returns 0 if out of bounds)
let arrayGetSafe (arrPtr: Ptr<JsArrayHeader>) (i: int64) : int32 =
    let len = int64 (arrayLen arrPtr)
    if i >= 0L && i < len then
        arrayGet arrPtr i
    else
        0  // undefined would be returned in real impl

// ============================================================================
// Object Operations
// Layout: [shape:4][slot0:4][slot1:4]...
// ============================================================================

/// Get object shape ID
let objectShape (objPtr: Ptr<JsObjectHeader>) : int32 =
    objPtr |> fieldPtr (fun h -> h.ShapeId) |> deref

/// Get pointer to object slot i
let objectSlotPtr (objPtr: Ptr<JsObjectHeader>) (i: int64) : Ptr<JsObjectSlot> =
    // Slots start after header (4 bytes)
    let slotsBase: Ptr<JsObjectSlot> = objPtr |> ptrAdd Sizes.ObjectHeader |> cast<JsObjectHeader, JsObjectSlot>
    slotsBase |> ptrAdd (i * Sizes.ObjectSlot)

/// Get object slot value
let objectSlot (objPtr: Ptr<JsObjectHeader>) (i: int64) : int32 =
    objectSlotPtr objPtr i |> fieldPtr (fun s -> s.Value) |> deref

/// Set object slot value
let objectSetSlot (objPtr: Ptr<JsObjectHeader>) (i: int64) (v: int32) : unit =
    let slotPtr = objectSlotPtr objPtr i |> fieldPtr (fun s -> s.Value)
    store slotPtr v

// ============================================================================
// String Operations
// Layout: [packed:4 = tag:8|magic:8|length:16][char0:2][char1:2]...
// ============================================================================

/// Get string length (from packed header bits 16-31)
let stringLen (strPtr: Ptr<JsStringHeader>) : int32 =
    JsString.length strPtr

/// Get pointer to string character i
let stringCharPtr (strPtr: Ptr<JsStringHeader>) (i: int64) : Ptr<JsStringChar> =
    // Characters start after header (8 bytes)
    let charsBase: Ptr<JsStringChar> = strPtr |> ptrAdd Sizes.StringHeader |> cast<JsStringHeader, JsStringChar>
    charsBase |> ptrAdd (i * Sizes.StringChar)

/// Get character at index (as int32 code point)
let stringChar (strPtr: Ptr<JsStringHeader>) (i: int64) : int32 =
    int32 (stringCharPtr strPtr i |> fieldPtr (fun c -> c.Char) |> deref)

// ============================================================================
// Memory Copy Operations
// ============================================================================

/// Copy n elements from src array to dst array
let arrayCopy
    (src: Ptr<JsArrayHeader>) (srcStart: int64)
    (dst: Ptr<JsArrayHeader>) (dstStart: int64)
    (count: int64) : unit =
    let mutable i = 0L
    while i < count do
        let v = arrayGet src (srcStart + i)
        arraySet dst (dstStart + i) v
        i <- i + 1L

/// Fill array range with value
let arrayFill (arrPtr: Ptr<JsArrayHeader>) (start: int64) (count: int64) (v: int32) : unit =
    let mutable i = 0L
    while i < count do
        arraySet arrPtr (start + i) v
        i <- i + 1L

// ============================================================================
// Inline Cache / Property Access
// ============================================================================

/// Property access with inline cache check
/// cacheShape: expected shape ID (from IC)
/// cacheSlot: slot index if shape matches
/// Returns: slot value if cache hit, or 0 for cache miss (caller handles slow path)
let icPropertyGet
    (objPtr: Ptr<JsObjectHeader>)
    (cacheShape: int32)
    (cacheSlot: int64) : int32 =
    let shape = objectShape objPtr
    if shape = cacheShape then
        objectSlot objPtr cacheSlot
    else
        0  // cache miss - caller calls slow path

/// Property set with inline cache check
let icPropertySet
    (objPtr: Ptr<JsObjectHeader>)
    (cacheShape: int32)
    (cacheSlot: int64)
    (value: int32) : int32 =
    let shape = objectShape objPtr
    if shape = cacheShape then
        objectSetSlot objPtr cacheSlot value
        1  // cache hit
    else
        0  // cache miss

// ============================================================================
// Example: Array.prototype.push (simplified)
// ============================================================================

/// Simplified array push - assumes array has space
/// Real impl would need to grow array
let arrayPush (arrPtr: Ptr<JsArrayHeader>) (value: int32) : int32 =
    let len = arrayLen arrPtr
    let newLen = len + 1
    // Store new element
    arraySet arrPtr (int64 len) value
    // Update length in packed header
    JsArray.setLength arrPtr newLen
    newLen

// ============================================================================
// Example: Array.prototype.pop (simplified)
// ============================================================================

/// Simplified array pop
let arrayPop (arrPtr: Ptr<JsArrayHeader>) : int32 =
    let len = arrayLen arrPtr
    if len > 0 then
        let newLen = len - 1
        let value = arrayGet arrPtr (int64 newLen)
        // Update length in packed header
        JsArray.setLength arrPtr newLen
        value
    else
        0  // undefined

// ============================================================================
// Example: Simple object property lookup by name hash
// ============================================================================

/// Shape descriptor (would be loaded from shape table)
[<Struct; System.Runtime.InteropServices.StructLayout(System.Runtime.InteropServices.LayoutKind.Sequential, Pack=4)>]
type ShapeEntry =
    val mutable NameHash: int32
    val mutable SlotIndex: int32

/// Linear search for property in shape (simplified)
/// Real impl uses hash table
let shapeFindSlot
    (shapePtr: Ptr<ShapeEntry>)
    (numProps: int64)
    (nameHash: int32) : int32 =
    let mutable i = 0L
    let mutable result = -1
    while i < numProps && result < 0 do
        let entryPtr = shapePtr |> ptrAdd (i * 8L)  // sizeof ShapeEntry = 8
        let hash = entryPtr |> fieldPtr (fun e -> e.NameHash) |> deref
        if hash = nameHash then
            result <- entryPtr |> fieldPtr (fun e -> e.SlotIndex) |> deref
        i <- i + 1L
    result
