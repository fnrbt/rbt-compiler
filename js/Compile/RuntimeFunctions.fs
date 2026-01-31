/// Runtime functions callable from JIT-compiled code
/// These handle object operations, allocation, etc.
module Js.Compile.RuntimeFunctions

open System
open System.Runtime.InteropServices
open Js.Value.Tagged
open Js.Object.Shape
open Js.Object.JsObject
open Js.Runtime.Heap

// ============================================================================
// Runtime Function Delegates
// ============================================================================

// Delegate types for runtime functions
type ObjNewDelegate = delegate of unit -> int64
type PropGetDelegate = delegate of int64 * int64 -> int64
type PropSetDelegate = delegate of int64 * int64 * int64 -> int64
type ArrNewDelegate = delegate of int64 -> int64
type ArrGetDelegate = delegate of int64 * int64 -> int64
type ArrSetDelegate = delegate of int64 * int64 * int64 -> int64

// ============================================================================
// Runtime Function Implementations
// ============================================================================

/// Allocate a new empty object
/// Returns: tagged heap pointer
let objNew () : int64 =
    let heap = get()
    let ptr = heap.AllocObject(8)  // Initial 8 slots
    initObject ptr
    initSlots ptr 8
    // Tag as heap pointer (set LSB)
    int64 ptr ||| 1L

/// Get property value by hash
/// obj: tagged heap pointer
/// propHash: property name hash
/// Returns: property value (tagged)
let propGet (obj: int64) (propHash: int64) : int64 =
    let undefBits = int64 (Undefined().Bits)
    if obj &&& 1L = 0L then
        // Not a heap pointer - return undefined
        undefBits
    else
        let ptr = nativeint (obj &&& ~~~1L)
        match getShape ptr with
        | Some shape ->
            // Look up property by hash (stored as string key)
            let propName = string propHash
            match shape.PropertyMap.TryGetValue(propName) with
            | true, slotIndex ->
                let value = readSlot ptr slotIndex
                int64 value.Bits
            | false, _ ->
                // Property not found - return undefined
                undefBits
        | None ->
            undefBits

/// Set property value by hash
/// obj: tagged heap pointer
/// propHash: property name hash
/// value: value to set (tagged)
/// Returns: the value (for chaining)
let propSet (obj: int64) (propHash: int64) (value: int64) : int64 =
    if obj &&& 1L = 0L then
        // Not a heap pointer - ignore
        value
    else
        let ptr = nativeint (obj &&& ~~~1L)
        match getShape ptr with
        | Some currentShape ->
            // Use hash as string key for property lookup
            let propName = string propHash

            match currentShape.PropertyMap.TryGetValue(propName) with
            | true, slotIndex ->
                // Property exists - update slot
                writeSlot ptr slotIndex (JsValue.FromBits(uint64 value))
                value
            | false, _ ->
                // Property doesn't exist - add it
                let newShape = addProperty currentShape propName
                writeShapeId ptr newShape.Id
                writeSlot ptr newShape.PropertyIndex (JsValue.FromBits(uint64 value))
                value
        | None ->
            value

/// Allocate a new array
/// len: length (as Smi - already shifted)
/// Returns: tagged heap pointer
let arrNew (len: int64) : int64 =
    let actualLen = int (len >>> 1)  // Decode Smi
    let heap = get()
    // Array: [length:8][elem0:8][elem1:8]...
    let size = 8 + actualLen * 8
    let ptr = heap.AllocRaw(size)
    // Write length
    Marshal.WriteInt64(ptr, len)  // Store as Smi
    // Initialize elements to undefined
    let undefBits = int64 (Undefined().Bits)
    for i = 0 to actualLen - 1 do
        Marshal.WriteInt64(ptr + nativeint (8 + i * 8), undefBits)
    int64 ptr ||| 1L

/// Get array element by index
/// arr: tagged heap pointer
/// idx: index (as Smi)
/// Returns: element value (tagged)
let arrGet (arr: int64) (idx: int64) : int64 =
    let undefBits = int64 (Undefined().Bits)
    if arr &&& 1L = 0L then
        undefBits
    else
        let ptr = nativeint (arr &&& ~~~1L)
        let actualIdx = int (idx >>> 1)  // Decode Smi
        let len = int (Marshal.ReadInt64(ptr) >>> 1)
        if actualIdx < 0 || actualIdx >= len then
            undefBits
        else
            Marshal.ReadInt64(ptr + nativeint (8 + actualIdx * 8))

/// Set array element by index
/// arr: tagged heap pointer
/// idx: index (as Smi)
/// value: value to set (tagged)
/// Returns: the value (for chaining)
let arrSet (arr: int64) (idx: int64) (value: int64) : int64 =
    if arr &&& 1L = 0L then
        value
    else
        let ptr = nativeint (arr &&& ~~~1L)
        let actualIdx = int (idx >>> 1)  // Decode Smi
        let len = int (Marshal.ReadInt64(ptr) >>> 1)
        if actualIdx >= 0 && actualIdx < len then
            Marshal.WriteInt64(ptr + nativeint (8 + actualIdx * 8), value)
        value

// ============================================================================
// Address Registry
// ============================================================================

/// Keep delegates alive to prevent GC
let mutable private delegates : obj list = []

/// Get function pointer for a delegate
let private getFuncPtr<'D when 'D :> Delegate> (d: 'D) : int64 =
    delegates <- (d :> obj) :: delegates
    let ptr = Marshal.GetFunctionPointerForDelegate(d)
    int64 ptr

/// Registry of runtime function addresses
type RuntimeRegistry = {
    ObjNew: int64
    PropGet: int64
    PropSet: int64
    ArrNew: int64
    ArrGet: int64
    ArrSet: int64
}

/// Create runtime registry with function addresses
let createRegistry () : RuntimeRegistry =
    // Ensure heap is initialized
    initDefault()

    {
        ObjNew = getFuncPtr (ObjNewDelegate objNew)
        PropGet = getFuncPtr (PropGetDelegate propGet)
        PropSet = getFuncPtr (PropSetDelegate propSet)
        ArrNew = getFuncPtr (ArrNewDelegate arrNew)
        ArrGet = getFuncPtr (ArrGetDelegate arrGet)
        ArrSet = getFuncPtr (ArrSetDelegate arrSet)
    }

/// Lookup runtime function address by name
let lookupAddress (registry: RuntimeRegistry) (name: string) : int64 option =
    match name with
    | "$obj_new" -> Some registry.ObjNew
    | "$prop_get" -> Some registry.PropGet
    | "$prop_set" -> Some registry.PropSet
    | "$arr_new" -> Some registry.ArrNew
    | "$arr_get" -> Some registry.ArrGet
    | "$arr_set" -> Some registry.ArrSet
    | _ -> None
