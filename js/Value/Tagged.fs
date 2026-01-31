/// 32-bit tagged value representation for JavaScript values
///
/// Uses Smi (small integer) tagging for fast integer operations:
/// - Smi (31-bit signed int): xxxxxxxxx...xxx0 (LSB = 0)
/// - Heap pointer:            xxxxxxxxx...xxx1 (LSB = 1)
///
/// Heap objects include:
/// - HeapNumber (boxed double)
/// - String
/// - Object
/// - Function
/// - Special values (null, undefined, true, false)
module Js.Value.Tagged

open System
open System.Runtime.InteropServices

/// Type alias for value bits in registers (always 64-bit)
/// V8-style pointer compression: 64-bit in registers, 32-bit in heap
type ValueBits = uint64

/// Compressed value bits for heap storage (32-bit)
type CompressedBits = uint32

/// Heap base address for pointer compression (set at initialization)
let mutable heapBase: nativeint = 0n

/// Initialize heap base for pointer compression
let initHeapBase (base_: nativeint) =
    heapBase <- base_

/// Pointer compression helpers (V8-style)
module Compression =
    /// Compress 64-bit value to 32-bit for heap storage
    let inline compress (bits: ValueBits) : CompressedBits =
        if (bits &&& 1UL) = 0UL then
            // Smi: LSB=0, just truncate to 32 bits
            uint32 bits
        else
            // Pointer: LSB=1, subtract heap base and truncate
            uint32 ((nativeint bits) - heapBase)

    /// Decompress 32-bit heap value to 64-bit register value
    let inline decompress (compressed: CompressedBits) : ValueBits =
        if (compressed &&& 1u) = 0u then
            // Smi: LSB=0, sign-extend to 64 bits
            uint64 (int32 compressed)
        else
            // Pointer: LSB=1, add heap base
            uint64 (heapBase + nativeint compressed)

/// Marshal helpers for reading/writing compressed values from heap
module ValueBitsMarshaling =
    /// Read compressed value from heap and decompress to 64-bit
    let inline read (ptr: nativeint) : ValueBits =
        let compressed = uint32 (Marshal.ReadInt32(ptr))
        Compression.decompress compressed

    /// Compress 64-bit value and write to heap as 32-bit
    let inline write (ptr: nativeint) (bits: ValueBits) =
        let compressed = Compression.compress bits
        Marshal.WriteInt32(ptr, int32 compressed)

/// A JavaScript value encoded in ValueBits (Smi or heap pointer)
[<Struct; StructLayout(LayoutKind.Explicit)>]
type JsValue =
    [<FieldOffset(0)>]
    val mutable Bits: ValueBits

    /// Create from raw bits
    static member FromBits(bits: ValueBits) =
        let mutable v = Unchecked.defaultof<JsValue>
        v.Bits <- bits
        v

    /// Check if this is a Smi (small integer)
    member inline this.IsSmi = (this.Bits &&& 1UL) = 0UL

    /// Check if this is a heap pointer
    member inline this.IsHeapObject = (this.Bits &&& 1UL) = 1UL

    /// Get Smi value (only valid if IsSmi)
    member inline this.ToSmi() = int32 this.Bits >>> 1

    /// Get heap pointer (only valid if IsHeapObject) - full 64-bit address with tag cleared
    member inline this.ToPointer() = nativeint (this.Bits &&& ~~~1UL)

    override this.ToString() =
        if this.IsSmi then
            sprintf "%d" (this.ToSmi())
        elif this.IsHeapObject then
            sprintf "[HeapObject 0x%08X]" this.Bits
        else
            "[Invalid]"

/// Heap object header (first word of every heap object)
[<Struct>]
type HeapObjectHeader = {
    /// Object type tag
    Tag: byte
    /// Flags (unused for now)
    Flags: byte
    /// Size in bytes (including header)
    Size: uint16
}

/// Heap object types
[<RequireQualifiedAccess>]
module HeapTag =
    [<Literal>]
    let HeapNumber = 0uy
    [<Literal>]
    let String = 1uy
    [<Literal>]
    let Object = 2uy
    [<Literal>]
    let Function = 3uy
    [<Literal>]
    let Null = 4uy
    [<Literal>]
    let Undefined = 5uy
    [<Literal>]
    let True = 6uy
    [<Literal>]
    let False = 7uy

/// HeapNumber: boxed double (for floats and large integers)
[<Struct; StructLayout(LayoutKind.Sequential)>]
type HeapNumber = {
    Header: HeapObjectHeader
    Value: float
}

/// Read heap object header
let inline readHeader (ptr: nativeint) : HeapObjectHeader =
    let bits = Marshal.ReadInt32(ptr)
    { Tag = byte bits
      Flags = byte (bits >>> 8)
      Size = uint16 (bits >>> 16) }

/// Read HeapNumber value
let inline readHeapNumber (ptr: nativeint) : float =
    Marshal.ReadInt64(ptr + 4n) |> BitConverter.Int64BitsToDouble

/// Check if heap object is a specific type
let inline isHeapTag (ptr: nativeint) (tag: byte) =
    (Marshal.ReadByte(ptr) = tag)

// ============================================================================
// Construction helpers
// ============================================================================

/// Create Smi from int32 (no allocation if fits in 31 bits)
let inline ofInt32 (n: int32) : JsValue =
    if n >= -0x40000000 && n <= 0x3FFFFFFF then
        // Fits in Smi range (31-bit signed)
        // Sign-extend to 64 bits for register representation
        let smi64 = int64 (n <<< 1)
        JsValue.FromBits(uint64 smi64)
    else
        // Out of range - need to allocate HeapNumber
        // For now, just clamp (we'll fix this when we add allocation)
        JsValue.FromBits(0UL)

/// Create value from double (allocates HeapNumber)
let ofDouble (d: float) : JsValue =
    // Check if it's a small integer
    if d = Math.Floor(d) && d >= -1073741824.0 && d <= 1073741823.0 then
        ofInt32 (int32 d)
    else
        // Need to allocate HeapNumber
        // For now, return 0 (we'll implement allocation next)
        JsValue.FromBits(Unchecked.defaultof<ValueBits>)

/// Create value from heap pointer (64-bit address with LSB=1 tag)
let inline ofPointer (ptr: nativeint) : JsValue =
    JsValue.FromBits((uint64 ptr) ||| 1UL)

// Special values are at fixed offsets in the reserved first 8 bytes of heap:
// null at offset 0, undefined at 2, true at 4, false at 6
// These are tagged pointers (address | 1) to those positions
module SpecialValueOffsets =
    let NullOffset = 0n
    let UndefinedOffset = 2n
    let TrueOffset = 4n
    let FalseOffset = 6n

/// Get null pointer (heapBase + 0)
let inline private nullPtr() = heapBase + SpecialValueOffsets.NullOffset
/// Get undefined pointer (heapBase + 2)
let inline private undefinedPtr() = heapBase + SpecialValueOffsets.UndefinedOffset
/// Get true pointer (heapBase + 4)
let inline private truePtr() = heapBase + SpecialValueOffsets.TrueOffset
/// Get false pointer (heapBase + 6)
let inline private falsePtr() = heapBase + SpecialValueOffsets.FalseOffset

/// Null value
let inline Null() = ofPointer (nullPtr())
/// Undefined value
let inline Undefined() = ofPointer (undefinedPtr())
/// True value
let inline True() = ofPointer (truePtr())
/// False value
let inline False() = ofPointer (falsePtr())

/// Create boolean value
let inline ofBool (b: bool) = if b then True() else False()

/// Create value from object pointer
let inline ofObject (ptr: nativeint) : JsValue = ofPointer ptr

/// Create value from string pointer
let inline ofString (ptr: nativeint) : JsValue = ofPointer ptr

/// Create value from function ID (stored as heap object)
let inline ofFunction (functionId: int) : JsValue =
    // For now, encode function ID as a tagged pointer-like value
    // In reality, this should allocate a function heap object
    JsValue.FromBits((uint64 functionId <<< 1) ||| 1UL)

// ============================================================================
// Type checking
// ============================================================================

/// Check if value is null
let inline isNull (v: JsValue) =
    v.IsHeapObject && v.ToPointer() = nullPtr()

/// Check if value is undefined
let inline isUndefined (v: JsValue) =
    v.IsHeapObject && v.ToPointer() = undefinedPtr()

/// Check if value is boolean
let inline isBool (v: JsValue) =
    v.IsHeapObject && (v.ToPointer() = truePtr() || v.ToPointer() = falsePtr())

/// Check if a pointer is a special value (null, undefined, true, false)
/// Special values are at fixed offsets 0, 2, 4, 6 from heapBase
let inline private isSpecialValuePtr (ptr: nativeint) =
    let offset = ptr - heapBase
    offset >= 0n && offset < 8n

/// Check if value is number (Smi or HeapNumber)
let inline isNumber (v: JsValue) =
    if v.IsSmi then true
    elif v.IsHeapObject then
        let ptr = v.ToPointer()
        // Special values are not numbers (except true=1, false=0 in numeric context, but that's coercion)
        not (isSpecialValuePtr ptr) && isHeapTag ptr HeapTag.HeapNumber
    else false

/// Check if value is string
let inline isString (v: JsValue) =
    v.IsHeapObject &&
    let ptr = v.ToPointer() in not (isSpecialValuePtr ptr) && isHeapTag ptr HeapTag.String

/// Check if value is object
let inline isObject (v: JsValue) =
    v.IsHeapObject &&
    let ptr = v.ToPointer() in not (isSpecialValuePtr ptr) && isHeapTag ptr HeapTag.Object

/// Check if value is function
let inline isFunction (v: JsValue) =
    v.IsHeapObject &&
    let ptr = v.ToPointer() in not (isSpecialValuePtr ptr) && isHeapTag ptr HeapTag.Function

// ============================================================================
// Conversions
// ============================================================================

/// Convert to number (Smi or HeapNumber)
let inline toNumber (v: JsValue) : float =
    if v.IsSmi then
        float (v.ToSmi())
    elif v.IsHeapObject then
        let ptr = v.ToPointer()
        if isHeapTag ptr HeapTag.HeapNumber then
            readHeapNumber ptr
        elif ptr = truePtr() then 1.0
        elif ptr = falsePtr() then 0.0
        elif ptr = nullPtr() then 0.0
        elif ptr = undefinedPtr() then Double.NaN
        else Double.NaN  // Object, String, etc.
    else 0.0

/// Convert to boolean (JavaScript truthiness)
let inline toBool (v: JsValue) : bool =
    if v.IsSmi then
        v.ToSmi() <> 0
    elif v.IsHeapObject then
        let ptr = v.ToPointer()
        if ptr = falsePtr() || ptr = nullPtr() || ptr = undefinedPtr() then
            false
        else
            true  // Objects, non-empty strings, etc. are truthy
    else false

/// Convert to int32 (truncates if float)
let toInt32 (v: JsValue) : int32 =
    int32 (toNumber v)

// ============================================================================
// Property accessors for compatibility
// ============================================================================

/// Check if value is truthy (JavaScript semantics)
let inline isTruthy (v: JsValue) = toBool v

// Extension methods for JsValue
type JsValue with
    /// Check various types
    member this.IsInt32 = this.IsSmi
    member this.IsDouble =
        this.IsHeapObject &&
        let ptr = this.ToPointer() in not (isSpecialValuePtr ptr) && isHeapTag ptr HeapTag.HeapNumber
    member this.IsNumber = isNumber this
    member this.IsObject = isObject this
    member this.IsString = isString this
    member this.IsNull = isNull this
    member this.IsUndefined = isUndefined this
    member this.IsBool = isBool this
    member this.IsFunction = isFunction this
    member this.IsTruthy = isTruthy this

    /// Conversions
    member this.AsDouble = toNumber this
    member this.ToBool() = toBool this
    member this.ToInt32() = toInt32 this
    member this.ToFunctionId() =
        if this.IsFunction then
            // Read function ID from heap object
            Marshal.ReadInt32(this.ToPointer() + 4n)
        else 0
