/// 3-bit tagged value representation for JavaScript values
///
/// Uses 3 low bits for type tagging (8-byte aligned heap):
/// - 000 = Heap pointer (8-byte aligned)
/// - 001 = Smi (small integer, upper bits hold int29)
/// - 010 = null
/// - 011 = undefined
/// - 100 = false
/// - 101 = true
/// - 110 = reserved
/// - 111 = reserved
module Js.Value.Tagged

open System
open System.Runtime.InteropServices

/// Type alias for value bits in registers (always 64-bit)
type ValueBits = int64

// ============================================================================
// Tag Constants
// ============================================================================

module Tag =
    [<Literal>]
    let Heap      = 0b000L
    [<Literal>]
    let Smi       = 0b001L
    [<Literal>]
    let Null      = 0b010L
    [<Literal>]
    let Undefined = 0b011L
    [<Literal>]
    let False     = 0b100L
    [<Literal>]
    let True      = 0b101L
    [<Literal>]
    let Reserved1 = 0b110L
    [<Literal>]
    let Reserved2 = 0b111L
    [<Literal>]
    let Mask      = 0b111L

// ============================================================================
// Tag Checking
// ============================================================================

/// Get the 3-bit tag from a value
let inline getTag (v: int64) = v &&& Tag.Mask

/// Check if value is a heap pointer (tag = 000)
let inline isHeap (v: int64) = getTag v = Tag.Heap && v <> 0L

/// Check if value is a small integer (tag = 001)
let inline isSmi (v: int64) = getTag v = Tag.Smi

/// Check if value is null (exact value = 010)
let inline isNull (v: int64) = v = Tag.Null

/// Check if value is undefined (exact value = 011)
let inline isUndefined (v: int64) = v = Tag.Undefined

/// Check if value is a boolean (tag = 10x, i.e. false or true)
let inline isBool (v: int64) = (v &&& 0b110L) = 0b100L

/// Check if value is true (exact value = 101)
let inline isTrue (v: int64) = v = Tag.True

/// Check if value is false (exact value = 100)
let inline isFalse (v: int64) = v = Tag.False

// ============================================================================
// Value Construction
// ============================================================================

/// Create a Smi from an int32 (shifts left by 3, sets tag = 001)
let inline mkSmi (n: int32) : int64 = (int64 n <<< 3) ||| Tag.Smi

/// Create a heap pointer value (pointer must be 8-byte aligned)
let inline mkHeap (ptr: int64) : int64 = ptr  // Already has low 3 bits = 0

/// Create a boolean value
let inline mkBool (b: bool) : int64 = if b then Tag.True else Tag.False

/// Null constant
let jsNull : int64 = Tag.Null

/// Undefined constant
let jsUndefined : int64 = Tag.Undefined

/// True constant
let jsTrue : int64 = Tag.True

/// False constant
let jsFalse : int64 = Tag.False

// ============================================================================
// Value Extraction
// ============================================================================

/// Extract the integer value from a Smi (arithmetic right shift by 3)
let inline smiValue (v: int64) : int32 = int32 (v >>> 3)

/// Extract the heap pointer from a heap value (just return it - low 3 bits are 0)
let inline heapPtr (v: int64) : int64 = v

/// Extract boolean value
let inline boolValue (v: int64) : bool = v = Tag.True

// ============================================================================
// Heap Object Tags (first byte of heap object header)
// ============================================================================

[<RequireQualifiedAccess>]
module HeapTag =
    [<Literal>]
    let Number = 0uy
    [<Literal>]
    let String = 1uy
    [<Literal>]
    let Object = 2uy
    [<Literal>]
    let Function = 3uy
    [<Literal>]
    let Array = 4uy

// ============================================================================
// Heap Object Header (64-bit, read in one load)
// Layout: [tag:8][flags:8][reserved:16][payload:32]
// ============================================================================

/// Read heap object header tag byte
let inline readHeapTag (ptr: int64) : byte =
    Marshal.ReadByte(nativeint ptr)

/// Read heap object header payload (upper 32 bits for length/shapeId/funcId)
let inline readHeapPayload (ptr: int64) : int32 =
    Marshal.ReadInt32(nativeint ptr + 4n)

/// Read full 64-bit header
let inline readHeader64 (ptr: int64) : int64 =
    Marshal.ReadInt64(nativeint ptr)

// ============================================================================
// Heap base for pointer decompression (V8-style)
// ============================================================================

/// Heap base address for pointer compression (set at initialization)
let mutable heapBase: nativeint = 0n

/// Initialize heap base for pointer compression
let initHeapBase (base_: nativeint) =
    heapBase <- base_

// ============================================================================
// HeapNumber operations
// ============================================================================

/// Read float64 value from HeapNumber (stored at offset 4, after uniform header)
let inline readHeapNumber (ptr: int64) : float =
    Marshal.ReadInt64(nativeint ptr + 4n) |> BitConverter.Int64BitsToDouble

// ============================================================================
// Type checking helpers
// ============================================================================

/// Check if value is a number (Smi or HeapNumber)
let inline isNumber (v: int64) : bool =
    if isSmi v then true
    elif isHeap v then readHeapTag v = HeapTag.Number
    else false

/// Check if value is a string
let inline isString (v: int64) : bool =
    isHeap v && readHeapTag v = HeapTag.String

/// Check if value is an object
let inline isObject (v: int64) : bool =
    isHeap v && readHeapTag v = HeapTag.Object

/// Check if value is a function
let inline isFunction (v: int64) : bool =
    isHeap v && readHeapTag v = HeapTag.Function

/// Check if value is an array
let inline isArray (v: int64) : bool =
    isHeap v && readHeapTag v = HeapTag.Array

// ============================================================================
// Conversions
// ============================================================================

/// Convert to number (Smi or HeapNumber)
let inline toNumber (v: int64) : float =
    if isSmi v then
        float (smiValue v)
    elif isHeap v && readHeapTag v = HeapTag.Number then
        readHeapNumber v
    elif isTrue v then 1.0
    elif isFalse v then 0.0
    elif isNull v then 0.0
    elif isUndefined v then Double.NaN
    else Double.NaN

/// Convert to boolean (JavaScript truthiness)
let inline toBool (v: int64) : bool =
    if isSmi v then smiValue v <> 0
    elif isTrue v then true
    elif isFalse v || isNull v || isUndefined v then false
    elif isHeap v then true  // Objects, non-empty strings, etc. are truthy
    else false

/// Convert to int32 (truncates if float)
let toInt32 (v: int64) : int32 =
    int32 (toNumber v)

// ============================================================================
// Legacy JsValue struct (for gradual migration)
// ============================================================================

/// A JavaScript value encoded in ValueBits (Smi or heap pointer)
[<Struct; StructLayout(LayoutKind.Explicit)>]
type JsValue =
    [<FieldOffset(0)>]
    val mutable Bits: int64

    /// Create from raw bits
    static member FromBits(bits: int64) =
        let mutable v = Unchecked.defaultof<JsValue>
        v.Bits <- bits
        v

    /// Check if this is a Smi (small integer)
    member inline this.IsSmi = isSmi this.Bits

    /// Check if this is a heap pointer
    member inline this.IsHeapObject = isHeap this.Bits

    /// Get Smi value (only valid if IsSmi)
    member inline this.ToSmi() = smiValue this.Bits

    /// Get heap pointer (only valid if IsHeapObject)
    member inline this.ToPointer() = nativeint (heapPtr this.Bits)

    override this.ToString() =
        if this.IsSmi then sprintf "%d" (this.ToSmi())
        elif isFunction this.Bits then "function"
        elif this.IsHeapObject then sprintf "[HeapObject 0x%08X]" this.Bits
        elif isNull this.Bits then "null"
        elif isUndefined this.Bits then "undefined"
        elif isTrue this.Bits then "true"
        elif isFalse this.Bits then "false"
        else "[Invalid]"

// ============================================================================
// Construction helpers (JsValue)
// ============================================================================

/// Create Smi from int32
let inline ofInt32 (n: int32) : JsValue =
    JsValue.FromBits(mkSmi n)

/// Create value from double (allocates HeapNumber if needed)
let ofDouble (d: float) : JsValue =
    // Check if it's a small integer that fits in 29 bits
    if d = Math.Floor(d) && d >= -268435456.0 && d <= 268435455.0 then
        ofInt32 (int32 d)
    else
        // Need to allocate HeapNumber - return undefined for now
        JsValue.FromBits(jsUndefined)

/// Create value from heap pointer
let inline ofPointer (ptr: nativeint) : JsValue =
    JsValue.FromBits(mkHeap (int64 ptr))

/// Null value
let inline Null() = JsValue.FromBits(jsNull)

/// Undefined value
let inline Undefined() = JsValue.FromBits(jsUndefined)

/// True value
let inline True() = JsValue.FromBits(jsTrue)

/// False value
let inline False() = JsValue.FromBits(jsFalse)

/// Create boolean value
let inline ofBool (b: bool) = JsValue.FromBits(mkBool b)

/// Create value from object pointer
let inline ofObject (ptr: nativeint) : JsValue = ofPointer ptr

/// Create value from string pointer
let inline ofString (ptr: nativeint) : JsValue = ofPointer ptr

/// Create value from function pointer
let inline ofFunction (ptr: nativeint) : JsValue = ofPointer ptr

/// Create value from a function ID (for builtins)
/// Function objects are heap objects with HeapTag.Function
let ofFunctionId (funcId: int32) : JsValue =
    // For now, just encode the function ID as a Smi
    // TODO: Allocate proper function object on heap
    JsValue.FromBits(mkSmi funcId)

// ============================================================================
// JsValue extensions
// ============================================================================

type JsValue with
    member this.IsInt32 = this.IsSmi
    member this.IsDouble = isHeap this.Bits && readHeapTag this.Bits = HeapTag.Number
    member this.IsNumber = isNumber this.Bits
    member this.IsObject = isObject this.Bits
    member this.IsString = isString this.Bits
    member this.IsNull = isNull this.Bits
    member this.IsUndefined = isUndefined this.Bits
    member this.IsBool = isBool this.Bits
    member this.IsFunction = isFunction this.Bits
    member this.IsArray = isArray this.Bits
    member this.IsTruthy = toBool this.Bits

    member this.AsDouble = toNumber this.Bits
    member this.ToBool() = toBool this.Bits
    member this.ToInt32() = toInt32 this.Bits

// ============================================================================
// Convenience overloads for JsValue
// ============================================================================

/// Convert JsValue to number (float64)
let inline toNumberV (v: JsValue) : float = toNumber v.Bits

/// Convert JsValue to boolean
let inline toBoolV (v: JsValue) : bool = toBool v.Bits

/// Convert JsValue to int32
let inline toInt32V (v: JsValue) : int32 = toInt32 v.Bits

/// Check if JsValue is a Smi
let inline isSmiV (v: JsValue) : bool = isSmi v.Bits

/// Check if JsValue is a heap pointer
let inline isHeapV (v: JsValue) : bool = isHeap v.Bits

/// Check if JsValue is null
let inline isNullV (v: JsValue) : bool = isNull v.Bits

/// Check if JsValue is undefined
let inline isUndefinedV (v: JsValue) : bool = isUndefined v.Bits

/// Check if JsValue is a boolean
let inline isBoolV (v: JsValue) : bool = isBool v.Bits

// ============================================================================
// ValueBits marshaling (for compressed 32-bit slot storage)
// ============================================================================

module ValueBitsMarshaling =
    /// Read 32-bit compressed value and decompress to 64-bit ValueBits
    /// Compression scheme:
    /// - Smi: stored as-is (tag in low 3 bits, value in upper 29 bits)
    /// - null/undefined/true/false: stored as-is (just the tag value)
    /// - Heap pointer: stored as 32-bit offset from heapBase, tag=000
    let inline read (ptr: nativeint) : int64 =
        let compressed = Marshal.ReadInt32(ptr)
        let tag = compressed &&& 0b111
        if tag = 0 && compressed <> 0 then
            // Heap pointer: decompress by adding heap base
            int64 heapBase + int64 compressed
        else
            // Smi, null, undefined, true, false - sign extend to 64-bit
            int64 compressed

    /// Compress and write 64-bit ValueBits to 32-bit slot
    let inline write (ptr: nativeint) (value: int64) =
        let tag = value &&& 0b111L
        let compressed =
            if tag = 0L && value <> 0L then
                // Heap pointer: compress to 32-bit offset from heapBase
                int32 (value - int64 heapBase)
            else
                // Smi, null, undefined, true, false - just truncate
                int32 value
        Marshal.WriteInt32(ptr, compressed)
