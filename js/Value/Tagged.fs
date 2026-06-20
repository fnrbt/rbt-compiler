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

/// Type alias for value bits (32-bit tagged value)
type ValueBits = int32

// ============================================================================
// Tag Constants (int64 for use in quotation arithmetic / HL.Lit)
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
    let Symbol    = 0b110L
    [<Literal>]
    let Reserved2 = 0b111L
    [<Literal>]
    let Mask      = 0b111L

// ============================================================================
// Tag Checking
// ============================================================================

/// Get the 3-bit tag from a 32-bit value
let inline getTag (v: int32) = int64 (v &&& 0b111)

/// Check if value is a heap pointer (tag = 000)
let inline isHeap (v: int32) = getTag v = Tag.Heap && v <> 0

/// Check if value is a small integer (tag = 001)
let inline isSmi (v: int32) = getTag v = Tag.Smi

/// Check if value is null (exact value = 010)
let inline isNull (v: int32) = int64 v = Tag.Null

/// Check if value is undefined (exact value = 011)
let inline isUndefined (v: int32) = int64 v = Tag.Undefined

/// Check if value is a boolean (tag = 10x, i.e. false or true)
let inline isBool (v: int32) = (v &&& 0b110) = 0b100

/// Check if value is true (exact value = 101)
let inline isTrue (v: int32) = int64 v = Tag.True

/// Check if value is false (exact value = 100)
let inline isFalse (v: int32) = int64 v = Tag.False

// ============================================================================
// Value Construction
// ============================================================================

/// Create a Smi from an int32 (shifts left by 3, sets tag = 001)
let inline mkSmi (n: int32) : int32 = (n <<< 3) ||| int32 Tag.Smi

/// Create a heap pointer value from a 32-bit offset (must be 8-byte aligned)
let inline mkHeap (offset: int32) : int32 = offset  // Already has low 3 bits = 0

/// Create a boolean value
let inline mkBool (b: bool) : int32 = if b then int32 Tag.True else int32 Tag.False

/// Create a well-known symbol immediate from an ID
/// Encoding: (id << 3) | 0b110  e.g. Symbol.iterator = (1 << 3) | 6 = 14
let inline mkSymbol (id: int32) : int32 = (id <<< 3) ||| int32 Tag.Symbol

/// Extract symbol ID from a well-known symbol immediate
let inline symbolId (v: int32) : int32 = v >>> 3

/// Check if value is a well-known symbol immediate (tag = 110)
let inline isSymbolImmediate (v: int32) = getTag v = Tag.Symbol

/// Well-known symbol IDs
module WellKnownSymbol =
    [<Literal>]
    let Iterator = 1
    [<Literal>]
    let ToPrimitive = 2
    [<Literal>]
    let ToStringTag = 3
    [<Literal>]
    let HasInstance = 4

/// Null constant
let jsNull : int32 = int32 Tag.Null

/// Undefined constant
let jsUndefined : int32 = int32 Tag.Undefined

/// True constant
let jsTrue : int32 = int32 Tag.True

/// False constant
let jsFalse : int32 = int32 Tag.False

// ============================================================================
// Value Extraction
// ============================================================================

/// Extract the integer value from a Smi (arithmetic right shift by 3)
let inline smiValue (v: int32) : int32 = v >>> 3

/// Extract the heap offset from a heap value (just return it - low 3 bits are 0)
let inline heapPtr (v: int32) : int32 = v

/// Extract boolean value
let inline boolValue (v: int32) : bool = int64 v = Tag.True

// ============================================================================
// Heap base for pointer decompression (V8-style)
// ============================================================================

/// Heap base address for pointer compression (set at initialization)
let mutable heapBase: nativeint = 0n

/// Initialize heap base for pointer compression
let initHeapBase (base_: nativeint) =
    heapBase <- base_

/// Convert a 32-bit heap offset to an absolute address using the heap base
let inline heapAbsolute (v: int32) : int64 = int64 heapBase + int64 v

/// Convert an absolute heap address to a compressed heap offset.
let inline heapOffsetOfAbsolute (ptr: nativeint) : int32 =
    int32 (int64 ptr - int64 heapBase)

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
    [<Literal>]
    let Symbol = 5uy
    [<Literal>]
    let RegExp = 6uy
    [<Literal>]
    let FSharpAggregate = 10uy
    [<Literal>]
    let FSharpByteArray = 11uy

// ============================================================================
// Heap Object Header (64-bit, read in one load)
// Layout: [tag:8][flags:8][reserved:16][payload:32]
// ============================================================================

/// Read heap object header tag byte (ptr is absolute address)
let inline readHeapTag (ptr: int64) : byte =
    Marshal.ReadByte(nativeint ptr)

/// Read heap object header tag byte from a 32-bit Val (converts to absolute)
let inline readHeapTagVal (v: int32) : byte =
    Marshal.ReadByte(nativeint (heapAbsolute v))

/// Read heap object header payload (upper 32 bits for length/shapeId/funcId)
let inline readHeapPayload (ptr: int64) : int32 =
    Marshal.ReadInt32(nativeint ptr + 4n)

/// Read full 64-bit header
let inline readHeader64 (ptr: int64) : int64 =
    Marshal.ReadInt64(nativeint ptr)

// ============================================================================
// HeapNumber operations
// ============================================================================

/// Read float64 value from HeapNumber (stored at offset 4, after uniform header)
/// ptr is absolute address
let inline readHeapNumber (ptr: int64) : float =
    Marshal.ReadInt64(nativeint ptr + 4n) |> BitConverter.Int64BitsToDouble

// ============================================================================
// Type checking helpers (operate on 32-bit Val)
// ============================================================================

/// Check if value is a number (Smi or HeapNumber)
let inline isNumber (v: int32) : bool =
    if isSmi v then true
    elif isHeap v then readHeapTagVal v = HeapTag.Number
    else false

/// Check if value is a string
let inline isString (v: int32) : bool =
    isHeap v && readHeapTagVal v = HeapTag.String

/// Check if value is an object
let inline isObject (v: int32) : bool =
    isHeap v && readHeapTagVal v = HeapTag.Object

/// Check if value is a function
let inline isFunction (v: int32) : bool =
    isHeap v && readHeapTagVal v = HeapTag.Function

/// Check if value is an array
let inline isArray (v: int32) : bool =
    isHeap v && readHeapTagVal v = HeapTag.Array

// ============================================================================
// Conversions
// ============================================================================

/// Convert to number (Smi or HeapNumber)
let inline toNumber (v: int32) : float =
    if isSmi v then
        float (smiValue v)
    elif isHeap v then
        let absPtr = heapAbsolute v
        if readHeapTag absPtr = HeapTag.Number then readHeapNumber absPtr
        else Double.NaN
    elif isTrue v then 1.0
    elif isFalse v then 0.0
    elif isNull v then 0.0
    elif isUndefined v then Double.NaN
    else Double.NaN

/// Convert to boolean (JavaScript truthiness)
let inline toBool (v: int32) : bool =
    if isSmi v then smiValue v <> 0
    elif isTrue v then true
    elif isFalse v || isNull v || isUndefined v then false
    elif isHeap v then true  // Objects, non-empty strings, etc. are truthy
    else false

/// Convert to int32 (truncates if float)
let toInt32 (v: int32) : int32 =
    int32 (toNumber v)

// ============================================================================
// Raw JsValue compatibility wrapper
// ============================================================================

/// A JavaScript value encoded in ValueBits (Smi or heap pointer, 32-bit)
[<Struct; StructLayout(LayoutKind.Explicit)>]
type JsValue =
    [<FieldOffset(0)>]
    val mutable Bits: int32

    /// Create from raw 32-bit bits
    static member FromBits(bits: int32) =
        let mutable v = Unchecked.defaultof<JsValue>
        v.Bits <- bits
        v

    /// Check if this is a Smi (small integer)
    member inline this.IsSmi = isSmi this.Bits

    /// Check if this is a heap pointer
    member inline this.IsHeapObject = isHeap this.Bits

    /// Get Smi value (only valid if IsSmi)
    member inline this.ToSmi() = smiValue this.Bits

    /// Get absolute heap pointer (only valid if IsHeapObject)
    member inline this.ToPointer() = nativeint (heapAbsolute this.Bits)

    override this.ToString() =
        if this.IsSmi then sprintf "%d" (this.ToSmi())
        elif isSymbolImmediate this.Bits then sprintf "Symbol(%d)" (symbolId this.Bits)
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

let inline private makeJsValue (bits: int32) =
    let mutable v = Unchecked.defaultof<JsValue>
    v.Bits <- bits
    v

/// Create Smi from int32
let inline ofInt32 (n: int32) : JsValue =
    makeJsValue (mkSmi n)

/// Create value from double (allocates HeapNumber if needed)
let ofDouble (d: float) : JsValue =
    // Check if it's a small integer that fits in 29 bits
    if d = Math.Floor(d) && d >= -268435456.0 && d <= 268435455.0 then
        ofInt32 (int32 d)
    else
        // Need to allocate HeapNumber - return undefined for now
        makeJsValue jsUndefined

/// Create value from heap offset (32-bit)
let inline ofHeapOffset (offset: int32) : JsValue =
    makeJsValue (mkHeap offset)

/// Create value from absolute pointer (converts to heap offset)
let inline ofPointer (ptr: nativeint) : JsValue =
    makeJsValue (int32 (int64 ptr - int64 heapBase))

/// Null value
let inline Null() = makeJsValue jsNull

/// Undefined value
let inline Undefined() = makeJsValue jsUndefined

/// True value
let inline True() = makeJsValue jsTrue

/// False value
let inline False() = makeJsValue jsFalse

/// Create boolean value
let inline ofBool (b: bool) = makeJsValue (mkBool b)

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
    makeJsValue (mkSmi funcId)

// ============================================================================
// JsValue extensions
// ============================================================================

type JsValue with
    member this.IsInt32 = this.IsSmi
    member this.IsDouble = isHeap this.Bits && readHeapTagVal this.Bits = HeapTag.Number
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
