/// Type-safe JavaScript value representations
/// These types are erased by QuoteLang to bit operations
module Js.Value.JsTypes

// ============================================================================
// Opaque Heap Pointer Types
// ============================================================================

/// Opaque heap pointer - can't inspect directly
type HeapPtr = private HeapPtr of int64

/// Opaque array pointer - only obtained via heapVal
type JsArray = private JsArray of int64

/// Opaque object pointer - only obtained via heapVal
type JsObject = private JsObject of int64

/// Opaque string pointer - only obtained via heapVal
type JsString = private JsString of int64

/// Opaque function pointer - only obtained via heapVal
type JsFunction = private JsFunction of int64

// ============================================================================
// Main Value Type
// ============================================================================

/// JavaScript value - either small integer or heap pointer
/// Representation: LSB=0 for Smi (value<<1), LSB=1 for HeapPtr
type JsVal =
    | Smi of int32
    | Heap of HeapPtr

// ============================================================================
// Heap Value Discrimination
// ============================================================================

/// Discriminated heap value - result of examining heap object tag
type HeapVal =
    | Array of JsArray
    | Object of JsObject
    | String of JsString
    | Function of JsFunction

/// Discriminate heap pointer by examining object tag
/// QuoteLang translates to: load tag from header, branch on value
let heapVal (p: HeapPtr) : HeapVal = failwith "intrinsic"

// ============================================================================
// Special Values
// ============================================================================

/// Undefined value (special heap object)
let undefined : JsVal = failwith "intrinsic"

/// Null value (special heap object)
let jsNull : JsVal = failwith "intrinsic"

/// Boolean true (special heap object)
let jsTrue : JsVal = failwith "intrinsic"

/// Boolean false (special heap object)
let jsFalse : JsVal = failwith "intrinsic"

// ============================================================================
// Array Operations
// Layout: [tag:4][len:4][elem0:4][elem1:4]...
// ============================================================================

/// Get array length
let arrayLen (a: JsArray) : int32 = failwith "intrinsic"

/// Get array element (no bounds check)
let arrayGet (a: JsArray) (i: int32) : JsVal = failwith "intrinsic"

/// Set array element (no bounds check)
let arraySet (a: JsArray) (i: int32) (v: JsVal) : unit = failwith "intrinsic"

/// Allocate new array with given length
let arrayAlloc (len: int32) : JsArray = failwith "intrinsic"

// ============================================================================
// Object Operations
// Layout: [shape:4][slot0:4][slot1:4]...
// ============================================================================

/// Get object shape ID
let objectShape (o: JsObject) : int32 = failwith "intrinsic"

/// Get object slot by index
let objectSlot (o: JsObject) (i: int32) : JsVal = failwith "intrinsic"

/// Set object slot by index
let objectSetSlot (o: JsObject) (i: int32) (v: JsVal) : unit = failwith "intrinsic"

/// Allocate new object with given shape
let objectAlloc (shapeId: int32) : JsObject = failwith "intrinsic"

// ============================================================================
// String Operations
// Layout: [tag:4][len:4][char0:1][char1:1]...
// ============================================================================

/// Get string length
let stringLen (s: JsString) : int32 = failwith "intrinsic"

/// Get character at index (as code point)
let stringChar (s: JsString) (i: int32) : int32 = failwith "intrinsic"

// ============================================================================
// Conversions (for QuoteLang internal use)
// ============================================================================

/// Convert Smi int32 to JsVal (shift left, set LSB=0)
let ofSmi (i: int32) : JsVal = Smi i

/// Convert JsArray back to JsVal (for returning from functions)
let arrayToVal (a: JsArray) : JsVal = failwith "intrinsic"

/// Convert JsObject back to JsVal
let objectToVal (o: JsObject) : JsVal = failwith "intrinsic"

/// Convert JsString back to JsVal
let stringToVal (s: JsString) : JsVal = failwith "intrinsic"

// ============================================================================
// Tag Constants (for QuoteLang translation)
// ============================================================================

module Tags =
    [<Literal>]
    let Array = 1
    [<Literal>]
    let Object = 2
    [<Literal>]
    let String = 3
    [<Literal>]
    let Function = 4
