/// Type-safe JavaScript value representations
/// These types are used by QuoteLang for spec-like builtin implementations
module Js.Value.JsTypes

open System.Runtime.InteropServices
open Js.QuoteLang.TypedPtr

// ============================================================================
// Heap Object Header Structs (64-bit, read in one load)
// Layout: [tag:8][flags:8][reserved:16][payload:32]
// ============================================================================

/// Number header: [tag=0][flags][reserved][padding]
/// Float64 value stored at offset 8
[<Struct; StructLayout(LayoutKind.Sequential, Pack=1)>]
type NumberHeader =
    val mutable Tag: byte
    val mutable Flags: byte
    val mutable Reserved: uint16
    val mutable Padding: int32

/// String header: [tag=1][flags][reserved][length]
/// UTF-8 bytes stored starting at offset 8
[<Struct; StructLayout(LayoutKind.Sequential, Pack=1)>]
type StringHeader =
    val mutable Tag: byte
    val mutable Flags: byte
    val mutable Reserved: uint16
    val mutable Length: int32

/// Object header: [tag=2][flags][reserved][shapeId]
/// Slots stored starting at offset 8
[<Struct; StructLayout(LayoutKind.Sequential, Pack=1)>]
type ObjectHeader =
    val mutable Tag: byte
    val mutable Flags: byte
    val mutable Reserved: uint16
    val mutable ShapeId: int32

/// Function header: [tag=3][flags][reserved][funcId]
/// Closure data stored starting at offset 8
[<Struct; StructLayout(LayoutKind.Sequential, Pack=1)>]
type FunctionHeader =
    val mutable Tag: byte
    val mutable Flags: byte
    val mutable Reserved: uint16
    val mutable FuncId: int32

/// Array header: [tag=4][flags][reserved][length]
/// Elements stored starting at offset 8
[<Struct; StructLayout(LayoutKind.Sequential, Pack=1)>]
type ArrayHeader =
    val mutable Tag: byte
    val mutable Flags: byte
    val mutable Reserved: uint16
    val mutable Length: int32

/// RegExp header: [tag=6][flags][numGroups:u16][lastIndex:i32][bytecodeLen:i32][sourceOffset:i32]
/// Bytecode bytes follow immediately after header (16 bytes).
/// Flags byte: g=0x01, i=0x02, m=0x04, s=0x08
[<Struct; StructLayout(LayoutKind.Sequential, Pack=1)>]
type RegExpHeader =
    val mutable Tag: byte          // 6
    val mutable Flags: byte        // g=0x01, i=0x02, m=0x04, s=0x08
    val mutable NumGroups: uint16  // capturing groups (excluding group 0)
    val mutable LastIndex: int32   // for g/y flag stateful matching
    val mutable BytecodeLen: int32 // bytecode length in bytes
    val mutable SourceOffset: int32 // compressed ptr to source string

// ============================================================================
// Main Value Type (discriminated by 3 low tag bits)
// ============================================================================

/// JavaScript value - discriminated by 3 low bits
/// - 000: Heap pointer (8-byte aligned)
/// - 001: Smi (small integer, value in upper bits)
/// - 010: null
/// - 011: undefined
/// - 100: false
/// - 101: true
type JsVal =
    | Null
    | Undefined
    | Bool of value:bool
    | Smi of value:int32
    | Heap of ptr:int64  // absolute pointer for heap access (from toAbsolute)

// ============================================================================
// Heap Value Discrimination (discriminated by header tag byte)
// ============================================================================

/// Discriminated heap value - result of examining heap object header
/// Each case includes the typed pointer for further operations
type HeapVal =
    | Number of Ptr<NumberHeader>
    | String of len:int32 * Ptr<StringHeader>
    | Object of shapeId:int32 * Ptr<ObjectHeader>
    | Function of funcId:int32 * Ptr<FunctionHeader>
    | Array of len:int32 * Ptr<ArrayHeader>
    | RegExp of Ptr<RegExpHeader>

// ============================================================================
// Discriminator Functions (intrinsics compiled by QuoteLang)
// ============================================================================

/// Discriminate a raw value into JsVal
/// QuoteLang compiles this to tag bit extraction and branching
/// Note: takes int64 because quotation passes int64(x) where x is int32 Val
let jsVal (v: int64) : JsVal = failwith "intrinsic"

/// Discriminate a heap pointer into HeapVal
/// QuoteLang compiles this to header load and tag extraction
let heapVal (ptr: int64) : HeapVal = failwith "intrinsic"

// ============================================================================
// Tag Constants (for QuoteLang compilation)
// ============================================================================

module ValueTag =
    [<Literal>]
    let Heap = 0b000L
    [<Literal>]
    let Smi = 0b001L
    [<Literal>]
    let Null = 0b010L
    [<Literal>]
    let Undefined = 0b011L
    [<Literal>]
    let False = 0b100L
    [<Literal>]
    let True = 0b101L
    [<Literal>]
    let Mask = 0b111L

module HeapObjTag =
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
    let RegExp = 6uy

// ============================================================================
// Helper functions for working with JsVal
// ============================================================================

/// Convert a JsVal back to raw int64 representation
let toRaw (v: JsVal) : int64 =
    match v with
    | Null -> ValueTag.Null
    | Undefined -> ValueTag.Undefined
    | Bool true -> ValueTag.True
    | Bool false -> ValueTag.False
    | Smi n -> (int64 n <<< 3) ||| ValueTag.Smi
    | Heap ptr -> ptr

/// Create a JsVal from a boolean
let jsBool (b: bool) : JsVal = Bool b

/// The null value
let jsNull : JsVal = Null

/// The undefined value
let jsUndefined : JsVal = Undefined

/// Create a JsVal from an integer (as Smi)
let jsSmi (n: int32) : JsVal = Smi n

/// Create a JsVal from a heap pointer
let jsHeap (ptr: int64) : JsVal = Heap ptr

// ============================================================================
// Legacy Opaque Heap Pointer Types (for backward compatibility)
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
// Legacy Operations (for backward compatibility)
// ============================================================================

/// Get array length
let arrayLen (a: JsArray) : int32 = failwith "intrinsic"

/// Get array element (no bounds check)
let arrayGet (a: JsArray) (i: int32) : int64 = failwith "intrinsic"

/// Set array element (no bounds check)
let arraySet (a: JsArray) (i: int32) (v: int64) : unit = failwith "intrinsic"

/// Get object shape ID
let objectShape (o: JsObject) : int32 = failwith "intrinsic"

/// Get object slot by index
let objectSlot (o: JsObject) (i: int32) : int64 = failwith "intrinsic"

/// Set object slot by index
let objectSetSlot (o: JsObject) (i: int32) (v: int64) : unit = failwith "intrinsic"

/// Get string length
let stringLen (s: JsString) : int32 = failwith "intrinsic"

/// Get character at index (as code point)
let stringChar (s: JsString) (i: int32) : int32 = failwith "intrinsic"
