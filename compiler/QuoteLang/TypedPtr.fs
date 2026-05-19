/// Typed pointer system for QuoteLang
/// Provides type-safe pointer operations that compile to efficient loads/stores
module Js.QuoteLang.TypedPtr

open System.Runtime.InteropServices

// ============================================================================
// Core Types
// ============================================================================

/// Typed pointer - 'T is phantom (tracks type at compile time, erased at runtime)
[<Struct>]
type Ptr<'T> = Ptr of int64

/// Typed array slice - pointer + length
[<Struct>]
type Arr<'T> = Arr of base':int64 * len:int64

// ============================================================================
// Functions (markers for QuoteLang)
// ============================================================================

/// Dereference pointer (load)
let inline deref (Ptr p: Ptr<'T>) : 'T = Unchecked.defaultof<'T>

/// Store through pointer
let inline store (Ptr p: Ptr<'T>) (v: 'T) : unit = ()

/// Modify through pointer (load, apply f, store)
let inline modify (Ptr p: Ptr<'T>) (f: 'T -> 'T) : unit = ()

/// Array element pointer
let inline elemPtr (Arr(b,_): Arr<'T>) (i: int64) : Ptr<'T> = Ptr 0L

/// Field pointer (usage: p |> fieldPtr (fun x -> x.Field))
let inline fieldPtr (f: 'T -> 'F) (Ptr p: Ptr<'T>) : Ptr<'F> = Ptr 0L

/// Legacy byte offset helper. New QuoteLang code should use fieldPtr, elemPtr,
/// and typed arrays; the compiler rejects this outside legacy raw mode.
let inline ptrAdd (offset: int64) (Ptr p: Ptr<'T>) : Ptr<'T> = Ptr 0L

/// Array base pointer
let inline basePtr (Arr(b,_): Arr<'T>) : Ptr<'T> = Ptr b

/// Array length
let inline arrLen (Arr(_,len): Arr<'T>) : int64 = len

// ============================================================================
// Constructors
// ============================================================================

/// Create typed pointer from raw address
let inline ptr<'T> (addr: int64) : Ptr<'T> = Ptr addr

/// Create typed array from base + length
let inline arr<'T> (base': int64) (len: int64) : Arr<'T> = Arr(base', len)

/// Legacy raw address escape hatch. New QuoteLang code should keep values in
/// Ptr<'T>/Arr<'T>; the compiler rejects this outside legacy raw mode.
let inline raw (Ptr p: Ptr<'a>) : int64 = p

/// Cast pointer to different type (unsafe but sometimes needed)
let inline cast<'T, 'U> (p: Ptr<'T>) : Ptr<'U> =
    let (Ptr addr) = p
    Ptr addr

// ============================================================================
// Operators
// ============================================================================

/// p .*-> (fun x -> x.Field) - field pointer
let inline ( .*-> ) (p: Ptr<'T>) (f: 'T -> 'F) : Ptr<'F> = fieldPtr f p

/// arr .@. i - element pointer
let inline ( .@. ) (a: Arr<'T>) (i: int64) : Ptr<'T> = elemPtr a i

/// Legacy byte offset helper. Prefer Arr<'T> .@. i or field pointers.
let inline ( .+. ) (p: Ptr<'T>) (offset: int64) : Ptr<'T> = ptrAdd offset p

/// p *<- v - store through pointer
let inline ( *<- ) (p: Ptr<'T>) (v: 'T) : unit = store p v

/// p .! - dereference (postfix-ish, use as: p.!)
/// Note: F# doesn't have true postfix, so use |> deref or p.! via extension
type Ptr<'T> with
    member inline p.raw : int64 = raw p
    member inline p.byteOffset(offset: int64) : Ptr<'T> = ptrAdd offset p
    member inline p.cast<'U>() : Ptr<'U> = cast<'T, 'U> p
    member inline p.field(f: 'T -> 'F) : Ptr<'F> = fieldPtr f p
    member inline p.load() : 'T = deref p
    member inline p.store(v: 'T) : unit = store p v
    member inline p.asArr(len: int64) : Arr<'T> = arr (raw p) len
    member inline p.i : 'T = deref p  // p.i to dereference ("indirect")

type Arr<'T> with
    member inline a.baseAddr : int64 = raw (basePtr a)
    member inline a.length : int64 = arrLen a
    member inline a.itemPtr(i: int64) : Ptr<'T> = elemPtr a i
    member inline a.load(i: int64) : 'T = elemPtr a i |> deref
    member inline a.store(i: int64, v: 'T) : unit = elemPtr a i |> fun p -> store p v

// ============================================================================
// JS Heap Structure Definitions
// ============================================================================

/// JS Array header: [packed:4 = tag:8|magic:8|length:16][companion:4]
[<Struct; StructLayout(LayoutKind.Sequential, Pack=4)>]
type JsArrayHeader =
    val mutable Packed: uint32      // [tag:8|magic:8|length:16]
    val mutable Companion: int32    // Companion/expando pointer

/// JS Array element (compressed pointer)
[<Struct; StructLayout(LayoutKind.Sequential, Pack=4)>]
type JsArrayElem =
    val mutable Value: int32

/// JS Object header: [shape:4]
[<Struct; StructLayout(LayoutKind.Sequential, Pack=4)>]
type JsObjectHeader =
    val mutable ShapeId: int32

/// JS Object slot (compressed pointer)
[<Struct; StructLayout(LayoutKind.Sequential, Pack=4)>]
type JsObjectSlot =
    val mutable Value: int32

/// JS String header: [packed:4 = tag:8|magic:8|length:16]
[<Struct; StructLayout(LayoutKind.Sequential, Pack=4)>]
type JsStringHeader =
    val mutable Packed: uint32      // [tag:8|magic:8|length:16]

/// JS String character (UTF-16 code unit)
[<Struct; StructLayout(LayoutKind.Sequential, Pack=2)>]
type JsStringChar =
    val mutable Char: uint16

/// JS Number header: [tag:4] then float64 at offset 4
[<Struct; StructLayout(LayoutKind.Sequential, Pack=4)>]
type JsNumberHeader =
    val mutable Tag: int32

/// JS Number value (float64)
[<Struct; StructLayout(LayoutKind.Sequential, Pack=8)>]
type JsNumberValue =
    val mutable Bits: int64

/// Native shape header: [propCount:4][objectSize:4][flags:4][validityCellIdx:4]
[<Struct; StructLayout(LayoutKind.Sequential, Pack=4)>]
type NativeShapeHeader =
    val mutable PropCount: int32
    val mutable ObjectSize: int32
    val mutable Flags: int32
    val mutable ValidityCellIdx: int32

/// Native property descriptor: [nameHash:8][slotIndex:4][nameStr:4][nameSymbol:4][padding:4]
[<Struct; StructLayout(LayoutKind.Sequential, Pack=4)>]
type NativePropDescriptor =
    val mutable NameHash: int64
    val mutable SlotIndex: int32
    val mutable NameStr: int32
    val mutable NameSymbol: int32
    val mutable Padding: int32

/// Overflow link stored in the reserved last descriptor slot
[<Struct; StructLayout(LayoutKind.Sequential, Pack=8)>]
type NativeShapeOverflowLink =
    val mutable NextBlockAddr: int64

// ============================================================================
// Runtime-internal structures (64-bit values for full pointers)
// ============================================================================

/// Arguments object header: [shapeId:8][length:8]
[<Struct; StructLayout(LayoutKind.Sequential, Pack=8)>]
type ArgumentsHeader =
    val mutable ShapeId: int64
    val mutable Length: int64

/// Arguments element (full 64-bit JsVal)
[<Struct; StructLayout(LayoutKind.Sequential, Pack=8)>]
type ArgumentsElem =
    val mutable Value: int64

/// Object header with full 64-bit shape (for runtime use)
[<Struct; StructLayout(LayoutKind.Sequential, Pack=8)>]
type RuntimeObjectHeader =
    val mutable ShapeId: int64

/// Object slot with full 64-bit value
[<Struct; StructLayout(LayoutKind.Sequential, Pack=8)>]
type RuntimeSlot =
    val mutable Value: int64

// ============================================================================
// Large Array / Trie Structures
// ============================================================================

/// Large array header: [tag:4][len:4][depth:4][tailLen:4][root:8][tail:8]
/// Total: 32 bytes
[<Struct; StructLayout(LayoutKind.Sequential, Pack=4)>]
type LargeArrayHeader =
    val mutable Tag: int32        // 1 = large array
    val mutable Length: int32     // Total element count
    val mutable Depth: int32      // Trie depth (0 = leaves only)
    val mutable TailLen: int32    // Elements in tail buffer (0-32)
    val mutable Root: int64       // Pointer to trie root (or 0 if empty)
    val mutable Tail: int64       // Pointer to tail buffer

// ============================================================================
// Array Tag Constants
// ============================================================================

/// Small array tag (inline storage)
[<Literal>]
let SmallArrayTag = 0

/// Large array tag (trie-based)
[<Literal>]
let LargeArrayTag = 1

// ============================================================================
// Size Constants
// ============================================================================

let inline sizeOf<'T when 'T : struct> () : int64 = int64 (Marshal.SizeOf<'T>())

module Sizes =
    let ArrayHeader = 8L   // sizeOf<JsArrayHeader>()
    let ArrayElem = 4L     // sizeOf<JsArrayElem>()
    let ObjectHeader = 4L  // sizeOf<JsObjectHeader>()
    let ObjectSlot = 4L    // sizeOf<JsObjectSlot>()
    let StringHeader = 4L  // sizeOf<JsStringHeader>() - packed header only
    let StringChar = 2L    // sizeOf<JsStringChar>()
    let NumberHeader = 4L  // sizeOf<JsNumberHeader>()
    let NumberValue = 8L   // sizeOf<JsNumberValue>()
    let ShapeHeader = 16L  // sizeOf<NativeShapeHeader>()
    let ShapePropDesc = 24L // sizeOf<NativePropDescriptor>()
    let ShapeBlock = 1024L
    let ShapeDescriptorSlotsPerBlock = (int ((ShapeBlock - ShapeHeader) / ShapePropDesc))
    let ShapePropsPerBlock = ShapeDescriptorSlotsPerBlock - 1
    // Runtime-internal (64-bit)
    let ArgumentsHeader = 16L  // sizeOf<ArgumentsHeader>()
    let ArgumentsElem = 8L     // sizeOf<ArgumentsElem>()
    let RuntimeSlot = 8L       // sizeOf<RuntimeSlot>()
    // Large array / trie
    let LargeArrayHeader = 32L  // 4+4+4+4+8+8
    let TrieNode = 256L         // 32 * 8 bytes (child pointers)
    let TrieLeaf = 128L         // 32 * 4 bytes (compressed values)
    let TailBuffer = 128L       // Same as TrieLeaf

/// Offset constants for heap object field access (legacy - prefer accessor modules below)
module Offsets =
    // String layout: [packed:4 = tag:8|magic:8|length:16][chars...]
    let StringLength = 0L      // Length is packed in header word (bits 16-31)
    let StringData = 4L        // Offset to string data (UTF-16 code units)

    // Object layout: [shapeId:4][slots...]
    let ObjectSlots = 4L       // Offset to first slot

    // Array layout: [packed:4 = tag:8|magic:8|length:16][companion:4][elements...]
    let ArrayLength = 0L       // Length is packed in header word (bits 16-31)
    let ArrayData = 8L         // Offset to array elements (after companion)

    // Number layout: [tag:4][float64:8]
    let NumberBits = 4L        // Offset to float64 bits

// ============================================================================
// Type-Safe Accessor Modules
// These provide clean APIs for accessing heap object fields and data
// ============================================================================

/// JS Object accessors: [shapeId:4][slot0:4][slot1:4]...
module JsObject =
    /// Get typed header pointer from raw address
    let inline header (p: int64) : Ptr<JsObjectHeader> = ptr p

    /// Get slots array from header (n = number of slots)
    let inline slots (hdr: Ptr<JsObjectHeader>) (n: int64) : Arr<JsObjectSlot> =
        arr (raw hdr + Sizes.ObjectHeader) n

    /// Get shapeId from header
    let inline shapeId (hdr: Ptr<JsObjectHeader>) : int32 =
        (hdr .*-> fun h -> h.ShapeId) |> deref

/// JS Array accessors: [packed:4 = tag:8|magic:8|length:16][companion:4][elem0:4]...
module JsArray =
    /// Get typed header pointer from raw address
    let inline header (p: int64) : Ptr<JsArrayHeader> = ptr p

    /// Get elements array from header (uses length from packed header)
    let inline elems (hdr: Ptr<JsArrayHeader>) : Arr<JsArrayElem> =
        let packed = (hdr .*-> fun h -> h.Packed) |> deref
        let len = int64 (packed >>> 16)
        arr (raw hdr + Sizes.ArrayHeader) len

    /// Get elements array with explicit length
    let inline elemsN (hdr: Ptr<JsArrayHeader>) (n: int64) : Arr<JsArrayElem> =
        arr (raw hdr + Sizes.ArrayHeader) n

    /// Get tag from packed header (low 8 bits)
    let inline tag (hdr: Ptr<JsArrayHeader>) : int32 =
        let packed = (hdr .*-> fun h -> h.Packed) |> deref
        int32 (packed &&& 0xFFu)

    /// Get length from packed header (bits 16-31)
    let inline length (hdr: Ptr<JsArrayHeader>) : int32 =
        let packed = (hdr .*-> fun h -> h.Packed) |> deref
        int32 (packed >>> 16)

    /// Set length in packed header (preserve tag+magic in bits 0-15)
    let inline setLength (hdr: Ptr<JsArrayHeader>) (len: int32) : unit =
        let packed = (hdr .*-> fun h -> h.Packed) |> deref
        let newPacked = (packed &&& 0xFFFFu) ||| (uint32 len <<< 16)
        (hdr .*-> fun h -> h.Packed) *<- newPacked

/// JS String accessors: [packed:4 = tag:8|magic:8|length:16][char0:2][char1:2]...
module JsString =
    /// Get typed header pointer from raw address
    let inline header (p: int64) : Ptr<JsStringHeader> = ptr p

    /// Get chars array from header (uses length from packed header)
    let inline chars (hdr: Ptr<JsStringHeader>) : Arr<JsStringChar> =
        let packed = (hdr .*-> fun h -> h.Packed) |> deref
        let len = int64 (packed >>> 16)
        arr (raw hdr + Sizes.StringHeader) len

    /// Get chars array with explicit length
    let inline charsN (hdr: Ptr<JsStringHeader>) (n: int64) : Arr<JsStringChar> =
        arr (raw hdr + Sizes.StringHeader) n

    /// Get tag from packed header (low 8 bits)
    let inline tag (hdr: Ptr<JsStringHeader>) : int32 =
        let packed = (hdr .*-> fun h -> h.Packed) |> deref
        int32 (packed &&& 0xFFu)

    /// Get length from packed header (bits 16-31)
    let inline length (hdr: Ptr<JsStringHeader>) : int32 =
        let packed = (hdr .*-> fun h -> h.Packed) |> deref
        int32 (packed >>> 16)

/// JS Number accessors: [tag:4][bits:8]
module JsNumber =
    /// Get typed header pointer from raw address
    let inline header (p: int64) : Ptr<JsNumberHeader> = ptr p

    /// Get value pointer from header
    let inline valuePtr (hdr: Ptr<JsNumberHeader>) : Ptr<JsNumberValue> =
        ptr (raw hdr + Sizes.NumberHeader)

    /// Get float64 bits from header
    let inline bits (hdr: Ptr<JsNumberHeader>) : int64 =
        let vp = valuePtr hdr
        (vp .*-> fun v -> v.Bits) |> deref

    /// Set float64 bits
    let inline setBits (hdr: Ptr<JsNumberHeader>) (b: int64) : unit =
        let vp = valuePtr hdr
        (vp .*-> fun v -> v.Bits) *<- b

/// Native shape table accessors.
module Shape =
    let inline header (p: int64) : Ptr<NativeShapeHeader> = ptr p
    let inline propCountPtr (hdr: Ptr<NativeShapeHeader>) = hdr .*-> fun h -> h.PropCount
    let inline objectSizePtr (hdr: Ptr<NativeShapeHeader>) = hdr .*-> fun h -> h.ObjectSize
    let inline flagsPtr (hdr: Ptr<NativeShapeHeader>) = hdr .*-> fun h -> h.Flags
    let inline validityCellIdxPtr (hdr: Ptr<NativeShapeHeader>) = hdr .*-> fun h -> h.ValidityCellIdx
    let inline props (hdr: Ptr<NativeShapeHeader>) : Arr<NativePropDescriptor> =
        arr (raw hdr + Sizes.ShapeHeader) (int64 Sizes.ShapePropsPerBlock)
    let inline propPtr (hdr: Ptr<NativeShapeHeader>) (i: int64) : Ptr<NativePropDescriptor> =
        props hdr .@. i
    let inline nextBlockPtr (hdr: Ptr<NativeShapeHeader>) : Ptr<int64> =
        let linkAddr = raw hdr + Sizes.ShapeHeader + int64 Sizes.ShapePropsPerBlock * Sizes.ShapePropDesc
        (ptr<NativeShapeOverflowLink> linkAddr) .*-> fun link -> link.NextBlockAddr

module ShapeProp =
    let inline nameHashPtr (desc: Ptr<NativePropDescriptor>) = desc .*-> fun d -> d.NameHash
    let inline slotIndexPtr (desc: Ptr<NativePropDescriptor>) = desc .*-> fun d -> d.SlotIndex
    let inline nameStrPtr (desc: Ptr<NativePropDescriptor>) = desc .*-> fun d -> d.NameStr
    let inline nameSymbolPtr (desc: Ptr<NativePropDescriptor>) = desc .*-> fun d -> d.NameSymbol
