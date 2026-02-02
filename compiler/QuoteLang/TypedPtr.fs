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

/// Pointer arithmetic (offset in bytes)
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

/// Get raw address from pointer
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

/// p .+. offset - pointer add (bytes)
let inline ( .+. ) (p: Ptr<'T>) (offset: int64) : Ptr<'T> = ptrAdd offset p

/// p *<- v - store through pointer
let inline ( *<- ) (p: Ptr<'T>) (v: 'T) : unit = store p v

/// p .! - dereference (postfix-ish, use as: p.!)
/// Note: F# doesn't have true postfix, so use |> deref or p.! via extension
type Ptr<'T> with
    member inline p.i : 'T = deref p  // p.i to dereference ("indirect")

// ============================================================================
// JS Heap Structure Definitions
// ============================================================================

/// JS Array header: [tag:4][len:4]
[<Struct; StructLayout(LayoutKind.Sequential, Pack=4)>]
type JsArrayHeader =
    val mutable Tag: int32
    val mutable Length: int32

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

/// JS String header: [tag:4][len:4]
[<Struct; StructLayout(LayoutKind.Sequential, Pack=4)>]
type JsStringHeader =
    val mutable Tag: int32
    val mutable Length: int32

/// JS String character (single byte - Latin-1)
[<Struct; StructLayout(LayoutKind.Sequential, Pack=1)>]
type JsStringChar =
    val mutable Char: byte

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
    let StringHeader = 8L  // sizeOf<JsStringHeader>()
    let StringChar = 1L    // sizeOf<JsStringChar>()
    // Runtime-internal (64-bit)
    let ArgumentsHeader = 16L  // sizeOf<ArgumentsHeader>()
    let ArgumentsElem = 8L     // sizeOf<ArgumentsElem>()
    let RuntimeSlot = 8L       // sizeOf<RuntimeSlot>()
    // Large array / trie
    let LargeArrayHeader = 32L  // 4+4+4+4+8+8
    let TrieNode = 256L         // 32 * 8 bytes (child pointers)
    let TrieLeaf = 128L         // 32 * 4 bytes (compressed values)
    let TailBuffer = 128L       // Same as TrieLeaf
