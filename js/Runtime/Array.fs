/// Trie-based mutable array implementation for JavaScript arrays
/// - Inline storage for small arrays (<32 elements)
/// - 32-way trie for large arrays (≥32 elements)
/// - Tail buffer for O(1) amortized push
module Js.Runtime.Array

open System.Runtime.InteropServices
open Js.QuoteLang.TypedPtr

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
// Trie Constants
// ============================================================================

/// Trie branching factor (32 = 2^5)
[<Literal>]
let TrieBranch = 32

/// Bits per trie level
[<Literal>]
let TrieBits = 5

/// Mask for extracting child index (0x1F)
[<Literal>]
let TrieMask = 31

/// Maximum elements in tail buffer before flush
[<Literal>]
let MaxTailLen = 32

// ============================================================================
// Small Array Structure (inline, <32 elements)
// ============================================================================

// Small arrays use JsArrayHeader from TypedPtr.fs:
// [tag:4][len:4][elem0:4][elem1:4]...
// tag = 0 for small arrays
// Elements are compressed JsVal (32-bit)

// ============================================================================
// Large Array Header Structure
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
// Trie Internal Node (32 children)
// ============================================================================

/// Trie internal node: 32 children (pointers to child nodes or leaves)
/// Total: 256 bytes (32 x 8)
[<Struct; StructLayout(LayoutKind.Sequential, Pack=8)>]
type TrieNode =
    val mutable C0: int64
    val mutable C1: int64
    val mutable C2: int64
    val mutable C3: int64
    val mutable C4: int64
    val mutable C5: int64
    val mutable C6: int64
    val mutable C7: int64
    val mutable C8: int64
    val mutable C9: int64
    val mutable C10: int64
    val mutable C11: int64
    val mutable C12: int64
    val mutable C13: int64
    val mutable C14: int64
    val mutable C15: int64
    val mutable C16: int64
    val mutable C17: int64
    val mutable C18: int64
    val mutable C19: int64
    val mutable C20: int64
    val mutable C21: int64
    val mutable C22: int64
    val mutable C23: int64
    val mutable C24: int64
    val mutable C25: int64
    val mutable C26: int64
    val mutable C27: int64
    val mutable C28: int64
    val mutable C29: int64
    val mutable C30: int64
    val mutable C31: int64

// ============================================================================
// Trie Leaf Node / Tail Buffer (32 compressed values)
// ============================================================================

/// Leaf node / Tail buffer: 32 compressed values
/// Total: 128 bytes (32 x 4)
[<Struct; StructLayout(LayoutKind.Sequential, Pack=4)>]
type TrieLeaf =
    val mutable V0: int32
    val mutable V1: int32
    val mutable V2: int32
    val mutable V3: int32
    val mutable V4: int32
    val mutable V5: int32
    val mutable V6: int32
    val mutable V7: int32
    val mutable V8: int32
    val mutable V9: int32
    val mutable V10: int32
    val mutable V11: int32
    val mutable V12: int32
    val mutable V13: int32
    val mutable V14: int32
    val mutable V15: int32
    val mutable V16: int32
    val mutable V17: int32
    val mutable V18: int32
    val mutable V19: int32
    val mutable V20: int32
    val mutable V21: int32
    val mutable V22: int32
    val mutable V23: int32
    val mutable V24: int32
    val mutable V25: int32
    val mutable V26: int32
    val mutable V27: int32
    val mutable V28: int32
    val mutable V29: int32
    val mutable V30: int32
    val mutable V31: int32

// ============================================================================
// Size Constants
// ============================================================================

module Sizes =
    let LargeArrayHeader = 32L  // 4+4+4+4+8+8
    let TrieNode = 256L         // 32 * 8 bytes
    let TrieLeaf = 128L         // 32 * 4 bytes
    let TailBuffer = 128L       // Same as TrieLeaf

// ============================================================================
// Index Calculation Helpers
// ============================================================================

/// Get child index at given level (0 = deepest/leaf level)
let inline childIndex (index: int32) (level: int32) : int32 =
    (index >>> (level * TrieBits)) &&& TrieMask

/// Calculate required depth for given element count (excluding tail)
let inline depthForCount (trieCount: int32) : int32 =
    if trieCount <= 0 then 0
    elif trieCount <= 32 then 0
    elif trieCount <= 1024 then 1      // 32^2
    elif trieCount <= 32768 then 2     // 32^3
    elif trieCount <= 1048576 then 3   // 32^4
    else 4                              // 32^5 = 33M elements max

// ============================================================================
// Array Operations Overview
// ============================================================================

// For mutable arrays, we have:
//
// GET(arr, i):
//   - If small array (tag=0): direct indexed access
//   - If large array (tag=1):
//     - If i >= length - tailLen: access tail buffer
//     - Else: traverse trie using 5 bits per level
//
// SET(arr, i, v):
//   - If small array: direct write
//   - If large array:
//     - If i >= length - tailLen: write to tail buffer
//     - Else: traverse and write to trie leaf
//
// PUSH(arr, v):
//   - If small array and len < 32: extend inline
//   - If small array and len = 31: convert to large array
//   - If large array and tailLen < 32: append to tail
//   - If large array and tailLen = 32: flush tail to trie, start new tail
//
// POP(arr):
//   - If small array: shrink inline
//   - If large array:
//     - If tailLen > 0: remove from tail
//     - If tailLen = 0: pull from trie into tail, shrink
//
// The implementation uses mutable in-place updates for efficiency.
