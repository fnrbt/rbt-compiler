/// Trie-based mutable array implementation for JavaScript arrays
/// - Inline storage for small arrays (<32 elements)
/// - 32-way trie for large arrays (≥32 elements)
/// - Tail buffer for O(1) amortized push
module Js.Runtime.Array

open Js.QuoteLang.TypedPtr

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

// LargeArrayHeader is defined in TypedPtr.fs:
// [tag:4][len:4][depth:4][tailLen:4][root:8][tail:8]
// Total: 32 bytes

// ============================================================================
// Trie Node Structures (for reference)
// ============================================================================

// TrieNode: 32 x 8-byte child pointers = 256 bytes
// TrieLeaf: 32 x 4-byte compressed values = 128 bytes
// These are accessed via pointer arithmetic in intrinsics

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
