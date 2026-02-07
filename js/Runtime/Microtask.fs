/// Microtask queue for promise callbacks
/// Implements the JS microtask semantics - FIFO queue processed at task boundary
module Js.Runtime.Microtask

open System.Runtime.InteropServices
open Js.QuoteLang.TypedPtr

// ============================================================================
// Microtask Queue Node Structure
// ============================================================================

/// Microtask queue node: [callback:8][arg:8][next:8] = 24 bytes
[<Struct; StructLayout(LayoutKind.Sequential)>]
type MicrotaskNode =
    val mutable Callback: int64
    val mutable Arg: int64
    val mutable Next: int64

let MicrotaskNodeSize = int64 (Marshal.SizeOf<MicrotaskNode>())

/// Queue offsets within HeapState struct (used by JIT)
/// HeapState layout: [0:8] AllocPtr, [8:8] HeapBase, [16:8] ShapeTableBase, [24:8] ShapeCount, [32:8] MicrotaskHead, [40:8] MicrotaskTail
module QueueOffsets =
    let Head = 32L
    let Tail = 40L
