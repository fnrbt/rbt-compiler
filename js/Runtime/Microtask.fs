/// Microtask queue for promise callbacks
/// Implements the JS microtask semantics - FIFO queue processed at task boundary
module Js.Runtime.Microtask

open System.Runtime.InteropServices
open Js.QuoteLang.TypedPtr

// ============================================================================
// Microtask Queue Node Structure
// ============================================================================

/// Microtask queue node stored as a normal JS array so the moving collector can
/// trace and rewrite callbacks, args arrays, and linked nodes.
module NodeSlots =
    let Callback = 0L
    let Args = 1L
    let Next = 2L
    let Count = 3L

/// Queue offsets within RuntimeContext (used by JIT)
module QueueOffsets =
    let Head = Js.Runtime.Context.ContextOffsets.MicrotaskQueueHead
    let Tail = Js.Runtime.Context.ContextOffsets.MicrotaskQueueTail
