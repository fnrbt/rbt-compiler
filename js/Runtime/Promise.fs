/// Promise implementation for async/await
/// Promises are privileged objects - resolve/reject can only be called once
module Js.Runtime.Promise

open System.Runtime.InteropServices
open Js.QuoteLang.TypedPtr

// ============================================================================
// Promise State Constants
// ============================================================================

[<Literal>]
let StateResolved = 0

[<Literal>]
let StatePending = 1

[<Literal>]
let StateRejected = 2

// ============================================================================
// Promise Structure
// ============================================================================

/// Promise header: [state:4][value:4][continuation:8] = 16 bytes
[<Struct; StructLayout(LayoutKind.Sequential, Pack=4)>]
type PromiseHeader =
    val mutable State: int32
    val mutable Value: int32
    val mutable Continuation: int64

let PromiseSize = int64 (Marshal.SizeOf<PromiseHeader>())
