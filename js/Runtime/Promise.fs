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

[<Literal>]
let PromiseMarkerVal = (913 <<< 3) ||| 1
