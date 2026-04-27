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

/// Promise layout (uniform object header + raw internal slots):
/// [header:4][shapeId:4][state:4][value:4][continuation:4][children:4][onFulfilled:4][onRejected:4][marker:4]
/// = 36 bytes -> align to 40
/// header: tag=2 (Object), slotCount=8
/// shapeId: placeholder (0)
/// state: int32 (0=resolved, 1=pending, 2=rejected)
/// value: 32-bit compressed JS value
/// continuation: 32-bit closure ref (heap-relative)
let PromiseSize = 40L
let PromiseHeaderOffset = 0L
let PromiseShapeIdOffset = 4L
let PromiseStateOffset = 8L
let PromiseValueOffset = 12L
let PromiseContinuationOffset = 16L
let PromiseChildrenOffset = 20L
let PromiseOnFulfilledOffset = 24L
let PromiseOnRejectedOffset = 28L
let PromiseMarkerOffset = 32L
[<Literal>]
let PromiseMarkerVal = (913 <<< 3) ||| 1
/// Header value: tag=2 (Object), magic=0x42, slotCount=8
let PromiseHeaderVal = 2L ||| (0x42L <<< 8) ||| (8L <<< 16)
