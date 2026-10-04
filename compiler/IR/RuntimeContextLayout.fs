module Js.IR.RuntimeContextLayout

[<Literal>]
let ContextSize = 1424

[<Literal>]
let ShapeTransitionBucketsBase = 680L

[<Literal>]
let ShapeTransitionBucketCapacity = 688L

[<Literal>]
let ShapeTransitionEntriesBase = 696L

[<Literal>]
let ShapeTransitionEntryCapacity = 704L

[<Literal>]
let ShapeTransitionCount = 712L

[<Literal>]
let TypedArraySetFn = 720L

[<Literal>]
let TypedArraySubarrayFn = 728L

[<Literal>]
let TypedArraySliceFn = 736L

[<Literal>]
let HiddenShapeTransitionBucketsBase = 744L

[<Literal>]
let HiddenShapeTransitionCount = 752L

[<Literal>]
let HiddenShapeEntriesBase = 760L

[<Literal>]
let HiddenShapeEntryCapacity = 768L

[<Literal>]
let HiddenShapeCount = 776L

[<Literal>]
let HiddenSlotICEntriesBase = 784L

[<Literal>]
let HiddenSlotICEntryCapacity = 792L

[<Literal>]
let RuntimeScratchRoot4 = 800L

[<Literal>]
let RuntimeScratchRoot5 = 808L

[<Literal>]
let RuntimeScratchRoot6 = 816L

[<Literal>]
let DomNodeForHandleFunction = 824L

[<Literal>]
let DomHostHandleOfFunction = 832L

[<Literal>]
let DomScriptDidLoadHandler = 840L

[<Literal>]
let TimerRunForFunction = 848L

[<Literal>]
let WebRtcDispatchHandler = 856L

[<Literal>]
let AccessorSetterOverflowBucketsBase = 864L

[<Literal>]
let AccessorSetterOverflowBucketCapacity = 872L

[<Literal>]
let AccessorSetterOverflowEntriesBase = 880L

[<Literal>]
let AccessorSetterOverflowEntryCapacity = 888L

[<Literal>]
let AccessorSetterOverflowCount = 896L

[<Literal>]
let CurrentBaselineSite = 904L

[<Literal>]
let RuntimeContextHeapSlotsBase = 912L

[<Literal>]
let RuntimeContextHeapSlotCount = 64L

/// The generic heap slot QuoteLang functions store their reference-typed parameters
/// into at entry (QuoteLang/Compile.fs, "Reference parameters of local functions").
/// Nothing reads it; the store is what tells the backend the value is a reference.
[<Literal>]
let ReferenceParameterMarkSlot = 63L
