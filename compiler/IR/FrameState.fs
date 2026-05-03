module Js.IR.FrameState

open System.Collections.Generic
open Js.IR.Ident

/// Canonical JsIR result-event kind. This is metadata only: it identifies
/// which class of JsIR expression produced a value so lower pipelines can
/// consume the matching canonical FrameEval origin without relying on raw order.
type FrameResultKind =
    | ResultEval
    | ResultPropGet
    | ResultPropGetDyn
    | ResultPropSet
    | ResultCall
    | ResultNewArray
    | ResultNewObject
    | ResultArrayGet

/// JS completion state carried by OSR control descriptors.
type CompletionKind =
    | CompletionNormal
    | CompletionReturn
    | CompletionThrow
    | CompletionBreak of string option
    | CompletionContinue of string option

let completionKindCode = function
    | CompletionNormal -> 0
    | CompletionReturn -> 1
    | CompletionThrow -> 2
    | CompletionBreak _ -> 3
    | CompletionContinue _ -> 4

/// Abstract frame-state slot used by OSR/deopt metadata. This is the shared
/// identity layer between baseline snapshots and optimized/CPS continuations.
type FrameSlotOrigin =
    | FrameThis
    | FrameArg of int
    | FrameLocal of string
    | FrameCapture of int
    | FrameEval of int
    | FrameControl of int
    | FrameCompletionKind of CompletionKind
    | FrameCompletionValue of FrameSlotOrigin
    | FrameConst of int64
    | FrameGlobalThis
    | FrameEnv
    | FrameEnvSlot of int
    | FrameAsyncPromise
    | FrameClosure of name:string * captures:FrameSlotOrigin list
    | FrameBox of name:string * initial:FrameSlotOrigin
    | FrameProperty of baseOrigin:FrameSlotOrigin * name:string
    | FrameUnknown of string

let private origins = Dictionary<Ident, FrameSlotOrigin>()
let private preseeds = Dictionary<Ident, FrameSlotOrigin>()
type ContinuationCaptureDescriptor = {
    Index: int
    Origin: FrameSlotOrigin
}

type AwaitSafepointDescriptor = {
    Pending: FrameSlotOrigin
    ResumeValue: FrameSlotOrigin
    EvalStack: FrameSlotOrigin list
    ControlStack: FrameSlotOrigin list
}

let mutable private awaitSafepointQueue: AwaitSafepointDescriptor list = []
let private awaitControlStacksByResult = Dictionary<Ident, FrameSlotOrigin list>()
let private awaitRejectedContinuationsByResult = Dictionary<Ident, Ident>()
let private jsResultQueuesByKind = Dictionary<FrameResultKind, FrameSlotOrigin list>()

let clear () =
    origins.Clear()
    // Await/result queues may be seeded immediately before compilation; clear only
    // derived per-run lookup tables here.
    awaitControlStacksByResult.Clear()
    awaitRejectedContinuationsByResult.Clear()
    for KeyValue(k, v) in preseeds do origins.[k] <- v
    preseeds.Clear()

let set (id: Ident) (origin: FrameSlotOrigin) =
    origins.[id] <- origin

let preseed (id: Ident) (origin: FrameSlotOrigin) =
    preseeds.[id] <- origin

let setAwaitControlStack (awaitResult: Ident) (controlStack: FrameSlotOrigin list) =
    awaitControlStacksByResult.[awaitResult] <- controlStack

let tryGetAwaitControlStack (awaitResult: Ident) =
    match awaitControlStacksByResult.TryGetValue awaitResult with
    | true, origins -> Some origins
    | _ -> None

let setAwaitRejectedContinuation (awaitResult: Ident) (contName: Ident) =
    awaitRejectedContinuationsByResult.[awaitResult] <- contName

let tryGetAwaitRejectedContinuation (awaitResult: Ident) =
    match awaitRejectedContinuationsByResult.TryGetValue awaitResult with
    | true, contName -> Some contName
    | _ -> None

let seedAwaitSafepoints (descriptors: AwaitSafepointDescriptor list) =
    awaitSafepointQueue <- descriptors

let tryTakeAwaitSafepoint () =
    match awaitSafepointQueue with
    | head :: tail ->
        awaitSafepointQueue <- tail
        Some head
    | [] -> None

let seedJsResultOriginEvents (events: (FrameResultKind * FrameSlotOrigin) list) =
    jsResultQueuesByKind.Clear()
    for kind, origin in events do
        let existing = match jsResultQueuesByKind.TryGetValue kind with true, xs -> xs | _ -> []
        jsResultQueuesByKind.[kind] <- existing @ [origin]

let tryTakeJsResultOriginKind (kind: FrameResultKind) =
    match jsResultQueuesByKind.TryGetValue kind with
    | true, head :: tail ->
        jsResultQueuesByKind.[kind] <- tail
        Some head
    | _ -> None

let tryGet (id: Ident) =
    match origins.TryGetValue id with
    | true, o -> Some o
    | _ -> None

let getOrUnknown (id: Ident) =
    tryGet id |> Option.defaultValue (FrameUnknown(Ident.toLabel id))

let copy (dst: Ident) (src: Ident) =
    match tryGet src with
    | Some o -> set dst o
    | None -> set dst (FrameUnknown(Ident.toLabel src))
