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
    | FrameResult of int
    | FrameControl of int
    | FrameCatch of int
    | FrameCompletionKind of CompletionKind
    | FrameCompletionValue of FrameSlotOrigin
    | FrameConst of int64
    | FrameGlobalThis
    | FrameEnv
    | FrameEnvSlot of int
    | FrameAsyncPromise
    | FrameAsyncResolve
    | FrameAsyncReject
    | FrameClosure of name:string * captures:FrameSlotOrigin list
    | FrameBox of name:string * initial:FrameSlotOrigin
    | FrameProperty of baseOrigin:FrameSlotOrigin * name:string
    | FrameUnknown of string

let private origins = Dictionary<Ident, FrameSlotOrigin>()
let private preseeds = Dictionary<Ident, FrameSlotOrigin>()
let private syntheticNameOrigins = Dictionary<string, FrameSlotOrigin>()
type ContinuationCaptureDescriptor = {
    Index: int
    Origin: FrameSlotOrigin
}

type AwaitSafepointDescriptor = {
    SiteId: int option
    Ordinal: int option
    Pending: FrameSlotOrigin
    ResumeValue: FrameSlotOrigin
    EvalStack: FrameSlotOrigin list
    ControlStack: FrameSlotOrigin list
}

type FunctionFrameMetadataScope = {
    DebugName: string
    AwaitSafepoints: AwaitSafepointDescriptor list
    ResultEvents: (FrameResultKind * FrameSlotOrigin) list
}

let mutable private awaitSafepointQueue: AwaitSafepointDescriptor list = []
let mutable private functionFrameMetadataScopes: FunctionFrameMetadataScope list = []
let mutable private functionFrameMetadataScopeCursor = 0
let private functionFrameMetadataScopesByName = Dictionary<string, Queue<FunctionFrameMetadataScope>>()
let mutable private currentAwaitSafepointQueue: AwaitSafepointDescriptor list option = None
let private currentJsResultQueuesByKind = Dictionary<FrameResultKind, FrameSlotOrigin list>()
let mutable private currentFunctionFrameMetadataActive = false
let private awaitControlStacksByResult = Dictionary<Ident, FrameSlotOrigin list>()
let private awaitEvalStacksByResult = Dictionary<Ident, FrameSlotOrigin list>()
let private awaitSitesByResult = Dictionary<Ident, int option * int option>()
let private awaitRejectedContinuationsByResult = Dictionary<Ident, Ident>()
let private awaitRejectedControlTargetsByResult = Dictionary<Ident, FrameSlotOrigin * Ident>()
let private jsResultQueuesByKind = Dictionary<FrameResultKind, FrameSlotOrigin list>()

let private appendJsResultEvent (queues: Dictionary<FrameResultKind, FrameSlotOrigin list>) kind origin =
    let existing = match queues.TryGetValue kind with true, xs -> xs | _ -> []
    queues.[kind] <- existing @ [origin]

let private seedJsResultQueue (queues: Dictionary<FrameResultKind, FrameSlotOrigin list>) (events: (FrameResultKind * FrameSlotOrigin) list) =
    queues.Clear()
    for kind, origin in events do
        appendJsResultEvent queues kind origin

let private tryTakeJsResultOriginFrom (queues: Dictionary<FrameResultKind, FrameSlotOrigin list>) (kind: FrameResultKind) =
    match queues.TryGetValue kind with
    | true, head :: tail ->
        queues.[kind] <- tail
        Some head
    | _ -> None

let clear () =
    origins.Clear()
    // Await/result queues may be seeded immediately before compilation; clear only
    // derived per-run lookup tables here.
    awaitControlStacksByResult.Clear()
    awaitEvalStacksByResult.Clear()
    awaitSitesByResult.Clear()
    awaitRejectedContinuationsByResult.Clear()
    awaitRejectedControlTargetsByResult.Clear()
    for KeyValue(k, v) in preseeds do origins.[k] <- v
    preseeds.Clear()

let clearSeededMetadata () =
    awaitSafepointQueue <- []
    functionFrameMetadataScopes <- []
    functionFrameMetadataScopeCursor <- 0
    functionFrameMetadataScopesByName.Clear()
    currentAwaitSafepointQueue <- None
    currentFunctionFrameMetadataActive <- false
    currentJsResultQueuesByKind.Clear()
    jsResultQueuesByKind.Clear()
    syntheticNameOrigins.Clear()

let set (id: Ident) (origin: FrameSlotOrigin) =
    origins.[id] <- origin

let preseed (id: Ident) (origin: FrameSlotOrigin) =
    preseeds.[id] <- origin

let seedSyntheticNameOrigin (name: string) (origin: FrameSlotOrigin) =
    syntheticNameOrigins.[name] <- origin

let tryGetSyntheticNameOrigin (name: string) =
    match syntheticNameOrigins.TryGetValue name with
    | true, origin -> Some origin
    | _ -> None

let setAwaitControlStack (awaitResult: Ident) (controlStack: FrameSlotOrigin list) =
    awaitControlStacksByResult.[awaitResult] <- controlStack

let tryGetAwaitControlStack (awaitResult: Ident) =
    match awaitControlStacksByResult.TryGetValue awaitResult with
    | true, origins -> Some origins
    | _ -> None

let setAwaitEvalStack (awaitResult: Ident) (evalStack: FrameSlotOrigin list) =
    awaitEvalStacksByResult.[awaitResult] <- evalStack

let tryGetAwaitEvalStack (awaitResult: Ident) =
    match awaitEvalStacksByResult.TryGetValue awaitResult with
    | true, origins -> Some origins
    | _ -> None

let setAwaitSite (awaitResult: Ident) (siteId: int option) (ordinal: int option) =
    awaitSitesByResult.[awaitResult] <- (siteId, ordinal)

let tryGetAwaitSite (awaitResult: Ident) =
    match awaitSitesByResult.TryGetValue awaitResult with
    | true, site -> Some site
    | _ -> None

let setAwaitRejectedContinuation (awaitResult: Ident) (contName: Ident) =
    awaitRejectedContinuationsByResult.[awaitResult] <- contName

let tryGetAwaitRejectedContinuation (awaitResult: Ident) =
    match awaitRejectedContinuationsByResult.TryGetValue awaitResult with
    | true, contName -> Some contName
    | _ -> None

let setAwaitRejectedControlTarget (awaitResult: Ident) (controlOrigin: FrameSlotOrigin) (contName: Ident) =
    awaitRejectedControlTargetsByResult.[awaitResult] <- (controlOrigin, contName)

let tryGetAwaitRejectedControlTarget (awaitResult: Ident) =
    match awaitRejectedControlTargetsByResult.TryGetValue awaitResult with
    | true, target -> Some target
    | _ -> None

let seedAwaitSafepoints (descriptors: AwaitSafepointDescriptor list) =
    awaitSafepointQueue <- descriptors
    currentAwaitSafepointQueue <- None

let seedFunctionFrameMetadataScopes (scopes: FunctionFrameMetadataScope list) =
    functionFrameMetadataScopes <- scopes
    functionFrameMetadataScopeCursor <- 0
    functionFrameMetadataScopesByName.Clear()
    for scope in scopes do
        let queue =
            match functionFrameMetadataScopesByName.TryGetValue scope.DebugName with
            | true, existing -> existing
            | false, _ ->
                let created = Queue<FunctionFrameMetadataScope>()
                functionFrameMetadataScopesByName.[scope.DebugName] <- created
                created
        queue.Enqueue scope
    currentAwaitSafepointQueue <- None
    currentFunctionFrameMetadataActive <- false
    currentJsResultQueuesByKind.Clear()

let enterFunctionFrameMetadataScope (debugName: string) (containsAwait: bool) =
    currentJsResultQueuesByKind.Clear()
    if functionFrameMetadataScopes.IsEmpty || not containsAwait then
        currentAwaitSafepointQueue <- None
        currentFunctionFrameMetadataActive <- false
    else
        match functionFrameMetadataScopesByName.TryGetValue debugName with
        | true, queue when queue.Count > 0 ->
            let scope = queue.Dequeue()
            currentAwaitSafepointQueue <- Some scope.AwaitSafepoints
            seedJsResultQueue currentJsResultQueuesByKind scope.ResultEvents
            currentFunctionFrameMetadataActive <- true
        | _ ->
            currentAwaitSafepointQueue <- Some []
            currentFunctionFrameMetadataActive <- false

let tryTakeAwaitSafepoint () =
    match currentAwaitSafepointQueue with
    | Some (head :: tail) ->
        currentAwaitSafepointQueue <- Some tail
        Some head
    | Some [] -> None
    | None ->
        match awaitSafepointQueue with
        | head :: tail ->
            awaitSafepointQueue <- tail
            Some head
        | [] -> None

let seedJsResultOriginEvents (events: (FrameResultKind * FrameSlotOrigin) list) =
    seedJsResultQueue jsResultQueuesByKind events

let tryTakeJsResultOriginKind (kind: FrameResultKind) =
    if currentFunctionFrameMetadataActive then
        tryTakeJsResultOriginFrom currentJsResultQueuesByKind kind
    else
        tryTakeJsResultOriginFrom jsResultQueuesByKind kind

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
