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
type ContinuationCaptureDescriptor = {
    Index: int
    Origin: FrameSlotOrigin
}

/// The canonical frame layout of ONE suspension point, named by the id stamped on
/// its JsIR node. `Ordinal` is its position inside its function: diagnostics only,
/// never identity.
type AwaitSafepointDescriptor = {
    SiteId: int
    Ordinal: int
    Pending: FrameSlotOrigin
    ResumeValue: FrameSlotOrigin
    EvalStack: FrameSlotOrigin list
    ControlStack: FrameSlotOrigin list
}

/// The frame metadata of ONE JsIR function, named by its `FuncDef.FuncId` (the
/// top-level program body included). Not by a debug name: two functions can share
/// a name, and a rewritten tree can lose one.
type FunctionFrameMetadataScope = {
    FuncId: int
    AwaitSafepoints: AwaitSafepointDescriptor list
    ResultEvents: (FrameResultKind * FrameSlotOrigin) list
}

/// SiteId -> safepoint, and SiteId -> owning FuncId. Both are read straight off
/// the JsIR nodes; there is no cursor, no queue, and no name in this boundary.
let private awaitSafepointsBySiteId = Dictionary<int, AwaitSafepointDescriptor>()
let private funcIdBySiteId = Dictionary<int, int>()
let private resultEventsByFuncId = Dictionary<int, (FrameResultKind * FrameSlotOrigin) list>()
/// False when the compilation has no JsIR behind it at all (the F#/FCS front-end,
/// or a CPS unit test): then there IS no canonical frame metadata and awaits get
/// no OSR frame. It is NOT a fallback for a lookup that should have succeeded —
/// once metadata is seeded, a missing site id is a hard failure.
let mutable private frameMetadataSeeded = false
let private currentJsResultQueuesByKind = Dictionary<FrameResultKind, FrameSlotOrigin list>()
let mutable private currentFunctionFrameMetadataActive = false
let private awaitControlStacksByResult = Dictionary<Ident, FrameSlotOrigin list>()
let private awaitEvalStacksByResult = Dictionary<Ident, FrameSlotOrigin list>()
let private awaitSitesByResult = Dictionary<Ident, int * int>()
let private awaitRejectedContinuationsByResult = Dictionary<Ident, Ident>()
let private awaitRejectedControlTargetsByResult = Dictionary<Ident, FrameSlotOrigin * Ident>()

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
    awaitSafepointsBySiteId.Clear()
    funcIdBySiteId.Clear()
    resultEventsByFuncId.Clear()
    frameMetadataSeeded <- false
    currentFunctionFrameMetadataActive <- false
    currentJsResultQueuesByKind.Clear()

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

let setAwaitEvalStack (awaitResult: Ident) (evalStack: FrameSlotOrigin list) =
    awaitEvalStacksByResult.[awaitResult] <- evalStack

let tryGetAwaitEvalStack (awaitResult: Ident) =
    match awaitEvalStacksByResult.TryGetValue awaitResult with
    | true, origins -> Some origins
    | _ -> None

let setAwaitSite (awaitResult: Ident) (siteId: int) (ordinal: int) =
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

/// Index the canonical JsIR frame metadata by id. A site id is claimed by exactly
/// one function and describes exactly one frame; a conflict is a bug in the JsIR
/// identity stamping, so it fails hard instead of picking a winner.
let seedFunctionFrameMetadataScopes (scopes: FunctionFrameMetadataScope list) =
    clearSeededMetadata()
    for scope in scopes do
        match resultEventsByFuncId.TryGetValue scope.FuncId with
        | true, existing when existing <> scope.ResultEvents ->
            failwithf "frame metadata: JsIR function %d described by two conflicting scopes" scope.FuncId
        | _ -> resultEventsByFuncId.[scope.FuncId] <- scope.ResultEvents
        for safepoint in scope.AwaitSafepoints do
            match funcIdBySiteId.TryGetValue safepoint.SiteId with
            | true, owner when owner <> scope.FuncId ->
                failwithf
                    "frame metadata: suspension site %d claimed by JsIR functions %d and %d"
                    safepoint.SiteId owner scope.FuncId
            | _ -> ()
            match awaitSafepointsBySiteId.TryGetValue safepoint.SiteId with
            | true, existing when existing <> safepoint ->
                failwithf "frame metadata: suspension site %d described by two conflicting frames" safepoint.SiteId
            | _ -> ()
            funcIdBySiteId.[safepoint.SiteId] <- scope.FuncId
            awaitSafepointsBySiteId.[safepoint.SiteId] <- safepoint
    frameMetadataSeeded <- not scopes.IsEmpty

/// True once canonical JsIR frame metadata has been seeded for this compilation.
let hasSeededFrameMetadata () = frameMetadataSeeded

/// Enter the metadata scope of the JsIR function that owns `siteIds` — the
/// suspension sites the function body being emitted actually contains, read off
/// its `SAwait` nodes. The owning FuncId is looked up by site id: no debug name,
/// no queue, no walk order. A body with no suspension sites has no scope.
let enterFunctionFrameMetadataScope (siteIds: int list) =
    currentJsResultQueuesByKind.Clear()
    currentFunctionFrameMetadataActive <- false
    if frameMetadataSeeded && not (List.isEmpty siteIds) then
        let owners =
            siteIds
            |> List.map (fun siteId ->
                match funcIdBySiteId.TryGetValue siteId with
                | true, funcId -> funcId
                | _ -> failwithf "frame metadata: suspension site %d has no canonical JsIR safepoint" siteId)
            |> List.distinct
        match owners with
        | [funcId] ->
            match resultEventsByFuncId.TryGetValue funcId with
            | true, events ->
                seedJsResultQueue currentJsResultQueuesByKind events
                currentFunctionFrameMetadataActive <- true
            | _ -> failwithf "frame metadata: JsIR function %d has suspension sites but no scope" funcId
        | _ ->
            failwithf
                "frame metadata: one function body carries suspension sites of several JsIR functions (%A)"
                owners

/// THE canonical safepoint of a suspension point, by the id its JsIR node carries.
/// `None` only when this compilation has no JsIR metadata at all; once metadata is
/// seeded, an unknown site id is a bug and fails hard.
let tryAwaitSafepointForSite (siteId: int) : AwaitSafepointDescriptor option =
    if not frameMetadataSeeded then None
    else
        match awaitSafepointsBySiteId.TryGetValue siteId with
        | true, safepoint -> Some safepoint
        | _ -> failwithf "frame metadata: suspension site %d has no canonical JsIR safepoint" siteId

let tryTakeJsResultOriginKind (kind: FrameResultKind) =
    if currentFunctionFrameMetadataActive then
        tryTakeJsResultOriginFrom currentJsResultQueuesByKind kind
    else
        None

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
