module Js.Compile.BaselineOsr

open Js.IR.FrameState
open System
open System.Collections.Generic

type OsrFrameSlotKind =
    | OsrThisSlot
    | OsrArgSlot of int
    | OsrLocalSlot of int
    | OsrCaptureSlot of int
    | OsrEvalSlot of int
    | OsrControlSlot of int

type OsrFrameSlot = {
    Kind: OsrFrameSlotKind
    Name: string option
    Origin: FrameSlotOrigin
}

type OsrPointInfo = {
    Id: int
    FunctionName: string
    FunctionIndex: int option
    CanonicalAwaitSiteId: int option
    CanonicalAwaitSiteOrdinal: int option
    Locals: string list
    Captures: string list
    Parameters: string list
    EvalStackDepth: int
    FrameSlots: OsrFrameSlot list
    CanonicalEvalStack: FrameSlotOrigin list
    CanonicalControlStack: FrameSlotOrigin list
    CanonicalPending: FrameSlotOrigin option
    CanonicalResume: FrameSlotOrigin option
    IsAsyncFunction: bool
    AwaitResume: AwaitResumeDescriptor option
}

and AwaitResumeDescriptor = {
    EnclosingFunction: string option
    CanonicalSiteId: int option
    CanonicalSiteOrdinal: int option
    ContinuationName: string
    ContinuationFuncTableIndex: int
    AwaitPendingOrigin: FrameSlotOrigin option
    EnclosingEnvCaptureCount: int option
    EnclosingEnvCaptureOrigins: FrameSlotOrigin list option
    EnclosingEnvResumeSlots: int list option
    CaptureOrigins: FrameSlotOrigin list
    HasEnvParam: bool
    ContinuationUserParamCount: int
}

let private osrPoints = Dictionary<int, OsrPointInfo>()
let mutable private nextOsrPointId = 1
/// The canonical safepoint map, keyed by the SiteId stamped on the JsIR node.
/// There is no per-function cursor: a suspension point is named, not counted.
let private jsirAwaitSitesBySiteId = Dictionary<int, Js.Compile.JsIRFrameState.AwaitSite>()
let private awaitResumeDescriptorsBySite = Dictionary<int, AwaitResumeDescriptor>()
let private awaitResumeDescriptorResolverAttemptsBySite = HashSet<int>()
let mutable private awaitResumeDescriptorResolver : (int -> AwaitResumeDescriptor list) option = None
let mutable private awaitResumeDescriptorMaterializations = 0

let private buildOsrFrameSlots (parameters: string list) (locals: string list) (captures: string list) (evalDepth: int) (canonicalEvalStack: FrameSlotOrigin list) (controlDepth: int) (canonicalControlStack: FrameSlotOrigin list) =
    [ yield { Kind = OsrThisSlot; Name = Some "this"; Origin = FrameThis }
      yield! parameters |> List.mapi (fun i name -> { Kind = OsrArgSlot i; Name = Some name; Origin = FrameArg i })
      yield! locals |> List.mapi (fun i name -> { Kind = OsrLocalSlot i; Name = Some name; Origin = FrameLocal name })
      yield! captures |> List.mapi (fun i name -> { Kind = OsrCaptureSlot i; Name = Some name; Origin = FrameCapture i })
      yield! [0 .. max 0 evalDepth - 1] |> List.map (fun i -> { Kind = OsrEvalSlot i; Name = None; Origin = canonicalEvalStack |> List.tryItem i |> Option.defaultValue (FrameEval i) })
      yield! [0 .. max 0 controlDepth - 1] |> List.map (fun i -> { Kind = OsrControlSlot i; Name = None; Origin = canonicalControlStack |> List.tryItem i |> Option.defaultValue (FrameControl i) }) ]

let private evalOriginDepth = function
    | FrameEval i -> i + 1
    | _ -> 0

let private requiredEvalDepth (canonicalEvalStack: FrameSlotOrigin list) (pending: FrameSlotOrigin option) (resume: FrameSlotOrigin option) evalDepth =
    [ yield evalDepth
      yield canonicalEvalStack.Length
      yield! canonicalEvalStack |> List.map evalOriginDepth
      yield pending |> Option.map evalOriginDepth |> Option.defaultValue 0
      yield resume |> Option.map evalOriginDepth |> Option.defaultValue 0 ]
    |> List.max

let updateOsrPointEvalDepth (id: int) (evalDepth: int) =
    match osrPoints.TryGetValue id with
    | true, info ->
        let depth = requiredEvalDepth info.CanonicalEvalStack info.CanonicalPending info.CanonicalResume evalDepth
        let controlDepth = max 2 info.CanonicalControlStack.Length
        let info' = { info with EvalStackDepth = depth; FrameSlots = buildOsrFrameSlots info.Parameters info.Locals info.Captures depth info.CanonicalEvalStack controlDepth info.CanonicalControlStack }
        osrPoints.[id] <- info'
    | _ -> ()

let private addAwaitResumeDescriptors (descriptors: AwaitResumeDescriptor list) =
    descriptors
    |> List.iter (fun descriptor ->
        descriptor.CanonicalSiteId
        |> Option.iter (fun siteId -> awaitResumeDescriptorsBySite.[siteId] <- descriptor))

let private tryLookupAwaitResumeDescriptor (siteId: int) =
    match awaitResumeDescriptorsBySite.TryGetValue siteId with
    | true, descriptor -> Some descriptor
    | _ -> None

let private maybeMaterializeAwaitResumeDescriptors (siteId: int) =
    match awaitResumeDescriptorResolver with
    | None -> ()
    | Some resolver ->
        if awaitResumeDescriptorResolverAttemptsBySite.Add siteId then
            let descriptors = resolver siteId
            awaitResumeDescriptorMaterializations <- awaitResumeDescriptorMaterializations + 1
            addAwaitResumeDescriptors descriptors

let private tryTakeAwaitResumeDescriptor (siteId: int) =
    match tryLookupAwaitResumeDescriptor siteId with
    | Some descriptor -> Some descriptor
    | None ->
        maybeMaterializeAwaitResumeDescriptors siteId
        tryLookupAwaitResumeDescriptor siteId

let clearAwaitResumeDescriptors () =
    awaitResumeDescriptorsBySite.Clear()
    awaitResumeDescriptorResolverAttemptsBySite.Clear()
    awaitResumeDescriptorResolver <- None
    awaitResumeDescriptorMaterializations <- 0

let seedAwaitResumeDescriptors (descriptors: AwaitResumeDescriptor list) =
    clearAwaitResumeDescriptors()
    addAwaitResumeDescriptors descriptors

let seedLazyAwaitResumeDescriptors (resolver: int -> AwaitResumeDescriptor list) =
    clearAwaitResumeDescriptors()
    awaitResumeDescriptorResolver <- Some resolver

let getAwaitResumeDescriptorCount () =
    awaitResumeDescriptorsBySite.Count

let getAwaitResumeDescriptorMaterializationCount () =
    awaitResumeDescriptorMaterializations

let getAwaitResumeDescriptorsSnapshotForTesting () : AwaitResumeDescriptor list =
    awaitResumeDescriptorsBySite.Values
    |> Seq.toList

let clearJsIrFrameSafepoints () =
    jsirAwaitSitesBySiteId.Clear()

let seedJsIrAwaitSites (jsir: Js.Compile.JsIR.Program) =
    clearJsIrFrameSafepoints()
    try
        for KeyValue(siteId, site) in Js.Compile.JsIRFrameState.collectAwaitSitesBySiteId jsir do
            jsirAwaitSitesBySiteId.[siteId] <- site
        match Environment.GetEnvironmentVariable("JS_BASELINE_TRACE_OSR") with
        | "1" ->
            for KeyValue(_, site) in jsirAwaitSitesBySiteId do
                eprintfn "[baseline-osr-jsir-frame] %s" (Js.Compile.JsIRFrameState.formatAwaitSite site)
        | _ -> ()
    with ex ->
        if Environment.GetEnvironmentVariable("JS_BASELINE_TRACE_OSR") = "1" then
            eprintfn "[baseline-osr-jsir-frame] unavailable: %s" ex.Message

/// The canonical safepoint for a JsIR suspension node. Seeding is unconditional
/// for programs that contain await/async, so a lookup miss means the baseline is
/// emitting a suspension the canonical walk never saw: a bug, not a fallback.
let private canonicalAwaitSite (siteId: int) =
    match jsirAwaitSitesBySiteId.TryGetValue siteId with
    | true, site -> Some site
    | _ ->
        if jsirAwaitSitesBySiteId.Count = 0 then
            // No JsIR safepoints seeded at all (program has no await/async, or the
            // canonical walk was skipped). Nothing to correlate.
            None
        else
            failwithf "baseline OSR: JsIR suspension site %d has no canonical safepoint" siteId

/// Registers an OSR point for the JsIR suspension node `siteId`. The frame layout
/// is taken from that node's canonical safepoint: no name sorting, no cursors.
/// Await suspension is the only kind of OSR point there is: there is no tiering
/// JIT, so no hot-loop entry, and generators do not register points here.
let registerOsrPoint (siteId: int) functionName functionIndex locals captures parameters evalDepth isAsyncFunction =
    let id = nextOsrPointId
    nextOsrPointId <- nextOsrPointId + 1
    let canonical = canonicalAwaitSite siteId
    let canonicalSafepoint = canonical |> Option.map (fun site -> site.Safepoint)
    let canonicalEvalStack = canonicalSafepoint |> Option.map (fun p -> p.EvalStack) |> Option.defaultValue []
    let canonicalControlStack = canonicalSafepoint |> Option.map (fun p -> p.ControlStack) |> Option.defaultValue []
    let canonicalPending = canonicalSafepoint |> Option.map (fun p -> p.Pending)
    let canonicalResume = canonicalSafepoint |> Option.map (fun p -> p.ResumeValue)
    let awaitResume = canonical |> Option.bind (fun site -> tryTakeAwaitResumeDescriptor site.SiteId)
    let evalDepth = requiredEvalDepth canonicalEvalStack canonicalPending canonicalResume evalDepth
    let controlDepth = max 2 canonicalControlStack.Length
    let frameSlots = buildOsrFrameSlots parameters locals captures evalDepth canonicalEvalStack controlDepth canonicalControlStack
    let info = {
        Id = id
        FunctionName = functionName
        FunctionIndex = functionIndex
        CanonicalAwaitSiteId = canonical |> Option.map (fun site -> site.SiteId)
        CanonicalAwaitSiteOrdinal = canonical |> Option.map (fun site -> site.Ordinal)
        Locals = locals
        Captures = captures
        Parameters = parameters
        EvalStackDepth = evalDepth
        FrameSlots = frameSlots
        CanonicalEvalStack = canonicalEvalStack
        CanonicalControlStack = canonicalControlStack
        CanonicalPending = canonicalPending
        CanonicalResume = canonicalResume
        IsAsyncFunction = isAsyncFunction
        AwaitResume = awaitResume
    }
    osrPoints.[id] <- info
    if Environment.GetEnvironmentVariable("JS_BASELINE_TRACE_OSR") = "1" then
        eprintfn "[baseline-osr] point=%d fn=%s ft=%A locals=%d captures=%d stackDepth=%d async=%b localNames=[%s] captureNames=[%s] params=[%s]"
            id info.FunctionName info.FunctionIndex info.Locals.Length info.Captures.Length info.EvalStackDepth info.IsAsyncFunction
            (String.concat "," info.Locals) (String.concat "," info.Captures) (String.concat "," info.Parameters)
    id

let getOsrPointsSnapshot () : OsrPointInfo list =
    osrPoints.Values |> Seq.toList |> List.sortBy (fun p -> p.Id)

let tryGetOsrPointInfo (id: int) : OsrPointInfo option =
    match osrPoints.TryGetValue id with
    | true, info -> Some info
    | _ -> None

let clearOsrPoints () =
    osrPoints.Clear()
    nextOsrPointId <- 1
    clearAwaitResumeDescriptors()

let resetProcessLocalStateForTesting () =
    clearOsrPoints()
    clearJsIrFrameSafepoints()
