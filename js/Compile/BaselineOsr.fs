module Js.Compile.BaselineOsr

open Js.IR.FrameState
open Js.Lang.Ast
open System
open System.Collections.Generic

type OsrPointKind =
    | AwaitPoint
    | YieldPoint
    | HotLoopPoint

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
    Kind: OsrPointKind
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
let private jsirAwaitSitesByFunction = Dictionary<string, Js.Compile.JsIRFrameState.AwaitSite list>()
let private jsirFrameSafepointCursor = Dictionary<string, int>()
let private awaitResumeDescriptorsBySite = Dictionary<int, AwaitResumeDescriptor>()
let private awaitResumeDescriptorsByFunction = Dictionary<string, AwaitResumeDescriptor list>()
let private awaitResumeDescriptorCursor = Dictionary<string, int>()
let private awaitResumeDescriptorResolverAttemptsBySite = HashSet<int>()
let private awaitResumeDescriptorResolverAttemptsByFunction = HashSet<string>()
let mutable private awaitResumeDescriptorResolver : (int option -> int option -> AwaitResumeDescriptor list) option = None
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

let private tryTakeCanonicalAwaitSite (functionName: string) =
    match jsirAwaitSitesByFunction.TryGetValue functionName with
    | true, sites when sites.Length > 0 ->
        let idx = match jsirFrameSafepointCursor.TryGetValue functionName with true, v -> v | _ -> 0
        jsirFrameSafepointCursor.[functionName] <- idx + 1
        if idx < sites.Length then Some sites.[idx] else None
    | _ -> None

let private addAwaitResumeDescriptors (descriptors: AwaitResumeDescriptor list) =
    descriptors
    |> List.iter (fun descriptor ->
        descriptor.CanonicalSiteId
        |> Option.iter (fun siteId -> awaitResumeDescriptorsBySite.[siteId] <- descriptor))
    descriptors
    |> List.groupBy (fun d -> d.EnclosingFunction)
    |> List.iter (fun (fn, items) ->
        match fn with
        | Some name -> awaitResumeDescriptorsByFunction.[name] <- items
        | None -> ())

let private tryLookupAwaitResumeDescriptor (functionName: string) (canonicalSite: Js.Compile.JsIRFrameState.AwaitSite option) =
    match canonicalSite with
    | Some site ->
        match awaitResumeDescriptorsBySite.TryGetValue site.SiteId with
        | true, descriptor -> Some descriptor
        | _ -> None
    | None ->
        let byFunction =
            match awaitResumeDescriptorsByFunction.TryGetValue functionName with
            | true, descriptors when descriptors.Length > 0 ->
                let idx = match awaitResumeDescriptorCursor.TryGetValue functionName with true, v -> v | _ -> 0
                awaitResumeDescriptorCursor.[functionName] <- idx + 1
                if idx < descriptors.Length then Some descriptors.[idx] else None
            | _ -> None
        byFunction

let private maybeMaterializeAwaitResumeDescriptors (functionName: string) (canonicalSite: Js.Compile.JsIRFrameState.AwaitSite option) =
    match awaitResumeDescriptorResolver with
    | None -> ()
    | Some resolver ->
        let siteId = canonicalSite |> Option.map (fun site -> site.SiteId)
        let siteOrdinal = canonicalSite |> Option.map (fun site -> site.Ordinal)
        let shouldResolve =
            match siteId with
            | Some id -> awaitResumeDescriptorResolverAttemptsBySite.Add id
            | None -> awaitResumeDescriptorResolverAttemptsByFunction.Add functionName
        if shouldResolve then
            let descriptors = resolver siteId siteOrdinal
            awaitResumeDescriptorMaterializations <- awaitResumeDescriptorMaterializations + 1
            addAwaitResumeDescriptors descriptors

let private tryTakeAwaitResumeDescriptor (functionName: string) (canonicalSite: Js.Compile.JsIRFrameState.AwaitSite option) =
    match tryLookupAwaitResumeDescriptor functionName canonicalSite with
    | Some descriptor -> Some descriptor
    | None ->
        maybeMaterializeAwaitResumeDescriptors functionName canonicalSite
        tryLookupAwaitResumeDescriptor functionName canonicalSite

let clearAwaitResumeDescriptors () =
    awaitResumeDescriptorsBySite.Clear()
    awaitResumeDescriptorsByFunction.Clear()
    awaitResumeDescriptorCursor.Clear()
    awaitResumeDescriptorResolverAttemptsBySite.Clear()
    awaitResumeDescriptorResolverAttemptsByFunction.Clear()
    awaitResumeDescriptorResolver <- None
    awaitResumeDescriptorMaterializations <- 0

let seedAwaitResumeDescriptors (descriptors: AwaitResumeDescriptor list) =
    clearAwaitResumeDescriptors()
    addAwaitResumeDescriptors descriptors

let seedLazyAwaitResumeDescriptors (resolver: int option -> int option -> AwaitResumeDescriptor list) =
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
    jsirAwaitSitesByFunction.Clear()
    jsirFrameSafepointCursor.Clear()

let seedJsIrAwaitSites (jsir: Js.Compile.JsIR.Program) =
    clearJsIrFrameSafepoints()
    try
        let byFn = Js.Compile.JsIRFrameState.collectAwaitSites jsir
        for KeyValue(name, sites) in byFn do
            jsirAwaitSitesByFunction.[name] <- sites
        match Environment.GetEnvironmentVariable("JS_BASELINE_TRACE_OSR") with
        | "1" ->
            for KeyValue(_, sites) in byFn do
                for site in sites do
                    eprintfn "[baseline-osr-jsir-frame] %s" (Js.Compile.JsIRFrameState.formatAwaitSite site)
        | _ -> ()
    with ex ->
        if Environment.GetEnvironmentVariable("JS_BASELINE_TRACE_OSR") = "1" then
            eprintfn "[baseline-osr-jsir-frame] unavailable: %s" ex.Message

let seedJsIrFrameSafepoints (program: Program) =
    seedJsIrAwaitSites (Js.Compile.JsAstToJsIR.compileProgram program)

let registerOsrPoint kind functionName functionIndex locals captures parameters evalDepth isAsyncFunction =
    let id = nextOsrPointId
    nextOsrPointId <- nextOsrPointId + 1
    let canonical = tryTakeCanonicalAwaitSite functionName
    let canonicalSafepoint = canonical |> Option.map (fun site -> site.Safepoint)
    let canonicalEvalStack = canonicalSafepoint |> Option.map (fun p -> p.EvalStack) |> Option.defaultValue []
    let canonicalControlStack = canonicalSafepoint |> Option.map (fun p -> p.ControlStack) |> Option.defaultValue []
    let canonicalPending = canonicalSafepoint |> Option.map (fun p -> p.Pending)
    let canonicalResume = canonicalSafepoint |> Option.map (fun p -> p.ResumeValue)
    let awaitResume = tryTakeAwaitResumeDescriptor functionName canonical
    let evalDepth = requiredEvalDepth canonicalEvalStack canonicalPending canonicalResume evalDepth
    let controlDepth = max 2 canonicalControlStack.Length
    let frameSlots = buildOsrFrameSlots parameters locals captures evalDepth canonicalEvalStack controlDepth canonicalControlStack
    let info = {
        Id = id
        FunctionName = functionName
        FunctionIndex = functionIndex
        Kind = kind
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
        eprintfn "[baseline-osr] point=%d kind=%A fn=%s ft=%A locals=%d captures=%d stackDepth=%d async=%b localNames=[%s] captureNames=[%s] params=[%s]"
            id kind info.FunctionName info.FunctionIndex info.Locals.Length info.Captures.Length info.EvalStackDepth info.IsAsyncFunction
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
