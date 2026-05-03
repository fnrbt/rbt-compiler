module Js.Compile.BaselineV3OsrCapturePlan

open System
open Js.Compile.BaselineV3OsrTypes
module Id = Js.IR.Ident
module Linearity = Js.IR.Linearity

let private walkLinearityExprBodyFirst (folder: 'a -> Linearity.LExpr -> 'a option) (initial: 'a) (expr: Linearity.LExpr) =
    let rec walk acc expr =
        let acc = folder acc expr |> Option.defaultValue acc
        match expr with
        | Linearity.LLetVal(_, _, body)
        | Linearity.LLetPrim(_, _, _, body)
        | Linearity.LLetDup(_, _, _, body)
        | Linearity.LDrop(_, body)
        | Linearity.LLetLoad(_, _, _, body)
        | Linearity.LStore(_, _, _, body)
        | Linearity.LLetAllocBox(_, _, body)
        | Linearity.LLetLoadBox(_, _, body)
        | Linearity.LStoreBox(_, _, body)
        | Linearity.LLetMakeClosure(_, _, _, body)
        | Linearity.LLetEnvGet(_, _, _, body)
        | Linearity.LLetJsPropGet(_, _, _, body)
        | Linearity.LJsPropSet(_, _, _, body)
        | Linearity.LLetJsPropGetDyn(_, _, _, body)
        | Linearity.LJsPropSetDyn(_, _, _, body)
        | Linearity.LLetJsArrayGet(_, _, _, body)
        | Linearity.LJsArraySet(_, _, _, body)
        | Linearity.LLetJsNewArray(_, _, body)
        | Linearity.LLetJsNewObject(_, _, body)
        | Linearity.LLetFuncAddr(_, _, body)
        | Linearity.LLetICGet(_, _, _, _, body)
        | Linearity.LCall(_, _, _, body)
        | Linearity.LCallIndirect(_, _, _, body)
        | Linearity.LClosureCall(_, _, _, body) -> walk acc body
        | Linearity.LLetAwait(_, _, _, _, resumeBody) -> walk acc resumeBody
        | Linearity.LLetCont(_, _, _, contBody, body) -> walk (walk acc body) contBody
        | Linearity.LIf(_, t, e) -> walk (walk acc t) e
        | Linearity.LTry(body, catches, catchAll) ->
            let acc = walk acc body
            let acc = catches |> List.fold (fun a (_, _, h) -> walk a h) acc
            catchAll |> Option.map (walk acc) |> Option.defaultValue acc
        | Linearity.LAppCont _ | Linearity.LThrow _ | Linearity.LRethrow _ | Linearity.LHalt _ -> acc
    walk initial expr

let private walkProgramBodyFirst folder initial (prog: Linearity.LProgram) =
    let acc = prog.Functions |> List.fold (fun a f -> walkLinearityExprBodyFirst folder a f.Body) initial
    walkLinearityExprBodyFirst folder acc prog.Main

type CapturePlan = {
    SelectedCaptureLabels: string list
    SelectedCaptureAtoms: BaselineV3OsrCaptureAtom list
    ClosurePlans: Map<string, string * BaselineV3OsrCaptureAtom list>
    OriginalEnvCaptureOrigins: Js.IR.FrameState.ContinuationCaptureDescriptor list option
    OriginalEnvCaptures: BaselineV3OsrCaptureAtom list option
    NeededFunctionLabels: Set<string>
    UnmappableCaptures: string list
    CaptureDetails: string
    CaptureOriginSummary: string
    ClosurePlanSummary: string
}

let build
    (functionName: string)
    (pointInfo: Js.Compile.BaselineJIT3.OsrPointInfo)
    (awaitOutcome: BaselineV3OsrAwaitOutcome)
    (osrLinearProg: Linearity.LProgram)
    (info: Linearity.AwaitResumeInfo)
    (selectedCaptureInfo: Linearity.ContinuationCaptureInfo option)
    (resultEvents: Js.Compile.JsIRFrameState.ResultOriginEvent list) =

    let resumeMode = resumeModeOfAwaitOutcome awaitOutcome

    let frameOriginToAtom =
        pointInfo.FrameSlots
        |> List.collect (fun slot ->
            let atom =
                match slot.Kind with
                | Js.Compile.BaselineJIT3.OsrThisSlot -> OsrCaptureThis
                | Js.Compile.BaselineJIT3.OsrArgSlot i -> OsrCaptureArg i
                | Js.Compile.BaselineJIT3.OsrLocalSlot i -> OsrCaptureLocal i
                | Js.Compile.BaselineJIT3.OsrCaptureSlot i -> OsrCaptureCapture i
                | Js.Compile.BaselineJIT3.OsrEvalSlot i -> OsrCaptureEval i
                | Js.Compile.BaselineJIT3.OsrControlSlot i -> OsrCaptureControl i
            [ yield slot.Origin, atom
              match slot.Kind, slot.Name with
              | Js.Compile.BaselineJIT3.OsrCaptureSlot _, Some name -> yield Js.IR.FrameState.FrameLocal name, atom
              | _ -> () ])
        |> Map.ofList

    let exactSourceNameToAtom =
        [ yield! pointInfo.Parameters |> List.mapi (fun i name -> name, OsrCaptureArg i)
          yield! pointInfo.Locals |> List.mapi (fun i name -> name, OsrCaptureLocal i)
          yield! pointInfo.Captures |> List.mapi (fun i name -> name, OsrCaptureCapture i) ]
        |> Map.ofList

    let normalizeCaptureAtom = function
        | OsrCaptureClosure _ as c -> c
        | OsrCaptureUnresolved label ->
            exactSourceNameToAtom |> Map.tryFind label |> Option.defaultValue (OsrCaptureUnresolved label)
        | other -> other

    let linearityEnvParams =
        walkProgramBodyFirst
            (fun acc -> function
                | Linearity.LLetEnvGet(_, env, _, _) -> Some(Set.add env acc)
                | _ -> None)
            Set.empty
            osrLinearProg

    let contLabel = Id.toLabel info.ContName
    let selectedCaptureValuesForDescriptor = selectedCaptureInfo |> Option.map (fun c -> c.Values) |> Option.defaultValue info.ClosureCaptureValues
    let selectedCaptureLabels = selectedCaptureInfo |> Option.map (fun c -> c.Labels) |> Option.defaultValue (info.ClosureCaptureValues |> List.map (function Linearity.LVar id -> Id.toLabel id | Linearity.LConst bits -> sprintf "#const:0x%X" (uint64 bits)))
    let selectedCaptureOriginsSeedRaw =
        match selectedCaptureInfo with
        | Some captureInfo -> captureInfo.Descriptors |> List.sortBy (fun d -> d.Index) |> List.map (fun d -> d.Origin)
        | None -> info.ClosureCaptureDescriptors |> List.sortBy (fun d -> d.Index) |> List.map (fun d -> d.Origin)
    let earlyAliasBindings =
        walkProgramBodyFirst
            (fun acc -> function
                | Linearity.LLetVal(var, Linearity.LVar src, _) -> Some(Map.add (Id.toLabel var) (Id.toLabel src) acc)
                | _ -> None)
            Map.empty
            osrLinearProg
    let rec resolveEarlyAlias seen label =
        if Set.contains label seen then label
        else
            match Map.tryFind label earlyAliasBindings with
            | Some next -> resolveEarlyAlias (Set.add label seen) next
            | None -> label
    let neededUnknownCaptureLabels =
        (selectedCaptureValuesForDescriptor, selectedCaptureOriginsSeedRaw)
        ||> List.map2 (fun value origin ->
            match value, origin with
            | Linearity.LVar id, Js.IR.FrameState.FrameUnknown _ ->
                let label = Id.toLabel id
                [label; resolveEarlyAlias Set.empty label]
            | _ -> [])
        |> List.collect id
        |> Set.ofList

    let structuralOrigins =
        let queues = Collections.Generic.Dictionary<Js.IR.FrameState.FrameResultKind, Js.IR.FrameState.FrameSlotOrigin list>()
        for ev in resultEvents do
            let existing = match queues.TryGetValue ev.Kind with true, xs -> xs | _ -> []
            queues.[ev.Kind] <- existing @ [ev.Origin]
        let take kind =
            match queues.TryGetValue kind with
            | true, head :: tail -> queues.[kind] <- tail; Some head
            | _ -> None
        let mutable structuralEvalOrigins =
            pointInfo.CanonicalEvalStack
            |> List.filter (fun origin -> pointInfo.CanonicalResume <> Some origin)
        let takeStructuralEvalOrigin () =
            match structuralEvalOrigins with
            | head :: tail -> structuralEvalOrigins <- tail; Some head
            | [] -> None
        let functionThisParamOrigins =
            osrLinearProg.Functions
            |> List.choose (fun f ->
                match f.HasThisParam, f.Params with
                | true, thisParam :: _ -> Some(Id.toLabel thisParam, Js.IR.FrameState.FrameThis)
                | _ -> None)
            |> Map.ofList
        let seed =
            (selectedCaptureValuesForDescriptor, selectedCaptureOriginsSeedRaw)
            ||> List.fold2 (fun acc value origin ->
                match value with
                | Linearity.LVar id -> Map.add (Id.toLabel id) origin acc
                | Linearity.LConst _ -> acc) functionThisParamOrigins
        let originOfValue acc = function
            | Linearity.LConst bits -> Js.IR.FrameState.FrameConst bits
            | Linearity.LVar id ->
                let label = Id.toLabel id
                match Map.tryFind label acc with
                | Some origin -> origin
                | None -> Js.IR.FrameState.tryGet id |> Option.defaultValue (Js.IR.FrameState.FrameUnknown label)
        let addOrigin label origin acc =
            match Map.tryFind label acc with
            | Some (Js.IR.FrameState.FrameUnknown _) -> Map.add label origin acc
            | Some _ -> acc
            | None -> Map.add label origin acc
        let addOriginIfAbsent label origin acc =
            match Map.tryFind label acc with
            | Some _ -> acc
            | None -> Map.add label origin acc
        walkProgramBodyFirst
            (fun acc expr ->
                match expr with
                | Linearity.LLetVal(var, Linearity.LVar _, _) when Set.contains (Id.toLabel var) neededUnknownCaptureLabels -> Some acc
                | Linearity.LLetVal(var, value, _) -> Some(addOrigin (Id.toLabel var) (originOfValue acc value) acc)
                | Linearity.LLetPrim(var, _, _, _) when Set.contains (Id.toLabel var) neededUnknownCaptureLabels ->
                    takeStructuralEvalOrigin() |> Option.map (fun origin -> addOrigin (Id.toLabel var) origin acc)
                | Linearity.LLetMakeClosure(var, _funcName, captures, _) ->
                    let captureOrigins = captures |> List.map (originOfValue acc)
                    Some(addOrigin (Id.toLabel var) (Js.IR.FrameState.FrameClosure(Id.toLabel var, captureOrigins)) acc)
                | Linearity.LLetAllocBox(var, initial, _) ->
                    Some(addOrigin (Id.toLabel var) (Js.IR.FrameState.FrameBox(Id.toLabel var, originOfValue acc initial)) acc)
                | Linearity.LLetEnvGet(var, env, slot, _) ->
                    let envOrigin = originOfValue acc (Linearity.LVar env)
                    let origin =
                        match envOrigin with
                        | Js.IR.FrameState.FrameClosure(_, captures) -> captures |> List.tryItem slot |> Option.defaultValue (Js.IR.FrameState.FrameEnvSlot slot)
                        | Js.IR.FrameState.FrameEnv -> Js.IR.FrameState.FrameEnvSlot slot
                        | _ -> Js.IR.FrameState.FrameEnvSlot slot
                    Some(addOriginIfAbsent (Id.toLabel var) origin acc)
                | Linearity.LLetJsPropGet(var, obj, prop, _) ->
                    let baseOrigin = originOfValue acc obj
                    let origin =
                        match baseOrigin with
                        | Js.IR.FrameState.FrameGlobalThis
                        | Js.IR.FrameState.FrameEnvSlot 1 -> Js.IR.FrameState.FrameLocal prop
                        | _ ->
                            match take Js.IR.FrameState.ResultPropGet with
                            | Some origin -> origin
                            | None -> Js.IR.FrameState.FrameProperty(baseOrigin, prop)
                    Some(addOrigin (Id.toLabel var) origin acc)
                | Linearity.LLetJsPropGetDyn(var, _, _, _) -> (take Js.IR.FrameState.ResultPropGetDyn |> Option.orElseWith takeStructuralEvalOrigin) |> Option.map (fun origin -> addOrigin (Id.toLabel var) origin acc)
                | Linearity.LLetJsArrayGet(var, _, _, _) -> (take Js.IR.FrameState.ResultArrayGet |> Option.orElseWith takeStructuralEvalOrigin) |> Option.map (fun origin -> addOrigin (Id.toLabel var) origin acc)
                | Linearity.LLetJsNewArray(var, _, _) -> (take Js.IR.FrameState.ResultNewArray |> Option.orElseWith takeStructuralEvalOrigin) |> Option.map (fun origin -> addOrigin (Id.toLabel var) origin acc)
                | Linearity.LLetJsNewObject(var, _, _) -> (take Js.IR.FrameState.ResultNewObject |> Option.orElseWith takeStructuralEvalOrigin) |> Option.map (fun origin -> addOrigin (Id.toLabel var) origin acc)
                | Linearity.LLetAwait(var, _, _, _, _) -> pointInfo.CanonicalResume |> Option.map (fun origin -> addOrigin (Id.toLabel var) origin acc)
                | _ -> None)
            seed
            osrLinearProg

    let rec resolveFrameOriginSeen seen = function
        | Js.IR.FrameState.FrameUnknown label when Set.contains label seen -> Js.IR.FrameState.FrameUnknown label
        | Js.IR.FrameState.FrameUnknown label ->
            match Map.tryFind label structuralOrigins with
            | Some origin -> resolveFrameOriginSeen (Set.add label seen) origin
            | None -> Js.IR.FrameState.FrameUnknown label
        | Js.IR.FrameState.FrameProperty(baseOrigin, name) ->
            match resolveFrameOriginSeen seen baseOrigin with
            | Js.IR.FrameState.FrameGlobalThis
            | Js.IR.FrameState.FrameEnvSlot 1 -> Js.IR.FrameState.FrameLocal name
            | resolvedBase -> Js.IR.FrameState.FrameProperty(resolvedBase, name)
        | Js.IR.FrameState.FrameClosure(name, captures) -> Js.IR.FrameState.FrameClosure(name, captures |> List.map (resolveFrameOriginSeen seen))
        | Js.IR.FrameState.FrameBox(name, initial) -> Js.IR.FrameState.FrameBox(name, resolveFrameOriginSeen seen initial)
        | origin -> origin
    let resolveFrameOrigin origin = resolveFrameOriginSeen Set.empty origin

    let rec atomOfFrameOrigin origin =
        let origin = resolveFrameOrigin origin
        match resumeMode, origin with
        | RejectedAwaitResume, Js.IR.FrameState.FrameCompletionKind _ ->
            OsrCaptureConst(int64 (Js.Value.Tagged.mkSmi (Js.IR.FrameState.completionKindCode Js.IR.FrameState.CompletionThrow)))
        | RejectedAwaitResume, Js.IR.FrameState.FrameCompletionValue _ ->
            OsrCaptureResumeValue
        | _, Js.IR.FrameState.FrameCompletionKind kind -> OsrCaptureConst(int64 (Js.Value.Tagged.mkSmi (Js.IR.FrameState.completionKindCode kind)))
        | _, Js.IR.FrameState.FrameCompletionValue valueOrigin -> atomOfFrameOrigin valueOrigin
        | _ ->
            match pointInfo.CanonicalResume with
            | Some resume when resume = origin -> OsrCaptureResumeValue
            | _ ->
                match Map.tryFind origin frameOriginToAtom with
                | Some atom -> atom
                | None ->
                    match origin with
                    | Js.IR.FrameState.FrameConst bits -> OsrCaptureConst bits
                    | Js.IR.FrameState.FrameGlobalThis -> OsrCaptureGlobalThis
                    | Js.IR.FrameState.FrameEnv -> OsrCaptureEnv
                    | Js.IR.FrameState.FrameEnvSlot i -> OsrCaptureEnvSlot i
                    | Js.IR.FrameState.FrameAsyncPromise -> OsrCaptureAsyncPromise
                    | Js.IR.FrameState.FrameClosure(name, _) -> OsrCaptureClosure name
                    | Js.IR.FrameState.FrameBox(name, initial) -> OsrCaptureBox(name, atomOfFrameOrigin initial)
                    | Js.IR.FrameState.FrameProperty(baseOrigin, name) -> OsrCaptureProperty(atomOfFrameOrigin baseOrigin, name)
                    | Js.IR.FrameState.FrameUnknown label -> normalizeCaptureAtom (OsrCaptureUnresolved label)
                    | Js.IR.FrameState.FrameThis -> OsrCaptureThis
                    | Js.IR.FrameState.FrameArg i -> OsrCaptureArg i
                    | Js.IR.FrameState.FrameLocal name ->
                        match Map.tryFind (Js.IR.FrameState.FrameLocal name) frameOriginToAtom with
                        | Some atom -> atom
                        | None -> OsrCaptureProperty(OsrCaptureGlobalThis, name)
                    | Js.IR.FrameState.FrameCapture i -> OsrCaptureCapture i
                    | Js.IR.FrameState.FrameEval i -> OsrCaptureEval i
                    | Js.IR.FrameState.FrameControl i -> OsrCaptureAwaitControl i
                    | Js.IR.FrameState.FrameCompletionKind _
                    | Js.IR.FrameState.FrameCompletionValue _ -> OsrCaptureConst(int64 Js.Value.Tagged.jsUndefined)

    let closureFunctionLabels =
        walkProgramBodyFirst
            (fun acc -> function
                | Linearity.LLetMakeClosure(var, funcName, _, _) -> Some(Map.add (Id.toLabel var) (Id.toLabel funcName) acc)
                | _ -> None)
            Map.empty
            osrLinearProg

    let rec resolveAliasLabel seen label =
        if Set.contains label seen then label
        else
            match Map.tryFind label earlyAliasBindings with
            | Some next -> resolveAliasLabel (Set.add label seen) next
            | None -> label

    let rec captureAtom = function
        | Linearity.LConst bits -> Some(OsrCaptureConst bits)
        | Linearity.LVar id ->
            if Set.contains id linearityEnvParams then Some OsrCaptureEnv
            else
                let label0 = Id.toLabel id
                let label = resolveAliasLabel Set.empty label0
                match Map.tryFind label closureFunctionLabels with
                | Some _ -> Some(OsrCaptureClosure label)
                | None ->
                    match Js.IR.FrameState.tryGet id with
                    | Some (Js.IR.FrameState.FrameUnknown _) when label <> label0 ->
                        match Map.tryFind label structuralOrigins with
                        | Some origin -> Some(atomOfFrameOrigin origin)
                        | None -> Some(normalizeCaptureAtom (OsrCaptureUnresolved label))
                    | Some (Js.IR.FrameState.FrameUnknown _) ->
                        match Map.tryFind label structuralOrigins with
                        | Some origin -> Some(atomOfFrameOrigin origin)
                        | None -> Some(OsrCaptureUnresolved label)
                    | Some origin -> Some(atomOfFrameOrigin origin)
                    | None -> Some(OsrCaptureUnresolved label)

    let selectedCaptureOriginsSeed = selectedCaptureOriginsSeedRaw |> List.map resolveFrameOrigin

    let closurePlans =
        walkProgramBodyFirst
            (fun acc -> function
                | Linearity.LLetMakeClosure(var, funcName, captures, _) ->
                    let atoms = captures |> List.choose captureAtom |> List.map normalizeCaptureAtom
                    Some(Map.add (Id.toLabel var) (Id.toLabel funcName, atoms) acc)
                | _ -> None)
            Map.empty
            osrLinearProg

    let rec originOfCaptureAtom = function
        | OsrCaptureConst bits -> Js.IR.FrameState.FrameConst bits
        | OsrCaptureThis -> Js.IR.FrameState.FrameThis
        | OsrCaptureArg i -> Js.IR.FrameState.FrameArg i
        | OsrCaptureLocal i -> pointInfo.FrameSlots |> List.tryPick (fun s -> match s.Kind with Js.Compile.BaselineJIT3.OsrLocalSlot j when i = j -> Some s.Origin | _ -> None) |> Option.defaultValue (Js.IR.FrameState.FrameLocal(sprintf "local%d" i))
        | OsrCaptureCapture i -> Js.IR.FrameState.FrameCapture i
        | OsrCaptureEval i -> Js.IR.FrameState.FrameEval i
        | OsrCaptureControl i | OsrCaptureAwaitControl i -> Js.IR.FrameState.FrameControl i
        | OsrCaptureGlobalThis -> Js.IR.FrameState.FrameGlobalThis
        | OsrCaptureEnv -> Js.IR.FrameState.FrameEnv
        | OsrCaptureEnvSlot i -> Js.IR.FrameState.FrameEnvSlot i
        | OsrCaptureAsyncPromise -> Js.IR.FrameState.FrameAsyncPromise
        | OsrCapturePending -> pointInfo.CanonicalPending |> Option.defaultValue (Js.IR.FrameState.FrameUnknown "pending")
        | OsrCaptureResumeValue -> pointInfo.CanonicalResume |> Option.defaultValue (Js.IR.FrameState.FrameUnknown "resume")
        | OsrCaptureProperty(baseAtom, name) -> Js.IR.FrameState.FrameProperty(originOfCaptureAtom baseAtom, name)
        | OsrCaptureClosure name -> Js.IR.FrameState.FrameClosure(name, [])
        | OsrCaptureBox(name, initial) -> Js.IR.FrameState.FrameBox(name, originOfCaptureAtom initial)
        | OsrCaptureUnresolved label -> Js.IR.FrameState.FrameUnknown label

    let selectedCaptureOriginsCanonical =
        let selectedClosurePlanAtoms =
            closurePlans
            |> Map.toSeq
            |> Seq.tryPick (fun (_varLabel, (funcLabel, caps)) -> if funcLabel = contLabel then Some caps else None)
            |> Option.defaultValue []
        let selectedValues = selectedCaptureValuesForDescriptor
        let rec merge values origins atoms =
            match values, origins, atoms with
            | [], [], _ -> []
            | value :: valueRest, origin :: originRest, atom :: atomRest ->
                let origin =
                    match value, origin, atom with
                    | Linearity.LVar id, Js.IR.FrameState.FrameUnknown _, _ when Map.containsKey (Id.toLabel id) closurePlans ->
                        Js.IR.FrameState.FrameClosure(Id.toLabel id, [])
                    | _, Js.IR.FrameState.FrameUnknown _, OsrCaptureUnresolved _ -> origin
                    | _, Js.IR.FrameState.FrameUnknown _, _ -> originOfCaptureAtom atom
                    | _ -> resolveFrameOrigin origin
                origin :: merge valueRest originRest atomRest
            | _ :: valueRest, origin :: originRest, [] -> origin :: merge valueRest originRest []
            | [], origin :: originRest, _ -> origin :: merge [] originRest []
            | _ -> []
        merge selectedValues selectedCaptureOriginsSeed selectedClosurePlanAtoms

    let selectedCaptureDescriptors =
        selectedCaptureOriginsCanonical
        |> List.mapi (fun i origin -> { Js.IR.FrameState.Index = i; Js.IR.FrameState.Origin = origin })
    let selectedCaptureAtoms = selectedCaptureDescriptors |> List.map (fun d -> atomOfFrameOrigin d.Origin)

    let originalEnvCaptures =
        let priorOrigins =
            (selectedCaptureValuesForDescriptor, selectedCaptureOriginsCanonical)
            ||> List.fold2 (fun acc value origin ->
                match value with
                | Linearity.LVar id -> Map.add (Id.toLabel id) origin acc
                | Linearity.LConst _ -> acc) Map.empty
        let originOfOriginalEnvCapture index = function
            | Linearity.LConst bits -> Js.IR.FrameState.FrameConst bits
            | Linearity.LVar id ->
                let label = Id.toLabel id
                match Map.tryFind label priorOrigins with
                | Some origin -> resolveFrameOrigin origin
                | None ->
                    match Js.IR.FrameState.tryGet id with
                    | Some origin when origin <> Js.IR.FrameState.FrameUnknown label -> resolveFrameOrigin origin
                    | _ ->
                        match Map.tryFind label structuralOrigins with
                        | Some origin -> resolveFrameOrigin origin
                        | None ->
                            match pointInfo.CanonicalResume with
                            | Some origin -> resolveFrameOrigin origin
                            | None ->
                                match pointInfo.Captures |> List.tryItem index with
                                | Some _ -> Js.IR.FrameState.FrameCapture index
                                | None -> Js.IR.FrameState.FrameUnknown label
        let describeOriginalEnvCaptures captures =
            captures
            |> List.mapi (fun i value -> { Js.IR.FrameState.Index = i; Js.IR.FrameState.Origin = originOfOriginalEnvCapture i value })
        let enclosingFunctionOpt = info.EnclosingFunction
        walkProgramBodyFirst
            (fun acc -> function
                | Linearity.LLetMakeClosure(_, funcName, captures, _) ->
                    match enclosingFunctionOpt with
                    | Some enclosing when Id.name funcName = functionName || funcName = enclosing ->
                        Some(Some(describeOriginalEnvCaptures captures))
                    | _ -> Some acc
                | _ -> Some acc)
            None
            osrLinearProg

    let originalEnvCaptureOrigins = originalEnvCaptures
    let originalEnvCaptures =
        originalEnvCaptureOrigins
        |> Option.map (fun descriptors -> descriptors |> List.sortBy (fun d -> d.Index) |> List.map (fun d -> atomOfFrameOrigin d.Origin))

    let closurePlans =
        closurePlans
        |> Map.map (fun _varLabel (funcLabel, atoms) ->
            if funcLabel = contLabel then (funcLabel, selectedCaptureAtoms) else (funcLabel, atoms))

    let reachableClosurePlanLabels =
        let rec addClosure seen varLabel =
            match Map.tryFind varLabel closurePlans with
            | None -> seen
            | Some(_funcLabel, captures) ->
                if Set.contains varLabel seen then seen else
                let seen = Set.add varLabel seen
                captures |> List.fold (fun s -> function OsrCaptureClosure l -> addClosure s l | _ -> s) seen
        selectedCaptureValuesForDescriptor |> List.fold (fun s -> function Linearity.LVar id -> addClosure s (Id.toLabel id) | Linearity.LConst _ -> s) (Set.singleton contLabel)

    let neededFunctionLabels =
        reachableClosurePlanLabels
        |> Set.fold (fun acc varLabel ->
            match Map.tryFind varLabel closurePlans with
            | Some(funcLabel, _) -> Set.add funcLabel acc
            | None -> acc) (Set.singleton contLabel)

    let closurePlanSummary =
        closurePlans
        |> Map.toSeq
        |> Seq.map (fun (varLabel, (funcLabel, caps)) ->
            sprintf "%s->%s[%s]" varLabel funcLabel (caps |> List.map formatOsrCaptureAtom |> String.concat ","))
        |> String.concat "; "
    let captureOriginSummary =
        (selectedCaptureLabels, selectedCaptureOriginsCanonical)
        ||> List.map2 (fun label origin -> sprintf "%s:%s" label (Js.Compile.JsIRFrameState.formatOrigin origin))
        |> String.concat "; "
    let rec unresolvedLabelsInAtom = function
        | OsrCaptureUnresolved label -> [label]
        | OsrCaptureProperty(baseAtom, _) -> unresolvedLabelsInAtom baseAtom
        | _ -> []
    let reachableClosureUnresolvedCaptures =
        closurePlans
        |> Map.toList
        |> List.filter (fun (varLabel, _) -> Set.contains varLabel reachableClosurePlanLabels)
        |> List.collect (fun (_, (_, atoms)) -> atoms |> List.collect unresolvedLabelsInAtom)
    let originalEnvUnresolvedCaptures =
        originalEnvCaptures |> Option.map (List.collect unresolvedLabelsInAtom) |> Option.defaultValue []
    let unmappableCaptures =
        [ yield! selectedCaptureAtoms |> List.collect unresolvedLabelsInAtom
          yield! reachableClosureUnresolvedCaptures
          yield! originalEnvUnresolvedCaptures ]
        |> List.distinct
    let captureDetails =
        (selectedCaptureValuesForDescriptor, selectedCaptureOriginsCanonical, selectedCaptureAtoms)
        |||> List.map3 (fun value origin atom ->
            let valueText =
                match value with
                | Linearity.LVar id -> Id.toLabel id
                | Linearity.LConst bits -> sprintf "#const:0x%X" (uint64 bits)
            sprintf "%s origin=%s atom=%s" valueText (Js.Compile.JsIRFrameState.formatOrigin origin) (formatOsrCaptureAtom atom))
        |> String.concat "; "

    { SelectedCaptureLabels = selectedCaptureLabels
      SelectedCaptureAtoms = selectedCaptureAtoms
      ClosurePlans = closurePlans
      OriginalEnvCaptureOrigins = originalEnvCaptureOrigins
      OriginalEnvCaptures = originalEnvCaptures
      NeededFunctionLabels = neededFunctionLabels
      UnmappableCaptures = unmappableCaptures
      CaptureDetails = captureDetails
      CaptureOriginSummary = captureOriginSummary
      ClosurePlanSummary = closurePlanSummary }
