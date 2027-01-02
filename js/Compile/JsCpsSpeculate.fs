/// Four Lexical-Γ Speculation Passes on Nested-Label JS CPS (Wave 31C)
///
/// Rewrites JS-semantic CPS nodes into guarded generic CPS ops backed by
/// `TierTransferCore` symmetric deopt continuations:
///   1. `speculateInline`  : monomorphic closure call -> ftIdx guard + β-reduction
///   2. `speculateProps`   : monomorphic IC own-data read -> shape guard + raw W32 load
///   3. `speculateArrays`  : dense small JS array read & .length -> tag/len/bounds/hole guards + raw W32 load
///   4. `speculateNumbers` : lexical-Γ Smi/int32 specialization -> guarded IAdd/ISub/IMul/IAnd/ICmp + CpsIfRawBool
///
/// After these passes run, Wave 31A's `CpsPasses` (`sccpGvnPass`, `licmPass`, `lsrPass`, `sinkPass`)
/// automatically eliminate redundant shape/Smi guards, hoist invariant guards & loads out of loops,
/// eliminate array bounds checks via lexical BCE, and strength-reduce `i * 4` addressing!
module Js.Compile.JsCpsSpeculate

#nowarn "9"

open System
open System.Collections.Generic
open System.Runtime.InteropServices
open Js.IR
open Js.IR.Types
open Js.IR.Ident
open Js.IR.CpsConvert
open Js.IR.SemanticDomains
open Js.IR.TierTransferCore

// ============================================================================
// Per-function deopt feedback & assumption disarming
// ============================================================================

type AssumptionKind =
    | PropShape of icDataAddr: int64
    | NumberSpec of siteTag: int
    | ArrayDense of siteTag: int
    | InlineCallee of ftIdx: int

type FuncDeoptFeedback = {
    FuncId: int
    Disarmed: HashSet<AssumptionKind>
    mutable DeoptCount: int
    mutable MaxDeopts: int
}

let private feedbackLock = obj ()
let private feedbackByFunc = Dictionary<int, FuncDeoptFeedback>()

/// Optional callback invoked on deopt: `(funcId, allowReTier) -> unit`.
/// Wired by `PageTier` to `BaselineV4.invalidateTierSitesForFunc`.
let mutable onDeoptInvalidate : (int -> bool -> unit) option = None

let traceEnabled () : bool =
    Environment.GetEnvironmentVariable "JS_CPS_TIER_TRACE" = "1"

let getFeedback (funcId: int) : FuncDeoptFeedback =
    lock feedbackLock (fun () ->
        match feedbackByFunc.TryGetValue funcId with
        | true, fb -> fb
        | false, _ ->
            let fb =
                { FuncId = funcId
                  Disarmed = HashSet<AssumptionKind>()
                  DeoptCount = 0
                  MaxDeopts = 4 }
            feedbackByFunc.[funcId] <- fb
            fb)

let isDisarmed (funcId: int) (assumption: AssumptionKind) : bool =
    lock feedbackLock (fun () ->
        match feedbackByFunc.TryGetValue funcId with
        | true, fb -> fb.Disarmed.Contains assumption
        | false, _ -> false)

let recordDeopt (funcId: int) (assumption: AssumptionKind) : bool =
    let allowReTier, count, maxDeopts =
        lock feedbackLock (fun () ->
            let fb =
                match feedbackByFunc.TryGetValue funcId with
                | true, existing -> existing
                | false, _ ->
                    let created =
                        { FuncId = funcId
                          Disarmed = HashSet<AssumptionKind>()
                          DeoptCount = 0
                          MaxDeopts = 4 }
                    feedbackByFunc.[funcId] <- created
                    created
            fb.Disarmed.Add assumption |> ignore
            fb.DeoptCount <- fb.DeoptCount + 1
            fb.DeoptCount < fb.MaxDeopts, fb.DeoptCount, fb.MaxDeopts)
    if traceEnabled () then
        eprintfn "[cps-deopt] funcId=%d assumption=%A deoptCount=%d/%d allowReTier=%b" funcId assumption count maxDeopts allowReTier
    match onDeoptInvalidate with
    | Some cb -> cb funcId allowReTier
    | None -> ()
    allowReTier

let clearFeedbackForTesting () : unit =
    lock feedbackLock (fun () -> feedbackByFunc.Clear())

// ============================================================================
// JS GC root scope hook (`Js.Runtime.Roots`)
// ============================================================================

/// Install `TierTransferCore.hostRootScopeHook` so active transfer-packet `Value`/`Ref`
/// slots are traced and updated in place by the JS VM collector.
let installJsRootHook () : unit =
    TierTransferCore.hostRootScopeHook <- Some (fun pktPtr slotKinds body ->
        let rootedIndices = ResizeArray<int>()
        let rootedValues = ResizeArray<int64>()
        for i = 0 to slotKinds.Length - 1 do
            let k = slotKinds.[i]
            if k = ValueKind.Value || k = ValueKind.Ref then
                rootedIndices.Add i
                rootedValues.Add(Marshal.ReadInt64(nativeint (pktPtr + int64 (i * 8))))
        if rootedIndices.Count = 0 then
            body ()
        else
            let start = Js.Runtime.Roots.pushTemporaryRoots (rootedValues.ToArray())
            try
                body ()
            finally
                let updated = Js.Runtime.Roots.readTemporaryRoots start rootedIndices.Count
                Js.Runtime.Roots.popTemporaryRoots start
                for idx = 0 to rootedIndices.Count - 1 do
                    let slotIdx = rootedIndices.[idx]
                    let k = slotKinds.[slotIdx]
                    if k = ValueKind.Value || k = ValueKind.Ref then
                        Marshal.WriteInt64(nativeint (pktPtr + int64 (slotIdx * 8)), updated.[idx]))

// ============================================================================
// Speculation statistics, IR telemetry & lexical Γ bindings
// ============================================================================

type SpecStats = {
    mutable PropsSpecialized: int
    mutable NumbersSpecialized: int
    mutable FloatsSpecialized: int
    mutable ArraysSpecialized: int
    mutable InlinedCalls: int
    mutable SkippedByFeedback: int
    mutable GuardsEmitted: int
    mutable SitesRegistered: int
}

let emptyStats () =
    { PropsSpecialized = 0
      NumbersSpecialized = 0
      FloatsSpecialized = 0
      ArraysSpecialized = 0
      InlinedCalls = 0
      SkippedByFeedback = 0
      GuardsEmitted = 0
      SitesRegistered = 0 }

type CpsNodeCounts = {
    JsOps: int
    IcGets: int
    PropGets: int
    DynPropGets: int
    JsClosureCalls: int
    TaggedIfs: int
    RawIfs: int
    GenericOps: int
    Loads: int
    Guards: int
    LoopGuards: int
    LoopLoads: int
}

let private isSelfRecursiveCont (name: Ident) (contBody: CpsExpr) : bool =
    let st = Stack<CpsExpr>()
    st.Push contBody
    let mutable found = false
    while not found && st.Count > 0 do
        match st.Pop() with
        | CpsAppCont(k, _) when k = name -> found <- true
        | CpsAppFun(_, _, k) | CpsAppFunIndirect(_, _, k)
        | CpsAppJsFun(_, _, k) | CpsAppJsFunIndirect(_, _, k)
        | CpsAppJsClosure(_, _, k) | CpsAppInternalClosure(_, _, k) when k = name -> found <- true
        | CpsLetVal(_, _, b) | CpsLetPrim(_, _, _, b) | CpsLetLoad(_, _, _, _, b)
        | CpsStore(_, _, _, b) | CpsLetAllocBox(_, _, b) | CpsLetLoadBox(_, _, b)
        | CpsStoreBox(_, _, b) | CpsLetMakeClosure(_, _, _, b) | CpsLetEnvGet(_, _, b)
        | CpsLetJsPropGet(_, _, _, b) | CpsJsPropSet(_, _, _, b)
        | CpsLetJsPropGetDyn(_, _, _, b) | CpsJsPropSetDyn(_, _, _, b)
        | CpsLetJsNewArray(_, _, b) | CpsLetFuncAddr(_, _, b) | CpsLetICGet(_, _, _, _, b)
        | CpsPushCatch(_, b) | CpsPopCatch b | CpsGuard(_, _, _, b) -> st.Push b
        | CpsLetCont(_, _, _, cb, b) -> st.Push b; st.Push cb
        | CpsIfRawBool(_, t, f) | CpsIfTaggedBool(_, t, f) -> st.Push f; st.Push t
        | CpsTry(b, cs, ca) ->
            ca |> Option.iter st.Push
            for _, _, h in cs do st.Push h
            st.Push b
        | CpsLetRec(fs, b) ->
            st.Push b
            for f in fs do st.Push f.Body
        | _ -> ()
    found

/// Count JS-semantic vs. generic CPS nodes (including `LoopGuards`/`LoopLoads` inside self-recursive
/// `CpsLetCont` loops) for tests and `JS_CPS_TIER_TRACE=1` telemetry.
let countCpsNodes (prog: CpsProgram) : CpsNodeCounts =
    let mutable jsOps = 0
    let mutable icGets = 0
    let mutable propGets = 0
    let mutable dynPropGets = 0
    let mutable jsClosureCalls = 0
    let mutable taggedIfs = 0
    let mutable rawIfs = 0
    let mutable genericOps = 0
    let mutable loads = 0
    let mutable guards = 0
    let mutable loopGuards = 0
    let mutable loopLoads = 0
    let st = Stack<struct (CpsExpr * int)>()
    for f in prog.Functions do
        st.Push(struct (f.Body, 0))
    while st.Count > 0 do
        let struct (expr, loopDepth) = st.Pop()
        match expr with
        | CpsLetPrim(_, CpsJsOp _, _, b) ->
            jsOps <- jsOps + 1
            st.Push(struct (b, loopDepth))
        | CpsLetPrim(_, CpsOp _, _, b) ->
            genericOps <- genericOps + 1
            st.Push(struct (b, loopDepth))
        | CpsLetPrim(_, _, _, b) ->
            st.Push(struct (b, loopDepth))
        | CpsLetICGet(_, _, _, _, b) ->
            icGets <- icGets + 1
            st.Push(struct (b, loopDepth))
        | CpsLetJsPropGet(_, _, _, b) ->
            propGets <- propGets + 1
            st.Push(struct (b, loopDepth))
        | CpsLetJsPropGetDyn(_, _, _, b) ->
            dynPropGets <- dynPropGets + 1
            st.Push(struct (b, loopDepth))
        | CpsAppJsClosure _ ->
            jsClosureCalls <- jsClosureCalls + 1
        | CpsIfTaggedBool(_, t, f) ->
            taggedIfs <- taggedIfs + 1
            st.Push(struct (f, loopDepth))
            st.Push(struct (t, loopDepth))
        | CpsIfRawBool(_, t, f) ->
            rawIfs <- rawIfs + 1
            st.Push(struct (f, loopDepth))
            st.Push(struct (t, loopDepth))
        | CpsLetLoad(_, _, _, _, b) ->
            loads <- loads + 1
            if loopDepth > 0 then loopLoads <- loopLoads + 1
            st.Push(struct (b, loopDepth))
        | CpsGuard(_, _, _, b) ->
            guards <- guards + 1
            if loopDepth > 0 then loopGuards <- loopGuards + 1
            st.Push(struct (b, loopDepth))
        | CpsLetCont(name, _, OneShot, cb, b) ->
            let cbDepth = if isSelfRecursiveCont name cb then loopDepth + 1 else loopDepth
            st.Push(struct (b, loopDepth))
            st.Push(struct (cb, cbDepth))
        | CpsLetCont(_, _, _, cb, b) ->
            st.Push(struct (b, loopDepth))
            st.Push(struct (cb, loopDepth))
        | CpsLetVal(_, _, b) | CpsStore(_, _, _, b) | CpsLetAllocBox(_, _, b)
        | CpsLetLoadBox(_, _, b) | CpsStoreBox(_, _, b) | CpsLetMakeClosure(_, _, _, b)
        | CpsLetEnvGet(_, _, b) | CpsJsPropSet(_, _, _, b) | CpsJsPropSetDyn(_, _, _, b)
        | CpsLetJsNewArray(_, _, b) | CpsLetFuncAddr(_, _, b)
        | CpsPushCatch(_, b) | CpsPopCatch b ->
            st.Push(struct (b, loopDepth))
        | CpsTry(b, cs, ca) ->
            ca |> Option.iter (fun h -> st.Push(struct (h, loopDepth)))
            for _, _, h in cs do st.Push(struct (h, loopDepth))
            st.Push(struct (b, loopDepth))
        | CpsLetRec(fs, b) ->
            st.Push(struct (b, loopDepth))
            for f in fs do st.Push(struct (f.Body, 0))
        | CpsAppCont _ | CpsAppFun _ | CpsAppFunIndirect _ | CpsAppJsFun _
        | CpsAppJsFunIndirect _ | CpsAppInternalClosure _
        | CpsThrow _ | CpsTransfer _ | CpsHalt _ -> ()
    { JsOps = jsOps
      IcGets = icGets
      PropGets = propGets
      DynPropGets = dynPropGets
      JsClosureCalls = jsClosureCalls
      TaggedIfs = taggedIfs
      RawIfs = rawIfs
      GenericOps = genericOps
      Loads = loads
      Guards = guards
      LoopGuards = loopGuards
      LoopLoads = loopLoads }

type SpecBinding =
    | UnboxedInt32 of rawVar: Ident
    | UnboxedFloat64 of rawVar: Ident
    | UnboxedBool of rawVar: Ident

type private EnclosingCont = {
    Name: Ident
    Params: Ident list
    Kind: LambdaKind
    Body: CpsExpr
}

let mutable private freshSeq = 0
let private freshId (prefix: string) (kind: ValueKind) =
    let n = System.Threading.Interlocked.Increment(&freshSeq)
    Ident.genStated (sprintf "%s_%d" prefix n) kind

let private freshInt p = freshId p ValueKind.Int
let private freshAddr p = freshId p ValueKind.RawAddr

let private rtPrim (name: string) =
    CpsSemanticBuiltin { Domain = RuntimeSemantics; Name = name }

let private jsPrim (name: string) =
    CpsSemanticBuiltin { Domain = JavaScriptSemantics; Name = name }

/// Exact 64-bit sign-extended Smi unbox: `(v << 32) >>s 35`.
/// Works whether `v` was zero-extended from a W32 load or sign-extended in W64.
let private emitSmiUnbox64 (dstRaw: Ident) (v: CpsValue) (rest: CpsExpr) : CpsExpr =
    let shl = freshInt "smi_shl"
    CpsLetPrim(shl, CpsOp(IShl W64), [v; CpsConst 32L],
        CpsLetPrim(dstRaw, CpsOp(IShr W64), [CpsVar shl; CpsConst 35L], rest))

/// Exact 64-bit sign-extension of a 32-bit integer value: `(raw32 << 32) >>s 32`.
let private emitSignExt32To64 (dst64: Ident) (raw32: CpsValue) (rest: CpsExpr) : CpsExpr =
    let shl = freshInt "sx_shl"
    CpsLetPrim(shl, CpsOp(IShl W64), [raw32; CpsConst 32L],
        CpsLetPrim(dst64, CpsOp(IShr W64), [CpsVar shl; CpsConst 32L], rest))

/// Collect continuation names referenced directly or transitively inside `expr`.
let private collectReferencedConts (expr: CpsExpr) : HashSet<Ident> =
    let refs = HashSet<Ident>()
    let st = Stack<CpsExpr>()
    st.Push expr
    while st.Count > 0 do
        match st.Pop() with
        | CpsAppCont(k, _) -> refs.Add k |> ignore
        | CpsAppFun(_, _, k) | CpsAppFunIndirect(_, _, k)
        | CpsAppJsFun(_, _, k) | CpsAppJsFunIndirect(_, _, k)
        | CpsAppJsClosure(_, _, k) | CpsAppInternalClosure(_, _, k) -> refs.Add k |> ignore
        | CpsPushCatch(h, b) -> refs.Add h |> ignore; st.Push b
        | CpsLetVal(_, _, b) | CpsLetPrim(_, _, _, b) | CpsLetLoad(_, _, _, _, b)
        | CpsStore(_, _, _, b) | CpsLetAllocBox(_, _, b) | CpsLetLoadBox(_, _, b)
        | CpsStoreBox(_, _, b) | CpsLetMakeClosure(_, _, _, b) | CpsLetEnvGet(_, _, b)
        | CpsLetJsPropGet(_, _, _, b) | CpsJsPropSet(_, _, _, b)
        | CpsLetJsPropGetDyn(_, _, _, b) | CpsJsPropSetDyn(_, _, _, b)
        | CpsLetJsNewArray(_, _, b) | CpsLetFuncAddr(_, _, b) | CpsLetICGet(_, _, _, _, b)
        | CpsPopCatch b | CpsGuard(_, _, _, b) -> st.Push b
        | CpsLetCont(_, _, _, cb, b) -> st.Push b; st.Push cb
        | CpsIfRawBool(_, t, f) | CpsIfTaggedBool(_, t, f) -> st.Push f; st.Push t
        | CpsTry(b, cs, ca) ->
            ca |> Option.iter st.Push
            for _, _, h in cs do st.Push h
            st.Push b
        | CpsLetRec(fs, b) ->
            st.Push b
            for f in fs do st.Push f.Body
        | CpsThrow _ | CpsTransfer _ | CpsHalt _ -> ()
    refs

/// Wrap `origNode` inside any active `CpsPushCatch` handlers and then the minimal
/// transitively-referenced set of enclosing unspecialized `OneShot` `CpsLetCont`s so
/// backedges, join targets, and try/catch handlers remain intact inside the deopt residual.
let private wrapWithEnclosingConts (enclosing: EnclosingCont list) (catches: Ident list) (origNode: CpsExpr) : CpsExpr =
    // PushCatch handlers are stored innermost-first: wrap innermost first so runtime stack order matches!
    let mutable acc = origNode
    for h in catches do
        acc <- CpsPushCatch(h, acc)
    let needed = collectReferencedConts acc
    let selected = ResizeArray<EnclosingCont>()
    for ec in enclosing do
        if needed.Contains ec.Name then
            selected.Add ec
            for r in collectReferencedConts ec.Body do
                needed.Add r |> ignore
    for i = 0 to selected.Count - 1 do
        let ec = selected.[i]
        acc <- CpsLetCont(ec.Name, ec.Params, ec.Kind, ec.Body, acc)
    acc

/// Register a lazy Γ = ∅ deopt residual site and return `(siteId, liveArgs)`.
let private registerDeoptSite
    (funcId: int)
    (assumption: AssumptionKind)
    (enclosing: EnclosingCont list)
    (catches: Ident list)
    (gamma: Map<Ident, SpecBinding>)
    (origNode: CpsExpr)
    (stats: SpecStats)
    : int * CpsValue list =
    let residualExpr = wrapWithEnclosingConts enclosing catches origNode
    let fv = TierTransferCore.freeVarsCps residualExpr
    let liveArgs = ResizeArray<CpsValue>(fv.Length)
    let packetSlots = ResizeArray<PacketSlot>(fv.Length)
    let unpackSlots = ResizeArray<Ident * ValueKind>(fv.Length)
    for v in fv do
        unpackSlots.Add(v, ValueKind.Value)
        match Map.tryFind v gamma with
        | Some (UnboxedInt32 rawVar) ->
            liveArgs.Add(CpsVar rawVar)
            packetSlots.Add { Name = v; SourceKind = ValueKind.Int; TargetKind = ValueKind.Value; BoxMode = BoxJsInt }
        | Some (UnboxedFloat64 rawVar) ->
            liveArgs.Add(CpsVar rawVar)
            packetSlots.Add { Name = v; SourceKind = ValueKind.Int; TargetKind = ValueKind.Value; BoxMode = BoxFloat64 }
        | Some (UnboxedBool rawVar) ->
            liveArgs.Add(CpsVar rawVar)
            packetSlots.Add { Name = v; SourceKind = ValueKind.Int; TargetKind = ValueKind.Value; BoxMode = BoxBool }
        | None ->
            liveArgs.Add(CpsVar v)
            packetSlots.Add { Name = v; SourceKind = ValueKind.Value; TargetKind = ValueKind.Value; BoxMode = KeepRaw }
    let siteId = allocSiteId ()
    let site : TransferSite =
        { SiteId = siteId
          Direction = DeoptDown
          Slots = packetSlots.ToArray()
          ResidualBuilder = fun () ->
            makeResidualFunDef siteId ValueKind.Value (List.ofSeq unpackSlots) residualExpr
          OnTransfer = Some (fun _ _ -> ignore (recordDeopt funcId assumption))
          AdaptPacket = None
          CompileResidual = None
          FallbackSiteId = None
          CompiledAddr = 0L
          HitCount = 0L }
    registerSite site |> ignore
    stats.SitesRegistered <- stats.SitesRegistered + 1
    siteId, List.ofSeq liveArgs

let private tryReadMonomorphicOwnDataIC (icDataAddr: int64) : (uint32 * int) option =
    if icDataAddr = 0L then None
    else
        let p = nativeint icDataAddr
        let entryCount = Marshal.ReadInt32(p + 0n)
        let state = Marshal.ReadInt32(p + 4n)
        let shapeId = uint32 (Marshal.ReadInt32(p + 8n))
        let byteOffset = Marshal.ReadInt32(p + 16n)
        let protoOffset = Marshal.ReadInt32(p + 20n)
        if entryCount = 1 && state = 1 && protoOffset = 0 && shapeId <> 0xDEADBEEFu && byteOffset >= 4 then
            Some (shapeId, byteOffset)
        else
            None

// ============================================================================
// Stack-safe tree rewriter carrying enclosing OneShot conts, catches, and Γ
// ============================================================================

type private SpecWork =
    | SpecVisit of expr: CpsExpr * enc: EnclosingCont list * catches: Ident list * gamma: Map<Ident, SpecBinding> * first: int
    | SpecFinish of head: CpsExpr * first: int
    | SpecWrap of wrap: (CpsExpr -> CpsExpr) * first: int

let private finishNode (head: CpsExpr) (results: ResizeArray<CpsExpr>) (first: int) : CpsExpr =
    let mutable c = first
    let next () = let v = results.[c] in c <- c + 1; v
    match head with
    | CpsLetVal(v, value, _) -> CpsLetVal(v, value, next ())
    | CpsLetPrim(v, prim, args, _) -> CpsLetPrim(v, prim, args, next ())
    | CpsLetLoad(v, w, k, ptr, _) -> CpsLetLoad(v, w, k, ptr, next ())
    | CpsStore(w, ptr, value, _) -> CpsStore(w, ptr, value, next ())
    | CpsLetAllocBox(v, init, _) -> CpsLetAllocBox(v, init, next ())
    | CpsLetLoadBox(v, bx, _) -> CpsLetLoadBox(v, bx, next ())
    | CpsStoreBox(bx, value, _) -> CpsStoreBox(bx, value, next ())
    | CpsLetMakeClosure(v, fn, caps, _) -> CpsLetMakeClosure(v, fn, caps, next ())
    | CpsLetEnvGet(v, slot, _) -> CpsLetEnvGet(v, slot, next ())
    | CpsLetJsPropGet(v, o, p, _) -> CpsLetJsPropGet(v, o, p, next ())
    | CpsJsPropSet(o, p, value, _) -> CpsJsPropSet(o, p, value, next ())
    | CpsLetJsPropGetDyn(v, o, k, _) -> CpsLetJsPropGetDyn(v, o, k, next ())
    | CpsJsPropSetDyn(o, k, value, _) -> CpsJsPropSetDyn(o, k, value, next ())
    | CpsLetJsNewArray(v, elems, _) -> CpsLetJsNewArray(v, elems, next ())
    | CpsLetFuncAddr(v, fn, _) -> CpsLetFuncAddr(v, fn, next ())
    | CpsLetICGet(v, o, ph, addr, _) -> CpsLetICGet(v, o, ph, addr, next ())
    | CpsPushCatch(h, _) -> CpsPushCatch(h, next ())
    | CpsPopCatch _ -> CpsPopCatch(next ())
    | CpsGuard(cd, sid, la, _) -> CpsGuard(cd, sid, la, next ())
    | CpsLetCont(nm, ps, k, _, _) -> let cb = next () in let b = next () in CpsLetCont(nm, ps, k, cb, b)
    | CpsIfTaggedBool(cd, _, _) -> let t = next () in let f = next () in CpsIfTaggedBool(cd, t, f)
    | CpsIfRawBool(cd, _, _) -> let t = next () in let f = next () in CpsIfRawBool(cd, t, f)
    | CpsTry(_, cs, ca) ->
        let b = next ()
        let cs' = cs |> List.map (fun (t, ps, _) -> t, ps, next ())
        let ca' = ca |> Option.map (fun _ -> next ())
        CpsTry(b, cs', ca')
    | CpsLetRec(fs, _) ->
        let fs' = fs |> List.map (fun f -> { f with Body = next () })
        let b = next ()
        CpsLetRec(fs', b)
    | other -> other

let private pushDefaultChildren (work: Stack<SpecWork>) (results: ResizeArray<CpsExpr>) (orig: CpsExpr) (enc: EnclosingCont list) (catches: Ident list) (gamma: Map<Ident, SpecBinding>) (f0: int) =
    match orig with
    | CpsPushCatch(h, b) ->
        work.Push(SpecFinish(orig, f0))
        work.Push(SpecVisit(b, enc, h :: catches, gamma, f0))
    | CpsPopCatch b ->
        let catches' = match catches with _ :: t -> t | [] -> []
        work.Push(SpecFinish(orig, f0))
        work.Push(SpecVisit(b, enc, catches', gamma, f0))
    | CpsLetVal(_, _, b) | CpsLetPrim(_, _, _, b) | CpsLetLoad(_, _, _, _, b)
    | CpsStore(_, _, _, b) | CpsLetAllocBox(_, _, b) | CpsLetLoadBox(_, _, b)
    | CpsStoreBox(_, _, b) | CpsLetMakeClosure(_, _, _, b) | CpsLetEnvGet(_, _, b)
    | CpsLetJsPropGet(_, _, _, b) | CpsJsPropSet(_, _, _, b)
    | CpsLetJsPropGetDyn(_, _, _, b) | CpsJsPropSetDyn(_, _, _, b)
    | CpsLetJsNewArray(_, _, b) | CpsLetFuncAddr(_, _, b) | CpsLetICGet(_, _, _, _, b)
    | CpsGuard(_, _, _, b) ->
        work.Push(SpecFinish(orig, f0))
        work.Push(SpecVisit(b, enc, catches, gamma, f0))
    | CpsLetCont(nm, ps, k, cb, b) ->
        let enc' =
            match k with
            | OneShot -> { Name = nm; Params = ps; Kind = k; Body = cb } :: enc
            | Escaping -> enc
        work.Push(SpecFinish(orig, f0))
        work.Push(SpecVisit(b, enc', catches, gamma, f0))
        work.Push(SpecVisit(cb, enc', catches, gamma, f0))
    | CpsIfTaggedBool(_, t, f) | CpsIfRawBool(_, t, f) ->
        work.Push(SpecFinish(orig, f0))
        work.Push(SpecVisit(f, enc, catches, gamma, f0))
        work.Push(SpecVisit(t, enc, catches, gamma, f0))
    | CpsTry(b, cs, ca) ->
        work.Push(SpecFinish(orig, f0))
        ca |> Option.iter (fun h -> work.Push(SpecVisit(h, enc, catches, gamma, f0)))
        for _, _, h in List.rev cs do work.Push(SpecVisit(h, enc, catches, gamma, f0))
        work.Push(SpecVisit(b, enc, catches, gamma, f0))
    | CpsLetRec(fs, b) ->
        work.Push(SpecFinish(orig, f0))
        work.Push(SpecVisit(b, enc, catches, gamma, f0))
        for f in List.rev fs do work.Push(SpecVisit(f.Body, [], [], Map.empty, f0))
    | _ ->
        results.Add orig

let private runStackSafeRewrite
    (visit: CpsExpr -> EnclosingCont list -> Ident list -> Map<Ident, SpecBinding> -> Stack<SpecWork> -> ResizeArray<CpsExpr> -> int -> bool)
    (root: CpsExpr)
    : CpsExpr =
    let work = Stack<SpecWork>()
    let results = ResizeArray<CpsExpr>()
    let truncate n = if results.Count > n then results.RemoveRange(n, results.Count - n)
    work.Push(SpecVisit(root, [], [], Map.empty, 0))
    while work.Count > 0 do
        match work.Pop() with
        | SpecVisit(orig, enc, catches, gamma, _) ->
            let f0 = results.Count
            if not (visit orig enc catches gamma work results f0) then
                pushDefaultChildren work results orig enc catches gamma f0
        | SpecFinish(head, first) ->
            let rebuilt = finishNode head results first
            truncate first
            results.Add rebuilt
        | SpecWrap(wrap, first) ->
            let inner = results.[first]
            truncate first
            results.Add (wrap inner)
    results.[0]

// ============================================================================
// Pass 1: SpeculateInline (β-reduction of monomorphic closures)
// ============================================================================

/// Rewrite monomorphic `CpsAppJsClosure` calls using `callFeedback` into a
/// `CpsGuard(ftIdx == expectedFtIdx)` + `TierTransferCore.inlineCalleeBeta`.
let speculateInline
    (funcId: int)
    (callFeedback: Map<Ident, int * Js.Compile.JsIR.FuncDef>)
    (lowerCallee: Js.Compile.JsIR.FuncDef -> Result<CpsFunDef, string>)
    (prog: CpsProgram)
    (stats: SpecStats)
    : CpsProgram =
    if Map.isEmpty callFeedback then prog
    else
        let loweredCache = Dictionary<int, CpsFunDef option>()
        let getCallee (ftIdx: int) (def: Js.Compile.JsIR.FuncDef) =
            match loweredCache.TryGetValue ftIdx with
            | true, v -> v
            | false, _ ->
                let res = match lowerCallee def with Ok fd -> Some fd | Error _ -> None
                loweredCache.[ftIdx] <- res
                res

        let visit orig enc catches gamma (work: Stack<SpecWork>) _results f0 =
            match orig with
            | CpsLetCont(kAfter, [resVar], OneShot, afterBody, CpsAppJsClosure(clo, args, kTarget))
                when kTarget = kAfter && Map.containsKey resVar callFeedback ->
                let ftIdx, calleeDef = Map.find resVar callFeedback
                if isDisarmed funcId (InlineCallee ftIdx) then false
                else
                    match getCallee ftIdx calleeDef with
                    | Some callee when callee.Params.Length = args.Length + 1 ->
                        let siteId, liveArgs =
                            registerDeoptSite funcId (InlineCallee ftIdx) enc catches gamma orig stats
                        let thisArg = List.head args
                        let userArgs = List.tail args
                        let inlined = inlineCalleeBeta callee (thisArg :: clo :: userArgs) kAfter
                        let isNonNull = freshInt "inl_nn"
                        let tagBits = freshInt "inl_tag"
                        let isHeap = freshInt "inl_hp"
                        let heapOk = freshInt "inl_hpok"
                        let hb = freshAddr "inl_hb"
                        let ref32 = freshInt "inl_ref"
                        let cloAbs = freshAddr "inl_abs"
                        let ftPtr = freshAddr "inl_ftptr"
                        let ftSmi = freshInt "inl_ftsmi"
                        let ftRaw = freshInt "inl_ftraw"
                        let ftOk = freshInt "inl_ftok"
                        let guarded =
                            CpsLetPrim(isNonNull, CpsOp(ICmp(W64, Ne)), [clo; CpsConst 0L],
                                CpsLetPrim(tagBits, CpsOp(IAnd W64), [clo; CpsConst Tag.Mask],
                                    CpsLetPrim(isHeap, CpsOp(ICmp(W64, Eq)), [CpsVar tagBits; CpsConst Tag.Heap],
                                        CpsLetPrim(heapOk, CpsOp(IAnd W64), [CpsVar isNonNull; CpsVar isHeap],
                                            CpsGuard(CpsVar heapOk, siteId, liveArgs,
                                                CpsLetPrim(hb, rtPrim "HeapBase", [],
                                                    CpsLetPrim(ref32, CpsOp(IAnd W64), [clo; CpsConst 0xFFFFFFFFL],
                                                        CpsLetPrim(cloAbs, CpsOp(IAdd W64), [CpsVar hb; CpsVar ref32],
                                                            CpsLetPrim(ftPtr, CpsOp(IAdd W64), [CpsVar cloAbs; CpsConst 4L],
                                                                CpsLetLoad(ftSmi, W32, LoadKind.stated ValueKind.Int, CpsVar ftPtr,
                                                                    CpsLetPrim(ftRaw, CpsOp(IShr W32), [CpsVar ftSmi; CpsConst 3L],
                                                                        CpsLetPrim(ftOk, CpsOp(ICmp(W32, Eq)), [CpsVar ftRaw; CpsConst (int64 ftIdx)],
                                                                            CpsGuard(CpsVar ftOk, siteId, liveArgs, inlined)))))))))))))
                        stats.InlinedCalls <- stats.InlinedCalls + 1
                        stats.GuardsEmitted <- stats.GuardsEmitted + 2
                        let enc' = { Name = kAfter; Params = [resVar]; Kind = OneShot; Body = afterBody } :: enc
                        work.Push(SpecFinish(CpsLetCont(kAfter, [resVar], OneShot, afterBody, guarded), f0))
                        work.Push(SpecVisit(guarded, enc', catches, gamma, f0))
                        work.Push(SpecVisit(afterBody, enc', catches, gamma, f0))
                        true
                    | _ -> false
            | _ -> false

        { prog with Functions = prog.Functions |> List.map (fun f -> { f with Body = runStackSafeRewrite visit f.Body }) }

// ============================================================================
// Pass 2: SpeculateProps (monomorphic own-data IC -> shape guard + W32 load)
// ============================================================================

/// Rewrite monomorphic own-data `CpsLetICGet` nodes into `CpsGuard(shape == S)` + raw `CpsLetLoad`.
let speculateProps (funcId: int) (prog: CpsProgram) (stats: SpecStats) : CpsProgram =
    let visit orig enc catches gamma (work: Stack<SpecWork>) _results f0 =
        match orig with
        | CpsLetICGet(dst, obj, _propHash, icDataAddr, rest) ->
            if isDisarmed funcId (PropShape icDataAddr) then false
            else
                match tryReadMonomorphicOwnDataIC icDataAddr with
                | None -> false
                | Some (shapeId, byteOffset) ->
                    let siteId, liveArgs =
                        registerDeoptSite funcId (PropShape icDataAddr) enc catches gamma orig stats
                    let isNonNull = freshInt "p_nn"
                    let tagBits = freshInt "p_tag"
                    let isHeap = freshInt "p_hp"
                    let heapOk = freshInt "p_hpok"
                    let hb = freshAddr "p_hb"
                    let ref32 = freshInt "p_ref"
                    let absObj = freshAddr "p_abs"
                    let objTag = freshInt "p_otag"
                    let isObj = freshInt "p_isobj"
                    let shapePtr = freshAddr "p_sptr"
                    let shapeVal = freshInt "p_shp"
                    let shapeOk = freshInt "p_shpok"
                    let slotsPtr = freshAddr "p_slptr"
                    let slotsRef = freshInt "p_slref"
                    let slotsAbs = freshAddr "p_slabs"
                    let valPtr = freshAddr "p_vptr"
                    let notHole = freshInt "p_nh"
                    stats.PropsSpecialized <- stats.PropsSpecialized + 1
                    stats.GuardsEmitted <- stats.GuardsEmitted + 4
                    let wrap innerRest =
                        CpsLetPrim(isNonNull, CpsOp(ICmp(W64, Ne)), [obj; CpsConst 0L],
                            CpsLetPrim(tagBits, CpsOp(IAnd W64), [obj; CpsConst Tag.Mask],
                                CpsLetPrim(isHeap, CpsOp(ICmp(W64, Eq)), [CpsVar tagBits; CpsConst Tag.Heap],
                                    CpsLetPrim(heapOk, CpsOp(IAnd W64), [CpsVar isNonNull; CpsVar isHeap],
                                        CpsGuard(CpsVar heapOk, siteId, liveArgs,
                                            CpsLetPrim(hb, rtPrim "HeapBase", [],
                                                CpsLetPrim(ref32, CpsOp(IAnd W64), [obj; CpsConst 0xFFFFFFFFL],
                                                    CpsLetPrim(absObj, CpsOp(IAdd W64), [CpsVar hb; CpsVar ref32],
                                                        CpsLetLoad(objTag, W8, LoadKind.stated ValueKind.Int, CpsVar absObj,
                                                            CpsLetPrim(isObj, CpsOp(ICmp(W64, Eq)), [CpsVar objTag; CpsConst HeapTag.Object],
                                                                CpsGuard(CpsVar isObj, siteId, liveArgs,
                                                                    CpsLetPrim(shapePtr, CpsOp(IAdd W64), [CpsVar absObj; CpsConst 4L],
                                                                        CpsLetLoad(shapeVal, W32, LoadKind.stated ValueKind.Int, CpsVar shapePtr,
                                                                            CpsLetPrim(shapeOk, CpsOp(ICmp(W32, Eq)), [CpsVar shapeVal; CpsConst (int64 shapeId)],
                                                                                CpsGuard(CpsVar shapeOk, siteId, liveArgs,
                                                                                    CpsLetPrim(slotsPtr, CpsOp(IAdd W64), [CpsVar absObj; CpsConst 8L],
                                                                                        CpsLetLoad(slotsRef, W32, LoadKind.stated ValueKind.Int, CpsVar slotsPtr,
                                                                                            CpsLetPrim(slotsAbs, CpsOp(IAdd W64), [CpsVar hb; CpsVar slotsRef],
                                                                                                CpsLetPrim(valPtr, CpsOp(IAdd W64), [CpsVar slotsAbs; CpsConst (int64 (byteOffset - 4))],
                                                                                                    CpsLetLoad(dst, W32, LoadKind.stated ValueKind.Value, CpsVar valPtr,
                                                                                                        CpsLetPrim(notHole, CpsOp(ICmp(W32, Ne)), [CpsVar dst; CpsConst 7L],
                                                                                                            CpsGuard(CpsVar notHole, siteId, liveArgs, innerRest))))))))))))))))))))))
                    work.Push(SpecWrap(wrap, f0))
                    work.Push(SpecVisit(rest, enc, catches, gamma, f0))
                    true
        | _ -> false

    { prog with Functions = prog.Functions |> List.map (fun f -> { f with Body = runStackSafeRewrite visit f.Body }) }

// ============================================================================
// Pass 3: SpeculateArrays (dense small JS array read & .length -> guards + W32 load)
// ============================================================================

let private collectArrayCandidates (body: CpsExpr) : HashSet<Ident> =
    let cands = HashSet<Ident>()
    let st = Stack<CpsExpr>()
    st.Push body
    while st.Count > 0 do
        match st.Pop() with
        | CpsLetJsPropGetDyn(_, CpsVar arr, _, b) ->
            cands.Add arr |> ignore
            st.Push b
        | CpsLetVal(_, _, b) | CpsLetPrim(_, _, _, b) | CpsLetLoad(_, _, _, _, b)
        | CpsStore(_, _, _, b) | CpsLetAllocBox(_, _, b) | CpsLetLoadBox(_, _, b)
        | CpsStoreBox(_, _, b) | CpsLetMakeClosure(_, _, _, b) | CpsLetEnvGet(_, _, b)
        | CpsLetJsPropGet(_, _, _, b) | CpsJsPropSet(_, _, _, b)
        | CpsLetJsPropGetDyn(_, _, _, b) | CpsJsPropSetDyn(_, _, _, b)
        | CpsLetJsNewArray(_, _, b) | CpsLetFuncAddr(_, _, b) | CpsLetICGet(_, _, _, _, b)
        | CpsPushCatch(_, b) | CpsPopCatch b | CpsGuard(_, _, _, b) -> st.Push b
        | CpsLetCont(_, _, _, cb, b) -> st.Push b; st.Push cb
        | CpsIfRawBool(_, t, f) | CpsIfTaggedBool(_, t, f) -> st.Push f; st.Push t
        | CpsTry(b, cs, ca) ->
            ca |> Option.iter st.Push
            for _, _, h in cs do st.Push h
            st.Push b
        | CpsLetRec(fs, b) ->
            st.Push b
            for f in fs do st.Push f.Body
        | _ -> ()
    cands

let private lengthPropHash = lazy (Js.Runtime.Builtins.hashPropertyName "length")

/// Rewrite `CpsLetJsPropGetDyn` and dense-array `.length` reads into guarded dense-array
/// header/length/bounds checks + raw `CpsLetLoad` (enabling `CpsPasses` LICM hoisting,
/// GVN of `hdr`/`smallLen`, lexical BCE, and LSR on `i * 4`).
/// Consults BaselineV4 `arrayFeedback` to skip sites that already observed non-dense/holey arrays.
let speculateArraysWithFeedback (funcId: int) (arrayFeedback: Map<Ident, int64>) (prog: CpsProgram) (stats: SpecStats) : CpsProgram =
    let mutable siteCounter = 0

    let shouldSkipByArrayFeedback (dst: Ident) =
        match Map.tryFind dst arrayFeedback with
        | Some addr when addr <> 0L ->
            let mask = Marshal.ReadByte(nativeint addr)
            (mask &&& (Js.Compile.JsIRToHL.Feedback.ArrBitNonDense ||| Js.Compile.JsIRToHL.Feedback.ArrBitHoleOrUndef)) <> 0uy
        | _ -> false

    let emitDenseHeaderGuards (arr: CpsValue) (siteId: int) (liveArgs: CpsValue list) (k: Ident -> Ident -> CpsExpr) : CpsExpr =
        let isNonNull = freshInt "a_nn"
        let tagBits = freshInt "a_tag"
        let isHeap = freshInt "a_hp"
        let heapOk = freshInt "a_hpok"
        let hb = freshAddr "a_hb"
        let ref32 = freshInt "a_ref"
        let absArr = freshAddr "a_abs"
        let hdr = freshInt "a_hdr"
        let arrTag = freshInt "a_atag"
        let isArr = freshInt "a_isarr"
        let smallLenSh = freshInt "a_slsh"
        let smallLen = freshInt "a_len"
        let notLarge = freshInt "a_nlg"
        CpsLetPrim(isNonNull, CpsOp(ICmp(W64, Ne)), [arr; CpsConst 0L],
            CpsLetPrim(tagBits, CpsOp(IAnd W64), [arr; CpsConst Tag.Mask],
                CpsLetPrim(isHeap, CpsOp(ICmp(W64, Eq)), [CpsVar tagBits; CpsConst Tag.Heap],
                    CpsLetPrim(heapOk, CpsOp(IAnd W64), [CpsVar isNonNull; CpsVar isHeap],
                        CpsGuard(CpsVar heapOk, siteId, liveArgs,
                            CpsLetPrim(hb, rtPrim "HeapBase", [],
                                CpsLetPrim(ref32, CpsOp(IAnd W64), [arr; CpsConst 0xFFFFFFFFL],
                                    CpsLetPrim(absArr, CpsOp(IAdd W64), [CpsVar hb; CpsVar ref32],
                                        CpsLetLoad(hdr, W32, LoadKind.stated ValueKind.Int, CpsVar absArr,
                                            CpsLetPrim(arrTag, CpsOp(IAnd W32), [CpsVar hdr; CpsConst 0xFFL],
                                                CpsLetPrim(isArr, CpsOp(ICmp(W32, Eq)), [CpsVar arrTag; CpsConst HeapTag.Array],
                                                    CpsGuard(CpsVar isArr, siteId, liveArgs,
                                                        CpsLetPrim(smallLenSh, CpsOp(IShrU W32), [CpsVar hdr; CpsConst 16L],
                                                            CpsLetPrim(smallLen, CpsOp(IAnd W32), [CpsVar smallLenSh; CpsConst 0xFFFFL],
                                                                CpsLetPrim(notLarge, CpsOp(ICmp(W32, Ne)), [CpsVar smallLen; CpsConst 0xFFFFL],
                                                                    CpsGuard(CpsVar notLarge, siteId, liveArgs,
                                                                        k absArr smallLen))))))))))))))))

    let rewriteBody (body: CpsExpr) =
        let arrayCandidates = collectArrayCandidates body
        let visit orig enc catches gamma (work: Stack<SpecWork>) _results f0 =
            match orig with
            | CpsLetJsPropGetDyn(dst, arr, idx, rest) ->
                siteCounter <- siteCounter + 1
                let tag = siteCounter
                if shouldSkipByArrayFeedback dst then
                    stats.SkippedByFeedback <- stats.SkippedByFeedback + 1
                    false
                elif isDisarmed funcId (ArrayDense tag) then false
                else
                    let siteId, liveArgs =
                        registerDeoptSite funcId (ArrayDense tag) enc catches gamma orig stats
                    let idxMask = freshInt "a_imsk"
                    let idxIsSmi = freshInt "a_ismi"
                    let idxRaw = freshInt "a_iraw"
                    let inBounds = freshInt "a_bnd"
                    let byteOff = freshInt "a_boff"
                    let dataPtr = freshAddr "a_dptr"
                    let elemPtr = freshAddr "a_eptr"
                    let notHole = freshInt "a_nh"
                    stats.ArraysSpecialized <- stats.ArraysSpecialized + 1
                    stats.GuardsEmitted <- stats.GuardsEmitted + 6
                    let wrap innerRest =
                        emitDenseHeaderGuards arr siteId liveArgs (fun absArr smallLen ->
                            CpsLetPrim(idxMask, CpsOp(IAnd W64), [idx; CpsConst Tag.Mask],
                                CpsLetPrim(idxIsSmi, CpsOp(ICmp(W64, Eq)), [CpsVar idxMask; CpsConst Tag.Smi],
                                    CpsGuard(CpsVar idxIsSmi, siteId, liveArgs,
                                        emitSmiUnbox64 idxRaw idx (
                                            CpsLetPrim(inBounds, CpsOp(ICmpU(W64, Lt)), [CpsVar idxRaw; CpsVar smallLen],
                                                CpsGuard(CpsVar inBounds, siteId, liveArgs,
                                                    CpsLetPrim(dataPtr, CpsOp(IAdd W64), [CpsVar absArr; CpsConst 8L],
                                                        CpsLetPrim(byteOff, CpsOp(IShl W64), [CpsVar idxRaw; CpsConst 2L],
                                                            CpsLetPrim(elemPtr, CpsOp(IAdd W64), [CpsVar dataPtr; CpsVar byteOff],
                                                                CpsLetLoad(dst, W32, LoadKind.stated ValueKind.Value, CpsVar elemPtr,
                                                                    CpsLetPrim(notHole, CpsOp(ICmp(W32, Ne)), [CpsVar dst; CpsConst 7L],
                                                                        CpsGuard(CpsVar notHole, siteId, liveArgs, innerRest)))))))))))))
                    work.Push(SpecWrap(wrap, f0))
                    work.Push(SpecVisit(rest, enc, catches, gamma, f0))
                    true
            | CpsLetJsPropGet(dst, CpsVar arr, "length", rest) when arrayCandidates.Contains arr ->
                siteCounter <- siteCounter + 1
                let tag = siteCounter
                if isDisarmed funcId (ArrayDense tag) then false
                else
                    let siteId, liveArgs =
                        registerDeoptSite funcId (ArrayDense tag) enc catches gamma orig stats
                    let shl = freshInt "a_lshl"
                    stats.ArraysSpecialized <- stats.ArraysSpecialized + 1
                    stats.GuardsEmitted <- stats.GuardsEmitted + 3
                    let wrap innerRest =
                        emitDenseHeaderGuards (CpsVar arr) siteId liveArgs (fun _absArr smallLen ->
                            CpsLetPrim(shl, CpsOp(IShl W32), [CpsVar smallLen; CpsConst 3L],
                                CpsLetPrim(dst, CpsOp(IOr W32), [CpsVar shl; CpsConst Tag.Smi],
                                    innerRest)))
                    work.Push(SpecWrap(wrap, f0))
                    work.Push(SpecVisit(rest, enc, catches, gamma, f0))
                    true
            | CpsLetICGet(dst, CpsVar arr, propHash, _icAddr, rest)
                when arrayCandidates.Contains arr && propHash = lengthPropHash.Value ->
                siteCounter <- siteCounter + 1
                let tag = siteCounter
                if isDisarmed funcId (ArrayDense tag) then false
                else
                    let siteId, liveArgs =
                        registerDeoptSite funcId (ArrayDense tag) enc catches gamma orig stats
                    let shl = freshInt "a_lshl"
                    stats.ArraysSpecialized <- stats.ArraysSpecialized + 1
                    stats.GuardsEmitted <- stats.GuardsEmitted + 3
                    let wrap innerRest =
                        emitDenseHeaderGuards (CpsVar arr) siteId liveArgs (fun _absArr smallLen ->
                            CpsLetPrim(shl, CpsOp(IShl W32), [CpsVar smallLen; CpsConst 3L],
                                CpsLetPrim(dst, CpsOp(IOr W32), [CpsVar shl; CpsConst Tag.Smi],
                                    innerRest)))
                    work.Push(SpecWrap(wrap, f0))
                    work.Push(SpecVisit(rest, enc, catches, gamma, f0))
                    true
            | _ -> false
        runStackSafeRewrite visit body

    { prog with Functions = prog.Functions |> List.map (fun f -> { f with Body = rewriteBody f.Body }) }

let speculateArrays (funcId: int) (prog: CpsProgram) (stats: SpecStats) : CpsProgram =
    speculateArraysWithFeedback funcId Map.empty prog stats

// ============================================================================
// Pass 4: SpeculateNumbers (Smi/int32 & Float64 specialization with lexical Γ)
// ============================================================================

let private tryDecodeSmiConst (v: CpsValue) : int64 option =
    match v with
    | CpsConst c when (c &&& Tag.Mask) = Tag.Smi && (c = int64 (int32 c) || c = int64 (uint32 c)) ->
        Some (int64 (int32 c >>> 3))
    | _ -> None

let private tryReadTypeMask (typeFeedback: Map<Ident, int64>) (dst: Ident) : byte =
    match Map.tryFind dst typeFeedback with
    | Some addr when addr <> 0L -> Marshal.ReadByte(nativeint addr)
    | _ -> 0uy

let private isNumberSpecPrim (prim: CpsPrim) : bool =
    match prim with
    | CpsJsOp (JsAdd | JsSub | JsMul | JsDiv | JsLt | JsLe | JsGt | JsGe | JsStrictEq | JsStrictNe | JsEq | JsNe) -> true
    | CpsSemanticBuiltin { Domain = JavaScriptSemantics; Name = ("js_bitand" | "js_bitor" | "js_bitxor" | "js_shl" | "js_shr") } -> true
    | _ -> false

/// Box a raw 64-bit IEEE-754 float value into a 16-byte JS HeapNumber via `AllocBytes(16)`.
let private emitBoxFloat64 (dst: Ident) (rawBits: CpsValue) (rest: CpsExpr) : CpsExpr =
    let ptr = freshAddr "fb_ptr"
    let payloadPtr = freshAddr "fb_pay"
    let hdr = int64 (int32 Js.QuoteLang.TypedPtr.HeapHeader.numberHeader)
    let off = int64 Js.QuoteLang.TypedPtr.Offsets.NumberBits
    CpsLetPrim(ptr, rtPrim "AllocBytes", [CpsConst 16L],
        CpsStore(W32, CpsVar ptr, CpsConst hdr,
            CpsLetPrim(payloadPtr, CpsOp(IAdd W64), [CpsVar ptr; CpsConst off],
                CpsStore(W64, CpsVar payloadPtr, rawBits,
                    CpsLetPrim(dst, rtPrim "heap_ref_from_abs_ptr", [CpsVar ptr], rest)))))

/// Guard `v` as a JS number (Smi OR HeapNumber) and deliver its raw 64-bit float bits to `k`.
let private emitGuardToFloat64
    (v: CpsValue)
    (g: Map<Ident, SpecBinding>)
    (siteId: int)
    (liveArgs: CpsValue list)
    (stats: SpecStats)
    (k: CpsValue -> Map<Ident, SpecBinding> -> CpsExpr)
    : CpsExpr =
    match tryDecodeSmiConst v, v with
    | Some n, _ ->
        let rawF = freshInt "f_cst"
        CpsLetPrim(rawF, CpsIntrinsic FloatFromInt, [CpsConst n], k (CpsVar rawF) g)
    | None, CpsVar id ->
        match Map.tryFind id g with
        | Some (UnboxedFloat64 rv) -> k (CpsVar rv) g
        | Some (UnboxedInt32 rv) ->
            let rawF = freshInt "f_fi"
            CpsLetPrim(rawF, CpsIntrinsic FloatFromInt, [CpsVar rv], k (CpsVar rawF) g)
        | _ ->
            let kJoin = freshId "K_fnum" ValueKind.Value
            let fJoined = freshInt "f_val"
            let mask = freshInt "f_msk"
            let isSmi = freshInt "f_ismi"
            let smiRaw = freshInt "f_sraw"
            let smiF = freshInt "f_sf"
            let isNonNull = freshInt "f_nn"
            let isHeap = freshInt "f_hp"
            let heapOk = freshInt "f_hpok"
            let hb = freshAddr "f_hb"
            let ref32 = freshInt "f_ref"
            let absPtr = freshAddr "f_abs"
            let htag = freshInt "f_htag"
            let isNum = freshInt "f_isnum"
            let payPtr = freshAddr "f_pay"
            let hF = freshInt "f_hf"
            let g' = Map.add id (UnboxedFloat64 fJoined) g
            stats.GuardsEmitted <- stats.GuardsEmitted + 2
            CpsLetCont(kJoin, [fJoined], OneShot, k (CpsVar fJoined) g',
                CpsLetPrim(mask, CpsOp(IAnd W64), [v; CpsConst Tag.Mask],
                    CpsLetPrim(isSmi, CpsOp(ICmp(W64, Eq)), [CpsVar mask; CpsConst Tag.Smi],
                        CpsIfRawBool(CpsVar isSmi,
                            emitSmiUnbox64 smiRaw v (
                                CpsLetPrim(smiF, CpsIntrinsic FloatFromInt, [CpsVar smiRaw],
                                    CpsAppCont(kJoin, [CpsVar smiF]))),
                            CpsLetPrim(isNonNull, CpsOp(ICmp(W64, Ne)), [v; CpsConst 0L],
                                CpsLetPrim(isHeap, CpsOp(ICmp(W64, Eq)), [CpsVar mask; CpsConst Tag.Heap],
                                    CpsLetPrim(heapOk, CpsOp(IAnd W64), [CpsVar isNonNull; CpsVar isHeap],
                                        CpsGuard(CpsVar heapOk, siteId, liveArgs,
                                            CpsLetPrim(hb, rtPrim "HeapBase", [],
                                                CpsLetPrim(ref32, CpsOp(IAnd W64), [v; CpsConst 0xFFFFFFFFL],
                                                    CpsLetPrim(absPtr, CpsOp(IAdd W64), [CpsVar hb; CpsVar ref32],
                                                        CpsLetLoad(htag, W8, LoadKind.stated ValueKind.Int, CpsVar absPtr,
                                                            CpsLetPrim(isNum, CpsOp(ICmp(W64, Eq)), [CpsVar htag; CpsConst HeapTag.Number],
                                                                CpsGuard(CpsVar isNum, siteId, liveArgs,
                                                                    CpsLetPrim(payPtr, CpsOp(IAdd W64), [CpsVar absPtr; CpsConst (int64 Js.QuoteLang.TypedPtr.Offsets.NumberBits)],
                                                                        CpsLetLoad(hF, W64, LoadKind.stated ValueKind.Int, CpsVar payPtr,
                                                                            CpsAppCont(kJoin, [CpsVar hF])))))))))))))))))
    | None, _ ->
        let kJoin = freshId "K_fnum" ValueKind.Value
        let fJoined = freshInt "f_val"
        let mask = freshInt "f_msk"
        let isSmi = freshInt "f_ismi"
        let smiRaw = freshInt "f_sraw"
        let smiF = freshInt "f_sf"
        let isNonNull = freshInt "f_nn"
        let isHeap = freshInt "f_hp"
        let heapOk = freshInt "f_hpok"
        let hb = freshAddr "f_hb"
        let ref32 = freshInt "f_ref"
        let absPtr = freshAddr "f_abs"
        let htag = freshInt "f_htag"
        let isNum = freshInt "f_isnum"
        let payPtr = freshAddr "f_pay"
        let hF = freshInt "f_hf"
        stats.GuardsEmitted <- stats.GuardsEmitted + 2
        CpsLetCont(kJoin, [fJoined], OneShot, k (CpsVar fJoined) g,
            CpsLetPrim(mask, CpsOp(IAnd W64), [v; CpsConst Tag.Mask],
                CpsLetPrim(isSmi, CpsOp(ICmp(W64, Eq)), [CpsVar mask; CpsConst Tag.Smi],
                    CpsIfRawBool(CpsVar isSmi,
                        emitSmiUnbox64 smiRaw v (
                            CpsLetPrim(smiF, CpsIntrinsic FloatFromInt, [CpsVar smiRaw],
                                CpsAppCont(kJoin, [CpsVar smiF]))),
                        CpsLetPrim(isNonNull, CpsOp(ICmp(W64, Ne)), [v; CpsConst 0L],
                            CpsLetPrim(isHeap, CpsOp(ICmp(W64, Eq)), [CpsVar mask; CpsConst Tag.Heap],
                                CpsLetPrim(heapOk, CpsOp(IAnd W64), [CpsVar isNonNull; CpsVar isHeap],
                                    CpsGuard(CpsVar heapOk, siteId, liveArgs,
                                        CpsLetPrim(hb, rtPrim "HeapBase", [],
                                            CpsLetPrim(ref32, CpsOp(IAnd W64), [v; CpsConst 0xFFFFFFFFL],
                                                CpsLetPrim(absPtr, CpsOp(IAdd W64), [CpsVar hb; CpsVar ref32],
                                                    CpsLetLoad(htag, W8, LoadKind.stated ValueKind.Int, CpsVar absPtr,
                                                        CpsLetPrim(isNum, CpsOp(ICmp(W64, Eq)), [CpsVar htag; CpsConst HeapTag.Number],
                                                            CpsGuard(CpsVar isNum, siteId, liveArgs,
                                                                CpsLetPrim(payPtr, CpsOp(IAdd W64), [CpsVar absPtr; CpsConst (int64 Js.QuoteLang.TypedPtr.Offsets.NumberBits)],
                                                                    CpsLetLoad(hF, W64, LoadKind.stated ValueKind.Int, CpsVar payPtr,
                                                                        CpsAppCont(kJoin, [CpsVar hF])))))))))))))))))

/// Rewrite `CpsJsOp` arithmetic/comparisons and JS bitwise builtins into Smi-guarded generic
/// `CpsOp` (`IAdd`, `ISub`, `IMul`, `IAnd`, `IOr`, `IXor`, `IShl`, `IShr`, `ICmp`) OR
/// unboxed IEEE-754 `Float64` (`FloatAdd`/`FloatSub`/`FloatMul`/`FloatDiv`) when BaselineV4
/// observed `TypeBitFloat` (or `JsDiv`), skipping sites that observed `String`/`Other`.
let speculateNumbersWithFeedback (funcId: int) (typeFeedback: Map<Ident, int64>) (prog: CpsProgram) (stats: SpecStats) : CpsProgram =
    let mutable siteCounter = 0

    let wrapSmiGuard
        (v: CpsValue)
        (g: Map<Ident, SpecBinding>)
        (siteId: int)
        (liveArgs: CpsValue list)
        (k: CpsValue -> Map<Ident, SpecBinding> -> CpsExpr)
        : CpsExpr =
        match tryDecodeSmiConst v with
        | Some n -> k (CpsConst n) g
        | None ->
            match v with
            | CpsVar id ->
                match Map.tryFind id g with
                | Some (UnboxedInt32 rawVar) ->
                    // Lexical Γ hit: already verified Smi & sign-extended! Zero guard, zero shift.
                    k (CpsVar rawVar) g
                | _ ->
                    let mask = freshInt "n_msk"
                    let ok = freshInt "n_ok"
                    let raw = freshInt "n_raw"
                    let g' = Map.add id (UnboxedInt32 raw) g
                    stats.GuardsEmitted <- stats.GuardsEmitted + 1
                    CpsLetPrim(mask, CpsOp(IAnd W64), [v; CpsConst Tag.Mask],
                        CpsLetPrim(ok, CpsOp(ICmp(W64, Eq)), [CpsVar mask; CpsConst Tag.Smi],
                            CpsGuard(CpsVar ok, siteId, liveArgs,
                                emitSmiUnbox64 raw v (k (CpsVar raw) g'))))
            | _ ->
                let mask = freshInt "n_msk"
                let ok = freshInt "n_ok"
                let raw = freshInt "n_raw"
                stats.GuardsEmitted <- stats.GuardsEmitted + 1
                CpsLetPrim(mask, CpsOp(IAnd W64), [v; CpsConst Tag.Mask],
                    CpsLetPrim(ok, CpsOp(ICmp(W64, Eq)), [CpsVar mask; CpsConst Tag.Smi],
                        CpsGuard(CpsVar ok, siteId, liveArgs,
                            emitSmiUnbox64 raw v (k (CpsVar raw) g))))

    let wrapBoxSmiWithOverflowGuard (dst: Ident) (rawVal: CpsValue) (siteId: int) (liveArgs: CpsValue list) (rest: CpsExpr) : CpsExpr =
        let biased = freshInt "n_bias"
        let fits = freshInt "n_fit"
        let shl = freshInt "n_shl"
        stats.GuardsEmitted <- stats.GuardsEmitted + 1
        CpsLetPrim(biased, CpsOp(ISub W64), [rawVal; CpsConst -268435456L],
            CpsLetPrim(fits, CpsOp(ICmpU(W64, Le)), [CpsVar biased; CpsConst 536870911L],
                CpsGuard(CpsVar fits, siteId, liveArgs,
                    CpsLetPrim(shl, CpsOp(IShl W32), [rawVal; CpsConst 3L],
                        CpsLetPrim(dst, CpsOp(IOr W32), [CpsVar shl; CpsConst Tag.Smi],
                            rest)))))

    let visit orig enc catches gamma (work: Stack<SpecWork>) _results f0 =
        match orig with
        // Rewrite CpsIfTaggedBool(id, t, f) -> CpsIfRawBool(rawCmp, t, f) when Γ proves id is an unboxed bool.
        | CpsIfTaggedBool(CpsVar id, t, f) ->
            match Map.tryFind id gamma with
            | Some (UnboxedBool rawCmp) ->
                work.Push(SpecFinish(CpsIfRawBool(CpsVar rawCmp, t, f), f0))
                work.Push(SpecVisit(f, enc, catches, gamma, f0))
                work.Push(SpecVisit(t, enc, catches, gamma, f0))
                true
            | _ -> false

        // Pattern: `(a + b) | 0` or `(a - b) | 0` -> exact W32 wrapping + sign-ext + Smi range check.
        | CpsLetPrim(tmp, CpsJsOp (JsAdd | JsSub as jop), [a; b],
            CpsLetPrim(dst, CpsSemanticBuiltin { Domain = JavaScriptSemantics; Name = "js_bitor" }, [CpsVar tmp2; CpsConst z], rest))
            when tmp = tmp2 && tryDecodeSmiConst (CpsConst z) = Some 0L ->
            siteCounter <- siteCounter + 1
            let tag = siteCounter
            if isDisarmed funcId (NumberSpec tag) then false
            else
                let siteId, liveArgs = registerDeoptSite funcId (NumberSpec tag) enc catches gamma orig stats
                let raw32 = freshInt "n_w32"
                let raw64 = freshInt "n_w64"
                let op = match jop with JsAdd -> IAdd W32 | _ -> ISub W32
                let aPlan =
                    match tryDecodeSmiConst a, a with
                    | Some n, _ -> Choice1Of3 n
                    | None, CpsVar aid ->
                        match Map.tryFind aid gamma with
                        | Some (UnboxedInt32 rv) -> Choice2Of3 rv
                        | _ -> Choice3Of3 (aid, freshInt "n_msk", freshInt "n_ok", freshInt "n_raw")
                    | None, _ -> Choice3Of3 (freshInt "n_tmp", freshInt "n_msk", freshInt "n_ok", freshInt "n_raw")
                let gammaA =
                    match aPlan, a with
                    | Choice3Of3 (_, _, _, raw), CpsVar aid -> Map.add aid (UnboxedInt32 raw) gamma
                    | _ -> gamma
                let bPlan =
                    match tryDecodeSmiConst b, b with
                    | Some n, _ -> Choice1Of3 n
                    | None, CpsVar bid ->
                        match Map.tryFind bid gammaA with
                        | Some (UnboxedInt32 rv) -> Choice2Of3 rv
                        | _ -> Choice3Of3 (bid, freshInt "n_msk", freshInt "n_ok", freshInt "n_raw")
                    | None, _ -> Choice3Of3 (freshInt "n_tmp", freshInt "n_msk", freshInt "n_ok", freshInt "n_raw")
                let gammaB =
                    match bPlan, b with
                    | Choice3Of3 (_, _, _, raw), CpsVar bid -> Map.add bid (UnboxedInt32 raw) gammaA
                    | _ -> gammaA
                let gammaAfter = Map.add dst (UnboxedInt32 raw64) gammaB
                let applyPlan plan origVal k =
                    match plan with
                    | Choice1Of3 n -> k (CpsConst n)
                    | Choice2Of3 rv -> k (CpsVar rv)
                    | Choice3Of3 (_, msk, ok, raw) ->
                        stats.GuardsEmitted <- stats.GuardsEmitted + 1
                        CpsLetPrim(msk, CpsOp(IAnd W64), [origVal; CpsConst Tag.Mask],
                            CpsLetPrim(ok, CpsOp(ICmp(W64, Eq)), [CpsVar msk; CpsConst Tag.Smi],
                                CpsGuard(CpsVar ok, siteId, liveArgs,
                                    emitSmiUnbox64 raw origVal (k (CpsVar raw)))))
                let wrap innerRest =
                    applyPlan aPlan a (fun ra ->
                        applyPlan bPlan b (fun rb ->
                            CpsLetPrim(raw32, CpsOp op, [ra; rb],
                                emitSignExt32To64 raw64 (CpsVar raw32) (
                                    wrapBoxSmiWithOverflowGuard dst (CpsVar raw64) siteId liveArgs innerRest))))
                stats.NumbersSpecialized <- stats.NumbersSpecialized + 2
                work.Push(SpecWrap(wrap, f0))
                work.Push(SpecVisit(rest, enc, catches, gammaAfter, f0))
                true

        | CpsLetPrim(dst, prim, [a; b], rest) when isNumberSpecPrim prim ->
            siteCounter <- siteCounter + 1
            let tag = siteCounter
            let mask = tryReadTypeMask typeFeedback dst
            let badMask = Js.Compile.JsIRToHL.Feedback.TypeBitString ||| Js.Compile.JsIRToHL.Feedback.TypeBitOther
            let isFloatOp =
                match prim with
                | CpsJsOp JsDiv -> (mask &&& badMask) = 0uy
                | CpsJsOp (JsAdd | JsSub | JsMul) ->
                    (mask &&& Js.Compile.JsIRToHL.Feedback.TypeBitFloat) <> 0uy && (mask &&& badMask) = 0uy
                | _ -> false
            if (mask &&& badMask) <> 0uy then
                stats.SkippedByFeedback <- stats.SkippedByFeedback + 1
                false
            elif isDisarmed funcId (NumberSpec tag) then false
            elif isFloatOp then
                let siteId, liveArgs = registerDeoptSite funcId (NumberSpec tag) enc catches gamma orig stats
                stats.FloatsSpecialized <- stats.FloatsSpecialized + 1
                let fintr =
                    match prim with
                    | CpsJsOp JsAdd -> FloatAdd
                    | CpsJsOp JsSub -> FloatSub
                    | CpsJsOp JsMul -> FloatMul
                    | _ -> FloatDiv
                let rawRes = freshInt "f_res"
                let gammaAfter = Map.add dst (UnboxedFloat64 rawRes) gamma
                let wrap innerRest =
                    emitGuardToFloat64 a gamma siteId liveArgs stats (fun fa g1 ->
                        emitGuardToFloat64 b g1 siteId liveArgs stats (fun fb _g2 ->
                            CpsLetPrim(rawRes, CpsIntrinsic fintr, [fa; fb],
                                emitBoxFloat64 dst (CpsVar rawRes) innerRest)))
                work.Push(SpecWrap(wrap, f0))
                work.Push(SpecVisit(rest, enc, catches, gammaAfter, f0))
                true
            else
                let siteId, liveArgs = registerDeoptSite funcId (NumberSpec tag) enc catches gamma orig stats
                stats.NumbersSpecialized <- stats.NumbersSpecialized + 1
                // Allocate fresh result ident up front so Γ knows the exact raw var for `rest`.
                match prim with
                | CpsJsOp JsDiv -> false
                | CpsJsOp (JsAdd | JsSub | JsMul as jop) ->
                    let rawRes = freshInt "n_res"
                    let op =
                        match jop with
                        | JsAdd -> IAdd W64
                        | JsSub -> ISub W64
                        | _ -> IMul W64
                    // Pre-allocate guard/unbox idents for `a` and `b` so `wrap` and `gammaAfter` agree identically!
                    let aPlan =
                        match tryDecodeSmiConst a, a with
                        | Some n, _ -> Choice1Of3 n
                        | None, CpsVar aid ->
                            match Map.tryFind aid gamma with
                            | Some (UnboxedInt32 rv) -> Choice2Of3 rv
                            | _ -> Choice3Of3 (aid, freshInt "n_msk", freshInt "n_ok", freshInt "n_raw")
                        | None, _ -> Choice3Of3 (freshInt "n_tmp", freshInt "n_msk", freshInt "n_ok", freshInt "n_raw")
                    let gammaA =
                        match aPlan, a with
                        | Choice3Of3 (_, _, _, raw), CpsVar aid -> Map.add aid (UnboxedInt32 raw) gamma
                        | _ -> gamma
                    let bPlan =
                        match tryDecodeSmiConst b, b with
                        | Some n, _ -> Choice1Of3 n
                        | None, CpsVar bid ->
                            match Map.tryFind bid gammaA with
                            | Some (UnboxedInt32 rv) -> Choice2Of3 rv
                            | _ -> Choice3Of3 (bid, freshInt "n_msk", freshInt "n_ok", freshInt "n_raw")
                        | None, _ -> Choice3Of3 (freshInt "n_tmp", freshInt "n_msk", freshInt "n_ok", freshInt "n_raw")
                    let gammaB =
                        match bPlan, b with
                        | Choice3Of3 (_, _, _, raw), CpsVar bid -> Map.add bid (UnboxedInt32 raw) gammaA
                        | _ -> gammaA
                    let gammaAfter = Map.add dst (UnboxedInt32 rawRes) gammaB
                    let applyPlan plan origVal k =
                        match plan with
                        | Choice1Of3 n -> k (CpsConst n)
                        | Choice2Of3 rv -> k (CpsVar rv)
                        | Choice3Of3 (_, msk, ok, raw) ->
                            stats.GuardsEmitted <- stats.GuardsEmitted + 1
                            CpsLetPrim(msk, CpsOp(IAnd W64), [origVal; CpsConst Tag.Mask],
                                CpsLetPrim(ok, CpsOp(ICmp(W64, Eq)), [CpsVar msk; CpsConst Tag.Smi],
                                    CpsGuard(CpsVar ok, siteId, liveArgs,
                                        emitSmiUnbox64 raw origVal (k (CpsVar raw)))))
                    let wrap innerRest =
                        applyPlan aPlan a (fun ra ->
                            applyPlan bPlan b (fun rb ->
                                CpsLetPrim(rawRes, CpsOp op, [ra; rb],
                                    wrapBoxSmiWithOverflowGuard dst (CpsVar rawRes) siteId liveArgs innerRest)))
                    work.Push(SpecWrap(wrap, f0))
                    work.Push(SpecVisit(rest, enc, catches, gammaAfter, f0))
                    true

                | CpsJsOp (JsLt | JsLe | JsGt | JsGe | JsStrictEq | JsStrictNe | JsEq | JsNe as jop) ->
                    let cmpOp =
                        match jop with
                        | JsLt -> Lt | JsLe -> Le | JsGt -> Gt | JsGe -> Ge
                        | JsStrictEq | JsEq -> Eq
                        | _ -> Ne
                    let rawCmp = freshInt "n_cmp"
                    let aPlan =
                        match tryDecodeSmiConst a, a with
                        | Some n, _ -> Choice1Of3 n
                        | None, CpsVar aid ->
                            match Map.tryFind aid gamma with
                            | Some (UnboxedInt32 rv) -> Choice2Of3 rv
                            | _ -> Choice3Of3 (aid, freshInt "n_msk", freshInt "n_ok", freshInt "n_raw")
                        | None, _ -> Choice3Of3 (freshInt "n_tmp", freshInt "n_msk", freshInt "n_ok", freshInt "n_raw")
                    let gammaA =
                        match aPlan, a with
                        | Choice3Of3 (_, _, _, raw), CpsVar aid -> Map.add aid (UnboxedInt32 raw) gamma
                        | _ -> gamma
                    let bPlan =
                        match tryDecodeSmiConst b, b with
                        | Some n, _ -> Choice1Of3 n
                        | None, CpsVar bid ->
                            match Map.tryFind bid gammaA with
                            | Some (UnboxedInt32 rv) -> Choice2Of3 rv
                            | _ -> Choice3Of3 (bid, freshInt "n_msk", freshInt "n_ok", freshInt "n_raw")
                        | None, _ -> Choice3Of3 (freshInt "n_tmp", freshInt "n_msk", freshInt "n_ok", freshInt "n_raw")
                    let gammaB =
                        match bPlan, b with
                        | Choice3Of3 (_, _, _, raw), CpsVar bid -> Map.add bid (UnboxedInt32 raw) gammaA
                        | _ -> gammaA
                    let gammaAfter = Map.add dst (UnboxedBool rawCmp) gammaB
                    let applyPlan plan origVal k =
                        match plan with
                        | Choice1Of3 n -> k (CpsConst n)
                        | Choice2Of3 rv -> k (CpsVar rv)
                        | Choice3Of3 (_, msk, ok, raw) ->
                            stats.GuardsEmitted <- stats.GuardsEmitted + 1
                            CpsLetPrim(msk, CpsOp(IAnd W64), [origVal; CpsConst Tag.Mask],
                                CpsLetPrim(ok, CpsOp(ICmp(W64, Eq)), [CpsVar msk; CpsConst Tag.Smi],
                                    CpsGuard(CpsVar ok, siteId, liveArgs,
                                        emitSmiUnbox64 raw origVal (k (CpsVar raw)))))
                    let wrap innerRest =
                        applyPlan aPlan a (fun ra ->
                            applyPlan bPlan b (fun rb ->
                                CpsLetPrim(rawCmp, CpsOp(ICmp(W64, cmpOp)), [ra; rb],
                                    CpsLetPrim(dst, CpsOp(IOr W64), [CpsVar rawCmp; CpsConst Tag.False],
                                        innerRest))))
                    work.Push(SpecWrap(wrap, f0))
                    work.Push(SpecVisit(rest, enc, catches, gammaAfter, f0))
                    true

                | CpsSemanticBuiltin { Name = bname } ->
                    let bitOp =
                        match bname with
                        | "js_bitand" -> IAnd W32
                        | "js_bitor" -> IOr W32
                        | "js_bitxor" -> IXor W32
                        | "js_shl" -> IShl W32
                        | _ -> IShr W32
                    let raw32 = freshInt "n_bit"
                    let raw64 = freshInt "n_b64"
                    let aPlan =
                        match tryDecodeSmiConst a, a with
                        | Some n, _ -> Choice1Of3 n
                        | None, CpsVar aid ->
                            match Map.tryFind aid gamma with
                            | Some (UnboxedInt32 rv) -> Choice2Of3 rv
                            | _ -> Choice3Of3 (aid, freshInt "n_msk", freshInt "n_ok", freshInt "n_raw")
                        | None, _ -> Choice3Of3 (freshInt "n_tmp", freshInt "n_msk", freshInt "n_ok", freshInt "n_raw")
                    let gammaA =
                        match aPlan, a with
                        | Choice3Of3 (_, _, _, raw), CpsVar aid -> Map.add aid (UnboxedInt32 raw) gamma
                        | _ -> gamma
                    let bPlan =
                        match tryDecodeSmiConst b, b with
                        | Some n, _ -> Choice1Of3 n
                        | None, CpsVar bid ->
                            match Map.tryFind bid gammaA with
                            | Some (UnboxedInt32 rv) -> Choice2Of3 rv
                            | _ -> Choice3Of3 (bid, freshInt "n_msk", freshInt "n_ok", freshInt "n_raw")
                        | None, _ -> Choice3Of3 (freshInt "n_tmp", freshInt "n_msk", freshInt "n_ok", freshInt "n_raw")
                    let gammaB =
                        match bPlan, b with
                        | Choice3Of3 (_, _, _, raw), CpsVar bid -> Map.add bid (UnboxedInt32 raw) gammaA
                        | _ -> gammaA
                    let gammaAfter = Map.add dst (UnboxedInt32 raw64) gammaB
                    let applyPlan plan origVal k =
                        match plan with
                        | Choice1Of3 n -> k (CpsConst n)
                        | Choice2Of3 rv -> k (CpsVar rv)
                        | Choice3Of3 (_, msk, ok, raw) ->
                            stats.GuardsEmitted <- stats.GuardsEmitted + 1
                            CpsLetPrim(msk, CpsOp(IAnd W64), [origVal; CpsConst Tag.Mask],
                                CpsLetPrim(ok, CpsOp(ICmp(W64, Eq)), [CpsVar msk; CpsConst Tag.Smi],
                                    CpsGuard(CpsVar ok, siteId, liveArgs,
                                        emitSmiUnbox64 raw origVal (k (CpsVar raw)))))
                    let wrap innerRest =
                        applyPlan aPlan a (fun ra ->
                            applyPlan bPlan b (fun rb ->
                                CpsLetPrim(raw32, CpsOp bitOp, [ra; rb],
                                    emitSignExt32To64 raw64 (CpsVar raw32) (
                                        wrapBoxSmiWithOverflowGuard dst (CpsVar raw64) siteId liveArgs innerRest))))
                    work.Push(SpecWrap(wrap, f0))
                    work.Push(SpecVisit(rest, enc, catches, gammaAfter, f0))
                    true
                | _ -> false
        | _ -> false

    { prog with Functions = prog.Functions |> List.map (fun f -> { f with Body = runStackSafeRewrite visit f.Body }) }

let speculateNumbers (funcId: int) (prog: CpsProgram) (stats: SpecStats) : CpsProgram =
    speculateNumbersWithFeedback funcId Map.empty prog stats

// ============================================================================
// Combined speculation pipeline
// ============================================================================

/// Run all four lexical-Γ speculation passes in optimal order:
///   `speculateInline` -> `speculateProps` -> `speculateArrays` -> `speculateNumbers`.
let speculateProgramWithFeedback
    (funcId: int)
    (callFeedback: Map<Ident, int * Js.Compile.JsIR.FuncDef>)
    (typeFeedback: Map<Ident, int64>)
    (arrayFeedback: Map<Ident, int64>)
    (lowerCallee: Js.Compile.JsIR.FuncDef -> Result<CpsFunDef, string>)
    (prog: CpsProgram)
    : CpsProgram * SpecStats =
    let stats = emptyStats ()
    let p1 = speculateInline funcId callFeedback lowerCallee prog stats
    let p2 = speculateProps funcId p1 stats
    let p3 = speculateArraysWithFeedback funcId arrayFeedback p2 stats
    let p4 = speculateNumbersWithFeedback funcId typeFeedback p3 stats
    p4, stats

let speculateProgram
    (funcId: int)
    (callFeedback: Map<Ident, int * Js.Compile.JsIR.FuncDef>)
    (lowerCallee: Js.Compile.JsIR.FuncDef -> Result<CpsFunDef, string>)
    (prog: CpsProgram)
    : CpsProgram * SpecStats =
    speculateProgramWithFeedback funcId callFeedback Map.empty Map.empty lowerCallee prog
