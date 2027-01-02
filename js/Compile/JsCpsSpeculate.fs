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
    | LoopPhiSpec of siteTag: int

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
    mutable PolyPropsSpecialized: int
    mutable PropStoresSpecialized: int
    mutable ArrayStoresSpecialized: int
    mutable StringsSpecialized: int
    mutable NumbersSpecialized: int
    mutable FloatsSpecialized: int
    mutable ArraysSpecialized: int
    mutable InlinedCalls: int
    mutable LoopPhisUnboxed: int
    mutable SkippedByFeedback: int
    mutable GuardsEmitted: int
    mutable SitesRegistered: int
}

let emptyStats () =
    { PropsSpecialized = 0
      PolyPropsSpecialized = 0
      PropStoresSpecialized = 0
      ArrayStoresSpecialized = 0
      StringsSpecialized = 0
      NumbersSpecialized = 0
      FloatsSpecialized = 0
      ArraysSpecialized = 0
      InlinedCalls = 0
      LoopPhisUnboxed = 0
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

let private tryReadOwnDataICEntries (icDataAddr: int64) : (uint32 * int) list =
    if icDataAddr = 0L then []
    else
        let p = nativeint icDataAddr
        let entryCount = Marshal.ReadInt32(p + 0n)
        let state = Marshal.ReadInt32(p + 4n)
        let validHeader =
            (state = 1 && entryCount = 1)
            || (state = 2 && entryCount >= 2 && entryCount <= 4)
        if not validHeader then []
        else
            let entries = ResizeArray<uint32 * int>(entryCount)
            let mutable ok = true
            let mutable i = 0
            while ok && i < entryCount do
                let ep = p + nativeint (8 + i * 16)
                let shapeId = uint32 (Marshal.ReadInt32(ep + 0n))
                let byteOffset = Marshal.ReadInt32(ep + 8n)
                let protoOffset = Marshal.ReadInt32(ep + 12n)
                // protoOffset = 0 strictly requires own writable data property (excludes proto, accessors, WriteTransitionFlag, OwnDynMapEntry).
                if protoOffset = 0 && shapeId <> 0u && shapeId <> 0xDEADBEEFu && byteOffset >= 4 then
                    entries.Add(shapeId, byteOffset)
                else
                    ok <- false
                i <- i + 1
            if ok && entries.Count > 0 then List.ofSeq entries else []

let private stripSsaLocalName (nm: string) : string =
    let idx = nm.LastIndexOf('_')
    if idx > 0 && idx + 1 < nm.Length then
        let mutable allDigits = true
        for i = idx + 1 to nm.Length - 1 do
            if not (Char.IsDigit nm.[i]) then allDigits <- false
        if allDigits then nm.Substring(0, idx) else nm
    else nm

let private shapeDescShift = int64 (int (System.Math.Log2(float Js.Runtime.Context.ShapeDescriptorSize)))
let private validityCellIdxOff = int64 (Marshal.OffsetOf<Js.Runtime.Context.ShapeHeader>("ValidityCellIdx"))

/// Emit exact CPS shape validity cell invalidation matching BaselineV4 `emitInvalidateShapeValidityCell`.
let private emitInvalidateShapeValidity (shapeVal: CpsValue) (rest: CpsExpr) : CpsExpr =
    let kDone = freshId "K_ivd" ValueKind.Value
    let shIdx = freshInt "iv_idx"
    let shOff = freshInt "iv_off"
    let ctx = freshAddr "iv_ctx"
    let stPtr = freshAddr "iv_stp"
    let stBase = freshAddr "iv_stb"
    let shEnt = freshAddr "iv_ent"
    let cellPtr = freshAddr "iv_cp"
    let cellIdx = freshInt "iv_ci"
    let vcPtr = freshAddr "iv_vcp"
    let vcBase = freshAddr "iv_vcb"
    let vcSlot = freshAddr "iv_vcs"
    CpsLetCont(kDone, [], OneShot, rest,
        CpsLetPrim(shIdx, CpsOp(IShrU W32), [shapeVal; CpsConst 8L],
            CpsLetPrim(shOff, CpsOp(IShl W64), [CpsVar shIdx; CpsConst shapeDescShift],
                CpsLetPrim(ctx, rtPrim "CtxPtr", [],
                    CpsLetPrim(stPtr, CpsOp(IAdd W64), [CpsVar ctx; CpsConst (int64 Js.Runtime.Context.ContextOffsets.ShapeTableBase)],
                        CpsLetLoad(stBase, W64, LoadKind.stated ValueKind.RawAddr, CpsVar stPtr,
                            CpsLetPrim(shEnt, CpsOp(IAdd W64), [CpsVar stBase; CpsVar shOff],
                                CpsLetPrim(cellPtr, CpsOp(IAdd W64), [CpsVar shEnt; CpsConst validityCellIdxOff],
                                    CpsLetLoad(cellIdx, W32, LoadKind.stated ValueKind.Int, CpsVar cellPtr,
                                        CpsIfRawBool(CpsVar cellIdx,
                                            CpsLetPrim(vcPtr, CpsOp(IAdd W64), [CpsVar ctx; CpsConst (int64 Js.Runtime.Context.ContextOffsets.ValidityCellBase)],
                                                CpsLetLoad(vcBase, W64, LoadKind.stated ValueKind.RawAddr, CpsVar vcPtr,
                                                    CpsLetPrim(vcSlot, CpsOp(IAdd W64), [CpsVar vcBase; CpsVar cellIdx],
                                                        CpsStore(W32, CpsVar vcSlot, CpsConst 0L,
                                                            CpsAppCont(kDone, []))))),
                                            CpsAppCont(kDone, [])))))))))))

/// Exact CPS card-table + card-summary write barrier matching `HeapCodegen.Barrier.emit`.
/// When `value` is a Smi/non-heap constant or freshly tagged Smi, `sccpGvnPass` folds
/// `(value & Tag.Mask) == Tag.Heap` to `0` and eliminates the entire barrier (0 instructions!).
let private emitCardWriteBarrier (slotPtr: CpsValue) (value: CpsValue) (rest: CpsExpr) : CpsExpr =
    let kDone = freshId "K_wb" ValueKind.Value
    let isNz = freshInt "wb_nz"
    let mask = freshInt "wb_msk"
    let isHp = freshInt "wb_hp"
    let need = freshInt "wb_need"
    let ctx = freshAddr "wb_ctx"
    let obPtr = freshAddr "wb_obp"
    let ob = freshAddr "wb_ob"
    let oePtr = freshAddr "wb_oep"
    let oe = freshAddr "wb_oe"
    let geOld = freshInt "wb_ge"
    let ltOld = freshInt "wb_lt"
    let inOld = freshInt "wb_old"
    let ylPtr = freshAddr "wb_ylp"
    let yl = freshInt "wb_yl"
    let isYoung = freshInt "wb_yg"
    let hb = freshAddr "wb_hb"
    let rel = freshInt "wb_rel"
    let cIdx = freshInt "wb_ci"
    let ctPtr = freshAddr "wb_ctp"
    let ctBase = freshAddr "wb_ctb"
    let cSlot = freshAddr "wb_cs"
    let sIdx = freshInt "wb_si"
    let csPtr = freshAddr "wb_csp"
    let csBase = freshAddr "wb_csb"
    let sSlot = freshAddr "wb_ss"
    CpsLetCont(kDone, [], OneShot, rest,
        CpsLetPrim(isNz, CpsOp(ICmp(W64, Ne)), [value; CpsConst 0L],
            CpsLetPrim(mask, CpsOp(IAnd W64), [value; CpsConst Tag.Mask],
                CpsLetPrim(isHp, CpsOp(ICmp(W64, Eq)), [CpsVar mask; CpsConst Tag.Heap],
                    CpsLetPrim(need, CpsOp(IAnd W64), [CpsVar isNz; CpsVar isHp],
                        CpsIfRawBool(CpsVar need,
                            CpsLetPrim(ctx, rtPrim "CtxPtr", [],
                                CpsLetPrim(obPtr, CpsOp(IAdd W64), [CpsVar ctx; CpsConst (int64 Js.Runtime.Context.ContextOffsets.OldGenBase)],
                                    CpsLetLoad(ob, W64, LoadKind.stated ValueKind.RawAddr, CpsVar obPtr,
                                        CpsLetPrim(oePtr, CpsOp(IAdd W64), [CpsVar ctx; CpsConst (int64 Js.Runtime.Context.ContextOffsets.OldGenEnd)],
                                            CpsLetLoad(oe, W64, LoadKind.stated ValueKind.RawAddr, CpsVar oePtr,
                                                CpsLetPrim(geOld, CpsOp(ICmpU(W64, Ge)), [slotPtr; CpsVar ob],
                                                    CpsLetPrim(ltOld, CpsOp(ICmpU(W64, Lt)), [slotPtr; CpsVar oe],
                                                        CpsLetPrim(inOld, CpsOp(IAnd W64), [CpsVar geOld; CpsVar ltOld],
                                                            CpsIfRawBool(CpsVar inOld,
                                                                CpsLetPrim(ylPtr, CpsOp(IAdd W64), [CpsVar ctx; CpsConst (int64 Js.Runtime.Context.ContextOffsets.YoungLimit)],
                                                                    CpsLetLoad(yl, W64, LoadKind.stated ValueKind.Int, CpsVar ylPtr,
                                                                        CpsLetPrim(isYoung, CpsOp(ICmpU(W64, Lt)), [value; CpsVar yl],
                                                                            CpsIfRawBool(CpsVar isYoung,
                                                                                CpsLetPrim(hb, rtPrim "HeapBase", [],
                                                                                    CpsLetPrim(rel, CpsOp(ISub W64), [slotPtr; CpsVar hb],
                                                                                        CpsLetPrim(cIdx, CpsOp(IShrU W64), [CpsVar rel; CpsConst (int64 Js.IR.RuntimeContextLayout.CardShift)],
                                                                                            CpsLetPrim(ctPtr, CpsOp(IAdd W64), [CpsVar ctx; CpsConst (int64 Js.Runtime.Context.ContextOffsets.CardTableBase)],
                                                                                                CpsLetLoad(ctBase, W64, LoadKind.stated ValueKind.RawAddr, CpsVar ctPtr,
                                                                                                    CpsLetPrim(cSlot, CpsOp(IAdd W64), [CpsVar ctBase; CpsVar cIdx],
                                                                                                        CpsStore(W8, CpsVar cSlot, CpsConst 1L,
                                                                                                            CpsLetPrim(sIdx, CpsOp(IShrU W64), [CpsVar rel; CpsConst (int64 Js.IR.RuntimeContextLayout.CardSummaryShift)],
                                                                                                                CpsLetPrim(csPtr, CpsOp(IAdd W64), [CpsVar ctx; CpsConst (int64 Js.Runtime.Context.ContextOffsets.CardSummaryBase)],
                                                                                                                    CpsLetLoad(csBase, W64, LoadKind.stated ValueKind.RawAddr, CpsVar csPtr,
                                                                                                                        CpsLetPrim(sSlot, CpsOp(IAdd W64), [CpsVar csBase; CpsVar sIdx],
                                                                                                                            CpsStore(W8, CpsVar sSlot, CpsConst 1L,
                                                                                                                                CpsAppCont(kDone, []))))))))))))),
                                                                                CpsAppCont(kDone, []))))),
                                                                CpsAppCont(kDone, [])))))))))),
                            CpsAppCont(kDone, [])))))))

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

/// Rewrite monomorphic & 2–4-way polymorphic own-data `CpsLetICGet` reads and
/// own-property overwrite `CpsJsPropSet` stores into guarded shape checks + raw `W32` ops.
let speculatePropsWithWriteFeedback
    (funcId: int)
    (writeFeedback: Map<string * string, int64>)
    (prog: CpsProgram)
    (stats: SpecStats)
    : CpsProgram =
    let emitObjHeaderAndShape (obj: CpsValue) (siteId: int) (liveArgs: CpsValue list) (k: Ident -> Ident -> Ident -> CpsExpr) : CpsExpr =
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
                                                            k hb absObj shapeVal)))))))))))))

    let visit orig enc catches gamma (work: Stack<SpecWork>) _results f0 =
        match orig with
        | CpsLetICGet(dst, obj, _propHash, icDataAddr, rest) ->
            if isDisarmed funcId (PropShape icDataAddr) then false
            else
                match tryReadOwnDataICEntries icDataAddr with
                | [] -> false
                | [ (shapeId, byteOffset) ] ->
                    let siteId, liveArgs =
                        registerDeoptSite funcId (PropShape icDataAddr) enc catches gamma orig stats
                    let shapeOk = freshInt "p_shpok"
                    let slotsPtr = freshAddr "p_slptr"
                    let slotsRef = freshInt "p_slref"
                    let slotsAbs = freshAddr "p_slabs"
                    let valPtr = freshAddr "p_vptr"
                    let notHole = freshInt "p_nh"
                    stats.PropsSpecialized <- stats.PropsSpecialized + 1
                    stats.GuardsEmitted <- stats.GuardsEmitted + 4
                    let wrap innerRest =
                        emitObjHeaderAndShape obj siteId liveArgs (fun hb absObj shapeVal ->
                            CpsLetPrim(shapeOk, CpsOp(ICmp(W32, Eq)), [CpsVar shapeVal; CpsConst (int64 shapeId)],
                                CpsGuard(CpsVar shapeOk, siteId, liveArgs,
                                    CpsLetPrim(slotsPtr, CpsOp(IAdd W64), [CpsVar absObj; CpsConst 8L],
                                        CpsLetLoad(slotsRef, W32, LoadKind.stated ValueKind.Int, CpsVar slotsPtr,
                                            CpsLetPrim(slotsAbs, CpsOp(IAdd W64), [CpsVar hb; CpsVar slotsRef],
                                                CpsLetPrim(valPtr, CpsOp(IAdd W64), [CpsVar slotsAbs; CpsConst (int64 (byteOffset - 4))],
                                                    CpsLetLoad(dst, W32, LoadKind.stated ValueKind.Value, CpsVar valPtr,
                                                        CpsLetPrim(notHole, CpsOp(ICmp(W32, Ne)), [CpsVar dst; CpsConst 7L],
                                                            CpsGuard(CpsVar notHole, siteId, liveArgs, innerRest))))))))))
                    work.Push(SpecWrap(wrap, f0))
                    work.Push(SpecVisit(rest, enc, catches, gamma, f0))
                    true
                | entries ->
                    // 2–4-way polymorphic own-data property read: share prefix once, dispatch chain -> CpsLetCont join.
                    let siteId, liveArgs =
                        registerDeoptSite funcId (PropShape icDataAddr) enc catches gamma orig stats
                    let kJoin = freshId "K_poly" ValueKind.Value
                    let slotsPtr = freshAddr "p_slptr"
                    let slotsRef = freshInt "p_slref"
                    let slotsAbs = freshAddr "p_slabs"
                    stats.PropsSpecialized <- stats.PropsSpecialized + 1
                    stats.PolyPropsSpecialized <- stats.PolyPropsSpecialized + 1
                    stats.GuardsEmitted <- stats.GuardsEmitted + 2 + entries.Length
                    let wrap innerRest =
                        emitObjHeaderAndShape obj siteId liveArgs (fun hb absObj shapeVal ->
                            CpsLetPrim(slotsPtr, CpsOp(IAdd W64), [CpsVar absObj; CpsConst 8L],
                                CpsLetLoad(slotsRef, W32, LoadKind.stated ValueKind.Int, CpsVar slotsPtr,
                                    CpsLetPrim(slotsAbs, CpsOp(IAdd W64), [CpsVar hb; CpsVar slotsRef],
                                        CpsLetCont(kJoin, [dst], OneShot, innerRest,
                                            let rec buildChain rem =
                                                match rem with
                                                | [] -> CpsTransfer(siteId, liveArgs)
                                                | (sid, boff) :: tl ->
                                                    let sOk = freshInt "pp_ok"
                                                    let vp = freshAddr "pp_vp"
                                                    let pv = freshId "pp_v" ValueKind.Value
                                                    let nh = freshInt "pp_nh"
                                                    CpsLetPrim(sOk, CpsOp(ICmp(W32, Eq)), [CpsVar shapeVal; CpsConst (int64 sid)],
                                                        CpsIfRawBool(CpsVar sOk,
                                                            CpsLetPrim(vp, CpsOp(IAdd W64), [CpsVar slotsAbs; CpsConst (int64 (boff - 4))],
                                                                CpsLetLoad(pv, W32, LoadKind.stated ValueKind.Value, CpsVar vp,
                                                                    CpsLetPrim(nh, CpsOp(ICmp(W32, Ne)), [CpsVar pv; CpsConst 7L],
                                                                        CpsGuard(CpsVar nh, siteId, liveArgs,
                                                                            CpsAppCont(kJoin, [CpsVar pv]))))),
                                                            buildChain tl))
                                            buildChain entries)))))
                    work.Push(SpecWrap(wrap, f0))
                    work.Push(SpecVisit(rest, enc, catches, gamma, f0))
                    true
        | CpsJsPropSet(CpsVar objId as obj, prop, value, rest) when not (Map.isEmpty writeFeedback) ->
            match Map.tryFind (stripSsaLocalName (Ident.name objId), prop) writeFeedback with
            | None -> false
            | Some icDataAddr ->
                if isDisarmed funcId (PropShape icDataAddr) then false
                else
                    match tryReadOwnDataICEntries icDataAddr with
                    | [] -> false
                    | entries ->
                        let siteId, liveArgs =
                            registerDeoptSite funcId (PropShape icDataAddr) enc catches gamma orig stats
                        let kJoin = freshId "K_pst" ValueKind.Value
                        let slotsPtr = freshAddr "ps_slptr"
                        let slotsRef = freshInt "ps_slref"
                        let slotsNz = freshInt "ps_slnz"
                        let slotsAbs = freshAddr "ps_slabs"
                        stats.PropStoresSpecialized <- stats.PropStoresSpecialized + 1
                        stats.GuardsEmitted <- stats.GuardsEmitted + 4
                        let wrap innerRest =
                            emitObjHeaderAndShape obj siteId liveArgs (fun hb absObj shapeVal ->
                                CpsLetPrim(slotsPtr, CpsOp(IAdd W64), [CpsVar absObj; CpsConst 8L],
                                    CpsLetLoad(slotsRef, W32, LoadKind.stated ValueKind.Int, CpsVar slotsPtr,
                                        CpsLetPrim(slotsNz, CpsOp(ICmp(W32, Ne)), [CpsVar slotsRef; CpsConst 0L],
                                            CpsGuard(CpsVar slotsNz, siteId, liveArgs,
                                                CpsLetPrim(slotsAbs, CpsOp(IAdd W64), [CpsVar hb; CpsVar slotsRef],
                                                    CpsLetCont(kJoin, [], OneShot, innerRest,
                                                        let emitOverwrite boff =
                                                            let vp = freshAddr "ps_vp"
                                                            let oldV = freshInt "ps_old"
                                                            let notHole = freshInt "ps_nh"
                                                            let valTmp = freshId "st_v" ValueKind.Value
                                                            CpsLetPrim(vp, CpsOp(IAdd W64), [CpsVar slotsAbs; CpsConst (int64 (boff - 4))],
                                                                CpsLetLoad(oldV, W32, LoadKind.stated ValueKind.Int, CpsVar vp,
                                                                    CpsLetPrim(notHole, CpsOp(ICmp(W32, Ne)), [CpsVar oldV; CpsConst 7L],
                                                                        CpsGuard(CpsVar notHole, siteId, liveArgs,
                                                                            emitInvalidateShapeValidity (CpsVar shapeVal) (
                                                                                CpsLetVal(valTmp, value,
                                                                                    CpsStore(W32, CpsVar vp, CpsVar valTmp,
                                                                                        emitCardWriteBarrier (CpsVar vp) (CpsVar valTmp) (
                                                                                            CpsAppCont(kJoin, [])))))))))
                                                        let rec buildChain rem =
                                                            match rem with
                                                            | [ (_, boff) ] when entries.Length = 1 ->
                                                                let sid = fst entries.Head
                                                                let sOk = freshInt "ps_ok"
                                                                CpsLetPrim(sOk, CpsOp(ICmp(W32, Eq)), [CpsVar shapeVal; CpsConst (int64 sid)],
                                                                    CpsGuard(CpsVar sOk, siteId, liveArgs, emitOverwrite boff))
                                                            | [] -> CpsTransfer(siteId, liveArgs)
                                                            | (sid, boff) :: tl ->
                                                                let sOk = freshInt "ps_ok"
                                                                CpsLetPrim(sOk, CpsOp(ICmp(W32, Eq)), [CpsVar shapeVal; CpsConst (int64 sid)],
                                                                    CpsIfRawBool(CpsVar sOk, emitOverwrite boff, buildChain tl))
                                                        buildChain entries)))))))
                        work.Push(SpecWrap(wrap, f0))
                        work.Push(SpecVisit(rest, enc, catches, gamma, f0))
                        true
        | _ -> false

    { prog with Functions = prog.Functions |> List.map (fun f -> { f with Body = runStackSafeRewrite visit f.Body }) }

let speculateProps (funcId: int) (prog: CpsProgram) (stats: SpecStats) : CpsProgram =
    speculatePropsWithWriteFeedback funcId Map.empty prog stats

// ============================================================================
// Pass 3: SpeculateArrays (dense small JS array read & .length -> guards + W32 load)
// ============================================================================

let private collectArrayCandidates (body: CpsExpr) : HashSet<Ident> =
    let cands = HashSet<Ident>()
    let st = Stack<CpsExpr>()
    st.Push body
    while st.Count > 0 do
        match st.Pop() with
        | CpsLetJsPropGetDyn(_, CpsVar arr, _, b)
        | CpsJsPropSetDyn(CpsVar arr, _, _, b) ->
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
            | CpsJsPropSetDyn(arr, idx, value, rest) ->
                siteCounter <- siteCounter + 1
                let tag = siteCounter
                if isDisarmed funcId (ArrayDense tag) then false
                else
                    let siteId, liveArgs =
                        registerDeoptSite funcId (ArrayDense tag) enc catches gamma orig stats
                    let idxMask = freshInt "as_imsk"
                    let idxIsSmi = freshInt "as_ismi"
                    let idxRaw = freshInt "as_iraw"
                    let inBounds = freshInt "as_bnd"
                    let byteOff = freshInt "as_boff"
                    let dataPtr = freshAddr "as_dptr"
                    let elemPtr = freshAddr "as_eptr"
                    let valTmp = freshId "st_v" ValueKind.Value
                    stats.ArrayStoresSpecialized <- stats.ArrayStoresSpecialized + 1
                    stats.GuardsEmitted <- stats.GuardsEmitted + 5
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
                                                                CpsLetVal(valTmp, value,
                                                                    CpsStore(W32, CpsVar elemPtr, CpsVar valTmp,
                                                                        emitCardWriteBarrier (CpsVar elemPtr) (CpsVar valTmp) innerRest))))))))))))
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
// Pass 3B: SpeculateStrings (UTF-16 string .length & .charCodeAt(i))
// ============================================================================

let private charCodeAtPropHash = lazy (Js.Runtime.Builtins.hashPropertyName "charCodeAt")

/// Guarded fast path for JS string `.length` and `.charCodeAt(i)` using the single
/// UTF-16 `JsStringHeader` layout (`hdr & 0xFF == 1`, `len = hdr >>>u 8`, `load16(abs + 4 + i * 2)`).
let speculateStrings (funcId: int) (prog: CpsProgram) (stats: SpecStats) : CpsProgram =
    let mutable siteCounter = 0

    let emitStringHeader (s: CpsValue) (siteId: int) (liveArgs: CpsValue list) (k: Ident -> Ident -> CpsExpr) : CpsExpr =
        let isNonNull = freshInt "s_nn"
        let tagBits = freshInt "s_tag"
        let isHeap = freshInt "s_hp"
        let heapOk = freshInt "s_hpok"
        let hb = freshAddr "s_hb"
        let ref32 = freshInt "s_ref"
        let absStr = freshAddr "s_abs"
        let hdr = freshInt "s_hdr"
        let htag = freshInt "s_htag"
        let isStr = freshInt "s_isstr"
        let len = freshInt "s_len"
        CpsLetPrim(isNonNull, CpsOp(ICmp(W64, Ne)), [s; CpsConst 0L],
            CpsLetPrim(tagBits, CpsOp(IAnd W64), [s; CpsConst Tag.Mask],
                CpsLetPrim(isHeap, CpsOp(ICmp(W64, Eq)), [CpsVar tagBits; CpsConst Tag.Heap],
                    CpsLetPrim(heapOk, CpsOp(IAnd W64), [CpsVar isNonNull; CpsVar isHeap],
                        CpsGuard(CpsVar heapOk, siteId, liveArgs,
                            CpsLetPrim(hb, rtPrim "HeapBase", [],
                                CpsLetPrim(ref32, CpsOp(IAnd W64), [s; CpsConst 0xFFFFFFFFL],
                                    CpsLetPrim(absStr, CpsOp(IAdd W64), [CpsVar hb; CpsVar ref32],
                                        CpsLetLoad(hdr, W32, LoadKind.stated ValueKind.Int, CpsVar absStr,
                                            CpsLetPrim(htag, CpsOp(IAnd W32), [CpsVar hdr; CpsConst 0xFFL],
                                                CpsLetPrim(isStr, CpsOp(ICmp(W32, Eq)), [CpsVar htag; CpsConst HeapTag.String],
                                                    CpsGuard(CpsVar isStr, siteId, liveArgs,
                                                        CpsLetPrim(len, CpsOp(IShrU W32), [CpsVar hdr; CpsConst 8L],
                                                            k absStr len)))))))))))))

    let rewriteBody (body: CpsExpr) =
        let arrayCandidates = collectArrayCandidates body
        let visit orig enc catches gamma (work: Stack<SpecWork>) _results f0 =
            match orig with
            | CpsLetCont(kAfter, [res], OneShot, afterBody,
                CpsLetICGet(callee, s, ph, _icAddr, CpsAppJsClosure(CpsVar callee2, [s2; idx], kTarget)))
                when callee = callee2 && s = s2 && kTarget = kAfter && ph = charCodeAtPropHash.Value ->
                siteCounter <- siteCounter + 1
                let tag = siteCounter
                if isDisarmed funcId (NumberSpec (10000 + tag)) then false
                else
                    let siteId, liveArgs =
                        registerDeoptSite funcId (NumberSpec (10000 + tag)) enc catches gamma orig stats
                    let idxMask = freshInt "sc_imsk"
                    let idxIsSmi = freshInt "sc_ismi"
                    let idxRaw = freshInt "sc_iraw"
                    let inBounds = freshInt "sc_bnd"
                    let byteOff = freshInt "sc_boff"
                    let dataPtr = freshAddr "sc_dptr"
                    let charPtr = freshAddr "sc_cptr"
                    let code16 = freshInt "sc_c16"
                    let shl = freshInt "sc_shl"
                    let smi = freshId "sc_smi" ValueKind.Value
                    stats.StringsSpecialized <- stats.StringsSpecialized + 1
                    stats.GuardsEmitted <- stats.GuardsEmitted + 4
                    let guarded =
                        emitStringHeader s siteId liveArgs (fun absStr len ->
                            CpsLetPrim(idxMask, CpsOp(IAnd W64), [idx; CpsConst Tag.Mask],
                                CpsLetPrim(idxIsSmi, CpsOp(ICmp(W64, Eq)), [CpsVar idxMask; CpsConst Tag.Smi],
                                    CpsGuard(CpsVar idxIsSmi, siteId, liveArgs,
                                        emitSmiUnbox64 idxRaw idx (
                                            CpsLetPrim(inBounds, CpsOp(ICmpU(W64, Lt)), [CpsVar idxRaw; CpsVar len],
                                                CpsGuard(CpsVar inBounds, siteId, liveArgs,
                                                    CpsLetPrim(dataPtr, CpsOp(IAdd W64), [CpsVar absStr; CpsConst 4L],
                                                        CpsLetPrim(byteOff, CpsOp(IShl W64), [CpsVar idxRaw; CpsConst 1L],
                                                            CpsLetPrim(charPtr, CpsOp(IAdd W64), [CpsVar dataPtr; CpsVar byteOff],
                                                                CpsLetLoad(code16, W16, LoadKind.stated ValueKind.Int, CpsVar charPtr,
                                                                    CpsLetPrim(shl, CpsOp(IShl W32), [CpsVar code16; CpsConst 3L],
                                                                        CpsLetPrim(smi, CpsOp(IOr W32), [CpsVar shl; CpsConst Tag.Smi],
                                                                            CpsAppCont(kAfter, [CpsVar smi]))))))))))))))
                    let enc' = { Name = kAfter; Params = [res]; Kind = OneShot; Body = afterBody } :: enc
                    work.Push(SpecFinish(CpsLetCont(kAfter, [res], OneShot, afterBody, guarded), f0))
                    work.Push(SpecVisit(guarded, enc', catches, gamma, f0))
                    work.Push(SpecVisit(afterBody, enc', catches, gamma, f0))
                    true
            | CpsLetCont(kAfter, [res], OneShot, afterBody,
                CpsLetJsPropGet(callee, s, "charCodeAt", CpsAppJsClosure(CpsVar callee2, [s2; idx], kTarget)))
                when callee = callee2 && s = s2 && kTarget = kAfter ->
                siteCounter <- siteCounter + 1
                let tag = siteCounter
                if isDisarmed funcId (NumberSpec (10000 + tag)) then false
                else
                    let siteId, liveArgs =
                        registerDeoptSite funcId (NumberSpec (10000 + tag)) enc catches gamma orig stats
                    let idxMask = freshInt "sc_imsk"
                    let idxIsSmi = freshInt "sc_ismi"
                    let idxRaw = freshInt "sc_iraw"
                    let inBounds = freshInt "sc_bnd"
                    let byteOff = freshInt "sc_boff"
                    let dataPtr = freshAddr "sc_dptr"
                    let charPtr = freshAddr "sc_cptr"
                    let code16 = freshInt "sc_c16"
                    let shl = freshInt "sc_shl"
                    let smi = freshId "sc_smi" ValueKind.Value
                    stats.StringsSpecialized <- stats.StringsSpecialized + 1
                    stats.GuardsEmitted <- stats.GuardsEmitted + 4
                    let guarded =
                        emitStringHeader s siteId liveArgs (fun absStr len ->
                            CpsLetPrim(idxMask, CpsOp(IAnd W64), [idx; CpsConst Tag.Mask],
                                CpsLetPrim(idxIsSmi, CpsOp(ICmp(W64, Eq)), [CpsVar idxMask; CpsConst Tag.Smi],
                                    CpsGuard(CpsVar idxIsSmi, siteId, liveArgs,
                                        emitSmiUnbox64 idxRaw idx (
                                            CpsLetPrim(inBounds, CpsOp(ICmpU(W64, Lt)), [CpsVar idxRaw; CpsVar len],
                                                CpsGuard(CpsVar inBounds, siteId, liveArgs,
                                                    CpsLetPrim(dataPtr, CpsOp(IAdd W64), [CpsVar absStr; CpsConst 4L],
                                                        CpsLetPrim(byteOff, CpsOp(IShl W64), [CpsVar idxRaw; CpsConst 1L],
                                                            CpsLetPrim(charPtr, CpsOp(IAdd W64), [CpsVar dataPtr; CpsVar byteOff],
                                                                CpsLetLoad(code16, W16, LoadKind.stated ValueKind.Int, CpsVar charPtr,
                                                                    CpsLetPrim(shl, CpsOp(IShl W32), [CpsVar code16; CpsConst 3L],
                                                                        CpsLetPrim(smi, CpsOp(IOr W32), [CpsVar shl; CpsConst Tag.Smi],
                                                                            CpsAppCont(kAfter, [CpsVar smi]))))))))))))))
                    let enc' = { Name = kAfter; Params = [res]; Kind = OneShot; Body = afterBody } :: enc
                    work.Push(SpecFinish(CpsLetCont(kAfter, [res], OneShot, afterBody, guarded), f0))
                    work.Push(SpecVisit(guarded, enc', catches, gamma, f0))
                    work.Push(SpecVisit(afterBody, enc', catches, gamma, f0))
                    true
            | CpsLetJsPropGet(dst, CpsVar s, "length", rest) when not (arrayCandidates.Contains s) ->
                siteCounter <- siteCounter + 1
                let tag = siteCounter
                if isDisarmed funcId (NumberSpec (20000 + tag)) then false
                else
                    let siteId, liveArgs =
                        registerDeoptSite funcId (NumberSpec (20000 + tag)) enc catches gamma orig stats
                    let shl = freshInt "sl_shl"
                    stats.StringsSpecialized <- stats.StringsSpecialized + 1
                    stats.GuardsEmitted <- stats.GuardsEmitted + 2
                    let wrap innerRest =
                        emitStringHeader (CpsVar s) siteId liveArgs (fun _absStr len ->
                            CpsLetPrim(shl, CpsOp(IShl W32), [CpsVar len; CpsConst 3L],
                                CpsLetPrim(dst, CpsOp(IOr W32), [CpsVar shl; CpsConst Tag.Smi], innerRest)))
                    work.Push(SpecWrap(wrap, f0))
                    work.Push(SpecVisit(rest, enc, catches, gamma, f0))
                    true
            | CpsLetICGet(dst, CpsVar s, propHash, _icAddr, rest)
                when not (arrayCandidates.Contains s) && propHash = lengthPropHash.Value ->
                siteCounter <- siteCounter + 1
                let tag = siteCounter
                if isDisarmed funcId (NumberSpec (20000 + tag)) then false
                else
                    let siteId, liveArgs =
                        registerDeoptSite funcId (NumberSpec (20000 + tag)) enc catches gamma orig stats
                    let shl = freshInt "sl_shl"
                    stats.StringsSpecialized <- stats.StringsSpecialized + 1
                    stats.GuardsEmitted <- stats.GuardsEmitted + 2
                    let wrap innerRest =
                        emitStringHeader (CpsVar s) siteId liveArgs (fun _absStr len ->
                            CpsLetPrim(shl, CpsOp(IShl W32), [CpsVar len; CpsConst 3L],
                                CpsLetPrim(dst, CpsOp(IOr W32), [CpsVar shl; CpsConst Tag.Smi], innerRest)))
                    work.Push(SpecWrap(wrap, f0))
                    work.Push(SpecVisit(rest, enc, catches, gamma, f0))
                    true
            | _ -> false
        runStackSafeRewrite visit body

    { prog with Functions = prog.Functions |> List.map (fun f -> { f with Body = rewriteBody f.Body }) }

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

/// Box a raw 64-bit signed int (in [-2^31, 2^31 - 1]) into a tagged JS Value:
/// Smi `(raw << 3) | 1` when in 29-bit Smi range, else 16-byte HeapNumber.
let private emitBoxInt32OrFloat (dst: Ident) (rawVal: CpsValue) (rest: CpsExpr) : CpsExpr =
    let kJoin = freshId "K_bi" ValueKind.Value
    let biased = freshInt "bi_bias"
    let fits = freshInt "bi_fit"
    let shl = freshInt "bi_shl"
    let smi = freshId "bi_smi" ValueKind.Value
    let fbits = freshInt "bi_f"
    let fbox = freshId "bi_fb" ValueKind.Value
    CpsLetCont(kJoin, [dst], OneShot, rest,
        CpsLetPrim(biased, CpsOp(ISub W64), [rawVal; CpsConst -268435456L],
            CpsLetPrim(fits, CpsOp(ICmpU(W64, Le)), [CpsVar biased; CpsConst 536870911L],
                CpsIfRawBool(CpsVar fits,
                    CpsLetPrim(shl, CpsOp(IShl W32), [rawVal; CpsConst 3L],
                        CpsLetPrim(smi, CpsOp(IOr W32), [CpsVar shl; CpsConst Tag.Smi],
                            CpsAppCont(kJoin, [CpsVar smi]))),
                    CpsLetPrim(fbits, CpsIntrinsic FloatFromInt, [rawVal],
                        emitBoxFloat64 fbox (CpsVar fbits) (
                            CpsAppCont(kJoin, [CpsVar fbox])))))))

/// Exact tag of a raw value already proven to fit in signed 29-bit Smi.
let private emitTagProvenSmi (dst: Ident) (rawVal: CpsValue) (rest: CpsExpr) : CpsExpr =
    let shl = freshInt "ts_shl"
    CpsLetPrim(shl, CpsOp(IShl W32), [rawVal; CpsConst 3L],
        CpsLetPrim(dst, CpsOp(IOr W32), [CpsVar shl; CpsConst Tag.Smi], rest))

type private PhiKind =
    | PhiInt32
    | PhiFloat64

type private LazyBox =
    | LazySmi of rawVar: Ident
    | LazyInt32 of rawVar: Ident
    | LazyFloat64 of rawVar: Ident

let private isContUsedAsCatchOrCall (target: Ident) (root: CpsExpr) : bool =
    let st = Stack<CpsExpr>()
    st.Push root
    let mutable bad = false
    while not bad && st.Count > 0 do
        match st.Pop() with
        | CpsPushCatch (h, b) -> if h = target then bad <- true else st.Push b
        | CpsAppFun (_, _, k) | CpsAppFunIndirect (_, _, k)
        | CpsAppJsFun (_, _, k) | CpsAppJsFunIndirect (_, _, k)
        | CpsAppJsClosure (_, _, k) | CpsAppInternalClosure (_, _, k) ->
            if k = target then bad <- true
        | CpsLetVal (_, _, b) | CpsLetPrim (_, _, _, b) | CpsLetLoad (_, _, _, _, b)
        | CpsStore (_, _, _, b) | CpsLetAllocBox (_, _, b) | CpsLetLoadBox (_, _, b)
        | CpsStoreBox (_, _, b) | CpsLetMakeClosure (_, _, _, b) | CpsLetEnvGet (_, _, b)
        | CpsLetJsPropGet (_, _, _, b) | CpsJsPropSet (_, _, _, b)
        | CpsLetJsPropGetDyn (_, _, _, b) | CpsJsPropSetDyn (_, _, _, b)
        | CpsLetJsNewArray (_, _, b) | CpsLetFuncAddr (_, _, b) | CpsLetICGet (_, _, _, _, b)
        | CpsPopCatch b | CpsGuard (_, _, _, b) -> st.Push b
        | CpsLetCont (_, _, _, cb, b) -> st.Push b; st.Push cb
        | CpsIfRawBool (_, t, f) | CpsIfTaggedBool (_, t, f) -> st.Push f; st.Push t
        | CpsTry (b, cs, ca) ->
            st.Push b
            for _, _, h in cs do st.Push h
            ca |> Option.iter st.Push
        | CpsLetRec (fs, b) ->
            st.Push b
            for f in fs do st.Push f.Body
        | CpsAppCont _ | CpsThrow _ | CpsTransfer _ | CpsHalt _ -> ()
    bad

let private inferNumericParamKinds
    (kName: Ident)
    (pars: Ident list)
    (contBody: CpsExpr)
    (rest: CpsExpr)
    (typeFeedback: Map<Ident, int64>)
    (gamma: Map<Ident, SpecBinding>)
    (promotedOuter: Map<Ident, Map<int, PhiKind>>)
    : Map<int, PhiKind> =
    if pars.IsEmpty || isContUsedAsCatchOrCall kName contBody || isContUsedAsCatchOrCall kName rest then
        Map.empty
    else
        let arity = pars.Length
        let parIndex = Dictionary<Ident, int>()
        pars |> List.iteri (fun i p -> parIndex.[p] <- i)
        let badMask = Js.Compile.JsIRToHL.Feedback.TypeBitString ||| Js.Compile.JsIRToHL.Feedback.TypeBitOther
        let hasBad = Array.zeroCreate<bool> arity
        let hasFloat = Array.zeroCreate<bool> arity
        let hasNumUse = Array.zeroCreate<bool> arity
        let defKind = Dictionary<Ident, CpsPrim>()

        let noteOperand (v: CpsValue) (isFloatOp: bool) (isBadOp: bool) =
            match v with
            | CpsVar id ->
                match parIndex.TryGetValue id with
                | true, idx ->
                    if isBadOp then hasBad.[idx] <- true
                    elif isFloatOp then
                        hasFloat.[idx] <- true
                        hasNumUse.[idx] <- true
                    else
                        hasNumUse.[idx] <- true
                | false, _ -> ()
            | _ -> ()

        let scanExpr (root: CpsExpr) =
            let st = Stack<CpsExpr>()
            st.Push root
            while st.Count > 0 do
                match st.Pop() with
                | CpsLetPrim (dst, prim, args, b) ->
                    defKind.[dst] <- prim
                    let mask = tryReadTypeMask typeFeedback dst
                    let isBad = (mask &&& badMask) <> 0uy
                    if isNumberSpecPrim prim then
                        // Do not force read-only operands into PhiFloat64 just because the op result is float:
                        // back-edge assignment scanning promotes variables that actually receive float values.
                        for a in args do noteOperand a false isBad
                    else
                        // Non-numeric prim using a param forces conservative bail if it's a JS op/builtin
                        for a in args do
                            match a with
                            | CpsVar id ->
                                match parIndex.TryGetValue id with
                                | true, idx ->
                                    match prim with
                                    | CpsOp _ -> hasNumUse.[idx] <- true
                                    | CpsJsOp _ -> hasBad.[idx] <- true
                                    | _ -> ()
                                | false, _ -> ()
                            | _ -> ()
                    st.Push b
                | CpsLetJsPropGetDyn (_, arr, idxV, b) ->
                    // Array index used with dense speculation prefers Int32; receiver must not be promoted.
                    match arr with
                    | CpsVar id -> match parIndex.TryGetValue id with true, i -> hasBad.[i] <- true | _ -> ()
                    | _ -> ()
                    noteOperand idxV false false
                    st.Push b
                | CpsLetJsPropGet (_, o, _, b) | CpsLetICGet (_, o, _, _, b) ->
                    match o with
                    | CpsVar id -> match parIndex.TryGetValue id with true, i -> hasBad.[i] <- true | _ -> ()
                    | _ -> ()
                    st.Push b
                | CpsAppCont (tk, args) when tk = kName && args.Length = arity ->
                    args |> List.iteri (fun idx arg ->
                        match arg with
                        | CpsConst c ->
                            if (tryDecodeSmiConst (CpsConst c)).IsNone then
                                hasBad.[idx] <- true
                        | CpsVar v ->
                            if parIndex.TryGetValue v |> fst then
                                ()
                            else
                                match Map.tryFind v gamma with
                                | Some (UnboxedFloat64 _) -> hasFloat.[idx] <- true; hasNumUse.[idx] <- true
                                | Some (UnboxedInt32 _) -> hasNumUse.[idx] <- true
                                | Some (UnboxedBool _) -> hasBad.[idx] <- true
                                | None ->
                                    match defKind.TryGetValue v with
                                    | true, (CpsSemanticBuiltin { Domain = JavaScriptSemantics; Name = ("js_bitor" | "js_bitand" | "js_bitxor" | "js_shl" | "js_shr") }) ->
                                        hasNumUse.[idx] <- true
                                    | true, (CpsJsOp JsDiv) ->
                                        hasFloat.[idx] <- true
                                        hasNumUse.[idx] <- true
                                    | true, prim when isNumberSpecPrim prim ->
                                        let m = tryReadTypeMask typeFeedback v
                                        if (m &&& badMask) <> 0uy then hasBad.[idx] <- true
                                        elif (m &&& Js.Compile.JsIRToHL.Feedback.TypeBitFloat) <> 0uy then
                                            hasFloat.[idx] <- true
                                            hasNumUse.[idx] <- true
                                        else hasNumUse.[idx] <- true
                                    | _ ->
                                        // Unknown non-numeric producer (e.g. prop read, call, param) could still be a Smi/number on entry!
                                        // Only mark bad if it's a clearly non-numeric op.
                                        ()
                        | _ -> ())
                | CpsAppCont (tk, args) ->
                    match Map.tryFind tk promotedOuter with
                    | Some outerMap ->
                        args |> List.iteri (fun i arg ->
                            match arg, Map.tryFind i outerMap with
                            | CpsVar v, Some (PhiFloat64) ->
                                match parIndex.TryGetValue v with
                                | true, pidx -> hasFloat.[pidx] <- true; hasNumUse.[pidx] <- true
                                | false, _ -> ()
                            | CpsVar v, Some PhiInt32 ->
                                match parIndex.TryGetValue v with
                                | true, pidx -> hasNumUse.[pidx] <- true
                                | false, _ -> ()
                            | _ -> ())
                    | None -> ()
                | CpsLetVal (_, _, b) | CpsLetLoad (_, _, _, _, b) | CpsStore (_, _, _, b)
                | CpsLetAllocBox (_, _, b) | CpsLetLoadBox (_, _, b) | CpsStoreBox (_, _, b)
                | CpsLetMakeClosure (_, _, _, b) | CpsLetEnvGet (_, _, b)
                | CpsJsPropSet (_, _, _, b) | CpsJsPropSetDyn (_, _, _, b)
                | CpsLetJsNewArray (_, _, b) | CpsLetFuncAddr (_, _, b)
                | CpsPushCatch (_, b) | CpsPopCatch b | CpsGuard (_, _, _, b) -> st.Push b
                | CpsLetCont (_, _, _, cb, b) -> st.Push b; st.Push cb
                | CpsIfRawBool (_, t, f) | CpsIfTaggedBool (_, t, f) -> st.Push f; st.Push t
                | CpsTry (b, cs, ca) ->
                    st.Push b
                    for _, _, h in cs do st.Push h
                    ca |> Option.iter st.Push
                | CpsLetRec (fs, b) ->
                    st.Push b
                    for f in fs do st.Push f.Body
                | _ -> ()

        scanExpr contBody
        scanExpr rest
        let mutable result = Map.empty<int, PhiKind>
        for i = 0 to arity - 1 do
            if not hasBad.[i] && hasNumUse.[i] then
                let pk =
                    if hasFloat.[i] then PhiFloat64
                    else PhiInt32
                result <- Map.add i pk result
        result

/// Rewrite `CpsJsOp` arithmetic/comparisons and JS bitwise builtins into Smi-guarded generic
/// `CpsOp` (`IAdd`, `ISub`, `IMul`, `IAnd`, `IOr`, `IXor`, `IShl`, `IShr`, `ICmp`) OR
/// unboxed IEEE-754 `Float64` (`FloatAdd`/`FloatSub`/`FloatMul`/`FloatDiv`) when BaselineV4
/// observed `TypeBitFloat` (or `JsDiv`), skipping sites that observed `String`/`Other`.
/// Also promotes numeric parameters of non-escaping `OneShot` `CpsLetCont`s (loop headers
/// and branch joins) to unboxed `ValueKind.Int` params with lazy boxing at escape uses.
let speculateNumbersWithFeedback (funcId: int) (typeFeedback: Map<Ident, int64>) (prog: CpsProgram) (stats: SpecStats) : CpsProgram =
    let mutable siteCounter = 0

    let materializeOne (id: Ident) (lb: LazyBox) (k: Ident -> CpsExpr) : CpsExpr =
        let boxed = freshId (Ident.name id + "_bx") ValueKind.Value
        match lb with
        | LazySmi rv -> emitTagProvenSmi boxed (CpsVar rv) (k boxed)
        | LazyInt32 rv -> emitBoxInt32OrFloat boxed (CpsVar rv) (k boxed)
        | LazyFloat64 rv -> emitBoxFloat64 boxed (CpsVar rv) (k boxed)

    let materializeVals (lazyBox: Map<Ident, LazyBox>) (vs: CpsValue list) (k: CpsValue list -> CpsExpr) : CpsExpr =
        let needed = ResizeArray<Ident * LazyBox>()
        let seen = HashSet<Ident>()
        for v in vs do
            match v with
            | CpsVar id when seen.Add id ->
                match Map.tryFind id lazyBox with
                | Some lb -> needed.Add(id, lb)
                | None -> ()
            | _ -> ()
        if needed.Count = 0 then k vs
        else
            let subst = Dictionary<Ident, Ident>()
            let rec build i =
                if i = needed.Count then
                    let vs' = vs |> List.map (function CpsVar id -> (match subst.TryGetValue id with true, nb -> CpsVar nb | _ -> CpsVar id) | c -> c)
                    k vs'
                else
                    let id, lb = needed.[i]
                    materializeOne id lb (fun nb -> subst.[id] <- nb; build (i + 1))
            build 0

    let materializeSingle (lazyBox: Map<Ident, LazyBox>) (v: CpsValue) (k: CpsValue -> CpsExpr) : CpsExpr =
        materializeVals lazyBox [v] (function [v'] -> k v' | _ -> k v)

    let wrapBoxSmiWithOverflowGuard (dst: Ident) (rawVal: CpsValue) (siteId: int) (liveArgs: CpsValue list) (rest: CpsExpr) : CpsExpr =
        let biased = freshInt "n_bias"
        let fits = freshInt "n_fit"
        stats.GuardsEmitted <- stats.GuardsEmitted + 1
        CpsLetPrim(biased, CpsOp(ISub W64), [rawVal; CpsConst -268435456L],
            CpsLetPrim(fits, CpsOp(ICmpU(W64, Le)), [CpsVar biased; CpsConst 536870911L],
                CpsGuard(CpsVar fits, siteId, liveArgs, rest)))

    // Pre-existing guards/transfers (from speculateInline/speculateProps/speculateArrays/OSR)
    // may reference variables that `speculateNumbers` promoted to unboxed `Int32`/`Float64`/`Bool`.
    // Clone the TransferSite with Box* adjustments so ZERO boxing occurs in hot loops
    // and shared siteIds remain untouched.
    let adaptTransferSite
        (gamma: Map<Ident, SpecBinding>)
        (lazyBox: Map<Ident, LazyBox>)
        (sid: int)
        (la: CpsValue list)
        (rebuild: int -> CpsValue list -> CpsExpr)
        : CpsExpr =
        let needsAdapt =
            la |> List.exists (function
                | CpsVar id -> Map.containsKey id gamma
                | _ -> false)
        if not needsAdapt then
            rebuild sid la
        else
            match tryGetSite sid with
            | Some origSite when origSite.Slots.Length = la.Length ->
                let newSlots = Array.copy origSite.Slots
                let newLa =
                    List.mapi (fun i v ->
                        match v with
                        | CpsVar id ->
                            match Map.tryFind id gamma with
                            | Some (UnboxedInt32 rv) ->
                                newSlots.[i] <- { newSlots.[i] with SourceKind = ValueKind.Int; BoxMode = BoxJsInt }
                                CpsVar rv
                            | Some (UnboxedFloat64 rv) ->
                                newSlots.[i] <- { newSlots.[i] with SourceKind = ValueKind.Int; BoxMode = BoxFloat64 }
                                CpsVar rv
                            | Some (UnboxedBool rv) ->
                                newSlots.[i] <- { newSlots.[i] with SourceKind = ValueKind.Int; BoxMode = BoxBool }
                                CpsVar rv
                            | None -> v
                        | _ -> v) la
                let newSid = allocSiteId ()
                let clonedSite : TransferSite =
                    { origSite with
                        SiteId = newSid
                        Slots = newSlots
                        CompiledAddr = 0L
                        HitCount = 0L }
                registerSite clonedSite |> ignore
                stats.SitesRegistered <- stats.SitesRegistered + 1
                rebuild newSid newLa
            | _ ->
                materializeVals lazyBox la (fun la' -> rebuild sid la')

    let rec rewrite
        (enc: EnclosingCont list)
        (catches: Ident list)
        (gamma: Map<Ident, SpecBinding>)
        (lazyBox: Map<Ident, LazyBox>)
        (promoted: Map<Ident, Map<int, PhiKind>>)
        (expr: CpsExpr)
        : CpsExpr =
        let go e = rewrite enc catches gamma lazyBox promoted e
        match expr with
        // Promote numeric parameters of non-escaping OneShot CpsLetCont (loops & branch joins)
        | CpsLetCont (kName, pars, OneShot, contBody, rest) ->
            let origEnc = { Name = kName; Params = pars; Kind = OneShot; Body = contBody } :: enc
            let phiMap = inferNumericParamKinds kName pars contBody rest typeFeedback gamma promoted
            if Map.isEmpty phiMap then
                let cb' = rewrite origEnc catches gamma lazyBox promoted contBody
                let r' = rewrite origEnc catches gamma lazyBox promoted rest
                CpsLetCont(kName, pars, OneShot, cb', r')
            else
                siteCounter <- siteCounter + 1
                let tag = siteCounter
                if isDisarmed funcId (LoopPhiSpec tag) then
                    let cb' = rewrite origEnc catches gamma lazyBox promoted contBody
                    let r' = rewrite origEnc catches gamma lazyBox promoted rest
                    CpsLetCont(kName, pars, OneShot, cb', r')
                else
                    let mutable gammaBody = gamma
                    let mutable lazyBody = lazyBox
                    let mutable newPars = []
                    pars |> List.iteri (fun i p ->
                        match Map.tryFind i phiMap with
                        | Some PhiInt32 ->
                            let rp = freshInt (Ident.name p + "_ri")
                            newPars <- rp :: newPars
                            gammaBody <- Map.add p (UnboxedInt32 rp) gammaBody
                            // Always materialize PhiInt32 via LazyInt32 (emitBoxInt32OrFloat) on escape:
                            // zero cost inside loops, and sound when 32-bit `| 0` values flow through branch joins!
                            lazyBody <- Map.add p (LazyInt32 rp) lazyBody
                            stats.LoopPhisUnboxed <- stats.LoopPhisUnboxed + 1
                        | Some PhiFloat64 ->
                            let rp = freshInt (Ident.name p + "_rf")
                            newPars <- rp :: newPars
                            gammaBody <- Map.add p (UnboxedFloat64 rp) gammaBody
                            lazyBody <- Map.add p (LazyFloat64 rp) lazyBody
                            stats.LoopPhisUnboxed <- stats.LoopPhisUnboxed + 1
                        | None ->
                            newPars <- p :: newPars)
                    let promoted' = Map.add kName phiMap promoted
                    // Keep origEnc pointing at the ORIGINAL boxed CpsLetCont so deopts stay Γ = ∅!
                    let cb' = rewrite origEnc catches gammaBody lazyBody promoted' contBody
                    let r' = rewrite origEnc catches gamma lazyBox promoted' rest
                    CpsLetCont(kName, List.rev newPars, OneShot, cb', r')

        | CpsLetCont (kName, pars, Escaping, contBody, rest) ->
            let cb' = rewrite enc catches gamma lazyBox promoted contBody
            let r' = rewrite enc catches gamma lazyBox promoted rest
            CpsLetCont(kName, pars, Escaping, cb', r')

        | CpsAppCont (kName, args) ->
            match Map.tryFind kName promoted with
            | Some phiMap when not (Map.isEmpty phiMap) ->
                siteCounter <- siteCounter + 1
                let tag = siteCounter
                let mutable lazySiteId : int option = None
                let mutable lazyLiveArgs : CpsValue list = []
                let getDeoptSite () =
                    match lazySiteId with
                    | Some sid -> sid, lazyLiveArgs
                    | None ->
                        let sid, la = registerDeoptSite funcId (LoopPhiSpec tag) enc catches gamma expr stats
                        lazySiteId <- Some sid
                        lazyLiveArgs <- la
                        sid, la
                let rec buildArgs i remaining acc =
                    match remaining with
                    | [] -> CpsAppCont(kName, List.rev acc)
                    | arg :: tl ->
                        match Map.tryFind i phiMap with
                        | Some PhiInt32 ->
                            match tryDecodeSmiConst arg, arg with
                            | Some n, _ -> buildArgs (i + 1) tl (CpsConst n :: acc)
                            | None, CpsVar id ->
                                match Map.tryFind id gamma with
                                | Some (UnboxedInt32 rv) -> buildArgs (i + 1) tl (CpsVar rv :: acc)
                                | _ ->
                                    let sid, la = getDeoptSite ()
                                    let msk = freshInt "lp_msk"
                                    let ok = freshInt "lp_ok"
                                    let raw = freshInt "lp_raw"
                                    stats.GuardsEmitted <- stats.GuardsEmitted + 1
                                    CpsLetPrim(msk, CpsOp(IAnd W64), [arg; CpsConst Tag.Mask],
                                        CpsLetPrim(ok, CpsOp(ICmp(W64, Eq)), [CpsVar msk; CpsConst Tag.Smi],
                                            CpsGuard(CpsVar ok, sid, la,
                                                emitSmiUnbox64 raw arg (buildArgs (i + 1) tl (CpsVar raw :: acc)))))
                            | None, _ ->
                                let sid, la = getDeoptSite ()
                                let msk = freshInt "lp_msk"
                                let ok = freshInt "lp_ok"
                                let raw = freshInt "lp_raw"
                                stats.GuardsEmitted <- stats.GuardsEmitted + 1
                                CpsLetPrim(msk, CpsOp(IAnd W64), [arg; CpsConst Tag.Mask],
                                    CpsLetPrim(ok, CpsOp(ICmp(W64, Eq)), [CpsVar msk; CpsConst Tag.Smi],
                                        CpsGuard(CpsVar ok, sid, la,
                                            emitSmiUnbox64 raw arg (buildArgs (i + 1) tl (CpsVar raw :: acc)))))
                        | Some PhiFloat64 ->
                            match tryDecodeSmiConst arg, arg with
                            | Some n, _ ->
                                let rf = freshInt "lf_cst"
                                CpsLetPrim(rf, CpsIntrinsic FloatFromInt, [CpsConst n], buildArgs (i + 1) tl (CpsVar rf :: acc))
                            | None, CpsVar id ->
                                match Map.tryFind id gamma with
                                | Some (UnboxedFloat64 rv) -> buildArgs (i + 1) tl (CpsVar rv :: acc)
                                | Some (UnboxedInt32 rv) ->
                                    let rf = freshInt "lf_fi"
                                    CpsLetPrim(rf, CpsIntrinsic FloatFromInt, [CpsVar rv], buildArgs (i + 1) tl (CpsVar rf :: acc))
                                | _ ->
                                    let sid, la = getDeoptSite ()
                                    emitGuardToFloat64 arg gamma sid la stats (fun fv _ -> buildArgs (i + 1) tl (fv :: acc))
                            | None, _ ->
                                let sid, la = getDeoptSite ()
                                emitGuardToFloat64 arg gamma sid la stats (fun fv _ -> buildArgs (i + 1) tl (fv :: acc))
                        | None ->
                            materializeSingle lazyBox arg (fun av -> buildArgs (i + 1) tl (av :: acc))
                buildArgs 0 args []
            | _ ->
                materializeVals lazyBox args (fun args' -> CpsAppCont(kName, args'))

        | CpsIfTaggedBool (CpsVar id, t, f) ->
            match Map.tryFind id gamma with
            | Some (UnboxedBool rawCmp) ->
                CpsIfRawBool(CpsVar rawCmp, go t, go f)
            | _ ->
                materializeSingle lazyBox (CpsVar id) (fun c' -> CpsIfTaggedBool(c', go t, go f))
        | CpsIfTaggedBool (c, t, f) ->
            materializeSingle lazyBox c (fun c' -> CpsIfTaggedBool(c', go t, go f))
        | CpsIfRawBool (c, t, f) ->
            CpsIfRawBool(c, go t, go f)

        // Fast path: `to_numeric(x)` emitted by `i++` / `++i` is an identity on already-unboxed numbers!
        | CpsLetPrim (dst, CpsSemanticBuiltin { Domain = JavaScriptSemantics; Name = "to_numeric" }, [a], rest) ->
            match tryDecodeSmiConst a, a with
            | Some _, _ -> CpsLetVal(dst, a, go rest)
            | None, CpsVar id ->
                match Map.tryFind id gamma with
                | Some (UnboxedInt32 rv) ->
                    rewrite enc catches (Map.add dst (UnboxedInt32 rv) gamma) (Map.add dst (LazyInt32 rv) lazyBox) promoted rest
                | Some (UnboxedFloat64 rv) ->
                    rewrite enc catches (Map.add dst (UnboxedFloat64 rv) gamma) (Map.add dst (LazyFloat64 rv) lazyBox) promoted rest
                | _ ->
                    materializeSingle lazyBox a (fun a' -> CpsLetPrim(dst, jsPrim "to_numeric", [a'], go rest))
            | None, _ ->
                materializeSingle lazyBox a (fun a' -> CpsLetPrim(dst, jsPrim "to_numeric", [a'], go rest))

        // Fast path: eliminate Smi tag-check + unbox roundtrip emitted by SpeculateArrays/SpeculateStrings
        // when the index is already an UnboxedInt32 in lexical Γ (e.g. `arr[i & 7]`).
        // Sound because the immediately following `ICmpU(W64, Lt)(idxRaw, smallLen)` rejects negative & OOB ints.
        | CpsLetPrim (m, CpsOp (IAnd W64), [CpsVar id; CpsConst tm],
            CpsLetPrim (ok, CpsOp (ICmp (W64, Eq)), [CpsVar m2; CpsConst ts],
                CpsGuard (CpsVar ok2, _siteId, _liveArgs,
                    CpsLetPrim (shl, CpsOp (IShl W64), [CpsVar id2; CpsConst 32L],
                        CpsLetPrim (idxRaw, CpsOp (IShr W64), [CpsVar shl2; CpsConst 35L],
                            (CpsLetPrim (_, CpsOp (ICmpU (W64, Lt)), [CpsVar idxRaw2; _], CpsGuard _) as afterUnbox))))))
            when tm = Tag.Mask && ts = Tag.Smi && m = m2 && ok = ok2 && id = id2 && shl = shl2 && idxRaw = idxRaw2
                 && (match Map.tryFind id gamma with Some (UnboxedInt32 _) -> true | _ -> false) ->
            match Map.tryFind id gamma with
            | Some (UnboxedInt32 rv) ->
                CpsLetVal(idxRaw, CpsVar rv, rewrite enc catches gamma lazyBox promoted afterUnbox)
            | _ -> failwith "unreachable"

        // Pattern: `(a + b) | 0` or `(a - b) | 0` -> exact W32 wrapping + sign-ext, ZERO in-loop overflow guard!
        | CpsLetPrim (tmp, CpsJsOp (JsAdd | JsSub as jop), [a; b],
            CpsLetPrim (dst, CpsSemanticBuiltin { Domain = JavaScriptSemantics; Name = "js_bitor" }, [CpsVar tmp2; CpsConst z], rest))
            when tmp = tmp2 && tryDecodeSmiConst (CpsConst z) = Some 0L ->
            siteCounter <- siteCounter + 1
            let tag = siteCounter
            if isDisarmed funcId (NumberSpec tag) then
                materializeVals lazyBox [a; b] (function
                    | [a'; b'] -> CpsLetPrim(tmp, CpsJsOp jop, [a'; b'], CpsLetPrim(dst, jsPrim "js_bitor", [CpsVar tmp; CpsConst z], go rest))
                    | _ -> expr)
            else
                let siteId, liveArgs = registerDeoptSite funcId (NumberSpec tag) enc catches gamma expr stats
                let raw32 = freshInt "n_w32"
                let raw64 = freshInt "n_w64"
                let op = match jop with JsAdd -> IAdd W32 | _ -> ISub W32
                let ensureRaw v g k =
                    match tryDecodeSmiConst v, v with
                    | Some n, _ -> k (CpsConst n) g
                    | None, CpsVar id ->
                        match Map.tryFind id g with
                        | Some (UnboxedInt32 rv) -> k (CpsVar rv) g
                        | Some (UnboxedFloat64 _ | UnboxedBool _) ->
                            materializeSingle lazyBox v (fun v' ->
                                let msk = freshInt "n_msk"
                                let ok = freshInt "n_ok"
                                let raw = freshInt "n_raw"
                                stats.GuardsEmitted <- stats.GuardsEmitted + 1
                                CpsLetPrim(msk, CpsOp(IAnd W64), [v'; CpsConst Tag.Mask],
                                    CpsLetPrim(ok, CpsOp(ICmp(W64, Eq)), [CpsVar msk; CpsConst Tag.Smi],
                                        CpsGuard(CpsVar ok, siteId, liveArgs,
                                            emitSmiUnbox64 raw v' (k (CpsVar raw) g)))))
                        | _ ->
                            let msk = freshInt "n_msk"
                            let ok = freshInt "n_ok"
                            let raw = freshInt "n_raw"
                            stats.GuardsEmitted <- stats.GuardsEmitted + 1
                            CpsLetPrim(msk, CpsOp(IAnd W64), [v; CpsConst Tag.Mask],
                                CpsLetPrim(ok, CpsOp(ICmp(W64, Eq)), [CpsVar msk; CpsConst Tag.Smi],
                                    CpsGuard(CpsVar ok, siteId, liveArgs,
                                        emitSmiUnbox64 raw v (k (CpsVar raw) (Map.add id (UnboxedInt32 raw) g)))))
                    | None, _ ->
                        let msk = freshInt "n_msk"
                        let ok = freshInt "n_ok"
                        let raw = freshInt "n_raw"
                        stats.GuardsEmitted <- stats.GuardsEmitted + 1
                        CpsLetPrim(msk, CpsOp(IAnd W64), [v; CpsConst Tag.Mask],
                            CpsLetPrim(ok, CpsOp(ICmp(W64, Eq)), [CpsVar msk; CpsConst Tag.Smi],
                                CpsGuard(CpsVar ok, siteId, liveArgs,
                                    emitSmiUnbox64 raw v (k (CpsVar raw) g))))
                stats.NumbersSpecialized <- stats.NumbersSpecialized + 2
                ensureRaw a gamma (fun ra g1 ->
                    ensureRaw b g1 (fun rb g2 ->
                        let gAfter = Map.add dst (UnboxedInt32 raw64) g2
                        let lazyAfter = Map.add dst (LazyInt32 raw64) lazyBox
                        CpsLetPrim(raw32, CpsOp op, [ra; rb],
                            emitSignExt32To64 raw64 (CpsVar raw32) (
                                rewrite enc catches gAfter lazyAfter promoted rest))))

        | CpsLetPrim (dst, prim, [a; b], rest) when isNumberSpecPrim prim ->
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
                materializeVals lazyBox [a; b] (function [a'; b'] -> CpsLetPrim(dst, prim, [a'; b'], go rest) | _ -> expr)
            elif isDisarmed funcId (NumberSpec tag) then
                materializeVals lazyBox [a; b] (function [a'; b'] -> CpsLetPrim(dst, prim, [a'; b'], go rest) | _ -> expr)
            elif isFloatOp then
                let siteId, liveArgs = registerDeoptSite funcId (NumberSpec tag) enc catches gamma expr stats
                stats.FloatsSpecialized <- stats.FloatsSpecialized + 1
                let fintr =
                    match prim with
                    | CpsJsOp JsAdd -> FloatAdd
                    | CpsJsOp JsSub -> FloatSub
                    | CpsJsOp JsMul -> FloatMul
                    | _ -> FloatDiv
                let rawRes = freshInt "f_res"
                // LAZY FLOAT64 BOXING: do NOT emit AllocBytes(16) here — only at boxed escape uses!
                emitGuardToFloat64 a gamma siteId liveArgs stats (fun fa g1 ->
                    emitGuardToFloat64 b g1 siteId liveArgs stats (fun fb g2 ->
                        let gAfter = Map.add dst (UnboxedFloat64 rawRes) g2
                        let lazyAfter = Map.add dst (LazyFloat64 rawRes) lazyBox
                        CpsLetPrim(rawRes, CpsIntrinsic fintr, [fa; fb],
                            rewrite enc catches gAfter lazyAfter promoted rest)))
            else
                let siteId, liveArgs = registerDeoptSite funcId (NumberSpec tag) enc catches gamma expr stats
                let ensureRaw v g k =
                    match tryDecodeSmiConst v, v with
                    | Some n, _ -> k (CpsConst n) g
                    | None, CpsVar id ->
                        match Map.tryFind id g with
                        | Some (UnboxedInt32 rv) -> k (CpsVar rv) g
                        | Some (UnboxedFloat64 _ | UnboxedBool _) ->
                            materializeSingle lazyBox v (fun v' ->
                                let msk = freshInt "n_msk"
                                let ok = freshInt "n_ok"
                                let raw = freshInt "n_raw"
                                stats.GuardsEmitted <- stats.GuardsEmitted + 1
                                CpsLetPrim(msk, CpsOp(IAnd W64), [v'; CpsConst Tag.Mask],
                                    CpsLetPrim(ok, CpsOp(ICmp(W64, Eq)), [CpsVar msk; CpsConst Tag.Smi],
                                        CpsGuard(CpsVar ok, siteId, liveArgs,
                                            emitSmiUnbox64 raw v' (k (CpsVar raw) g)))))
                        | _ ->
                            let msk = freshInt "n_msk"
                            let ok = freshInt "n_ok"
                            let raw = freshInt "n_raw"
                            stats.GuardsEmitted <- stats.GuardsEmitted + 1
                            CpsLetPrim(msk, CpsOp(IAnd W64), [v; CpsConst Tag.Mask],
                                CpsLetPrim(ok, CpsOp(ICmp(W64, Eq)), [CpsVar msk; CpsConst Tag.Smi],
                                    CpsGuard(CpsVar ok, siteId, liveArgs,
                                        emitSmiUnbox64 raw v (k (CpsVar raw) (Map.add id (UnboxedInt32 raw) g)))))
                    | None, _ ->
                        let msk = freshInt "n_msk"
                        let ok = freshInt "n_ok"
                        let raw = freshInt "n_raw"
                        stats.GuardsEmitted <- stats.GuardsEmitted + 1
                        CpsLetPrim(msk, CpsOp(IAnd W64), [v; CpsConst Tag.Mask],
                            CpsLetPrim(ok, CpsOp(ICmp(W64, Eq)), [CpsVar msk; CpsConst Tag.Smi],
                                CpsGuard(CpsVar ok, siteId, liveArgs,
                                    emitSmiUnbox64 raw v (k (CpsVar raw) g))))
                match prim with
                | CpsJsOp JsDiv ->
                    materializeVals lazyBox [a; b] (function [a'; b'] -> CpsLetPrim(dst, prim, [a'; b'], go rest) | _ -> expr)
                | CpsJsOp (JsAdd | JsSub | JsMul as jop) ->
                    stats.NumbersSpecialized <- stats.NumbersSpecialized + 1
                    let rawRes = freshInt "n_res"
                    let op = match jop with JsAdd -> IAdd W64 | JsSub -> ISub W64 | _ -> IMul W64
                    ensureRaw a gamma (fun ra g1 ->
                        ensureRaw b g1 (fun rb g2 ->
                            let gAfter = Map.add dst (UnboxedInt32 rawRes) g2
                            let lazyAfter = Map.add dst (LazySmi rawRes) lazyBox
                            CpsLetPrim(rawRes, CpsOp op, [ra; rb],
                                wrapBoxSmiWithOverflowGuard dst (CpsVar rawRes) siteId liveArgs (
                                    rewrite enc catches gAfter lazyAfter promoted rest))))
                | CpsJsOp (JsLt | JsLe | JsGt | JsGe | JsStrictEq | JsStrictNe | JsEq | JsNe as jop) ->
                    stats.NumbersSpecialized <- stats.NumbersSpecialized + 1
                    let cmpOp =
                        match jop with
                        | JsLt -> Lt | JsLe -> Le | JsGt -> Gt | JsGe -> Ge
                        | JsStrictEq | JsEq -> Eq | _ -> Ne
                    let rawCmp = freshInt "n_cmp"
                    ensureRaw a gamma (fun ra g1 ->
                        ensureRaw b g1 (fun rb g2 ->
                            let gAfter = Map.add dst (UnboxedBool rawCmp) g2
                            CpsLetPrim(rawCmp, CpsOp(ICmp(W64, cmpOp)), [ra; rb],
                                CpsLetPrim(dst, CpsOp(IOr W64), [CpsVar rawCmp; CpsConst Tag.False],
                                    rewrite enc catches gAfter lazyBox promoted rest))))
                | CpsSemanticBuiltin { Name = bname } ->
                    stats.NumbersSpecialized <- stats.NumbersSpecialized + 1
                    let bitOp =
                        match bname with
                        | "js_bitand" -> IAnd W32 | "js_bitor" -> IOr W32
                        | "js_bitxor" -> IXor W32 | "js_shl" -> IShl W32 | _ -> IShr W32
                    let raw32 = freshInt "n_bit"
                    let raw64 = freshInt "n_b64"
                    ensureRaw a gamma (fun ra g1 ->
                        ensureRaw b g1 (fun rb g2 ->
                            let gAfter = Map.add dst (UnboxedInt32 raw64) g2
                            let lazyAfter = Map.add dst (LazyInt32 raw64) lazyBox
                            CpsLetPrim(raw32, CpsOp bitOp, [ra; rb],
                                emitSignExt32To64 raw64 (CpsVar raw32) (
                                    rewrite enc catches gAfter lazyAfter promoted rest))))
                | _ ->
                    materializeVals lazyBox [a; b] (function [a'; b'] -> CpsLetPrim(dst, prim, [a'; b'], go rest) | _ -> expr)

        // Materialize lazy-boxed values at any escaping/boxed consumer
        | CpsLetVal (v, rhs, b) -> materializeSingle lazyBox rhs (fun r' -> CpsLetVal(v, r', go b))
        | CpsLetPrim (v, prim, args, b) -> materializeVals lazyBox args (fun as' -> CpsLetPrim(v, prim, as', go b))
        | CpsLetLoad (v, w, k, ptr, b) -> materializeSingle lazyBox ptr (fun p' -> CpsLetLoad(v, w, k, p', go b))
        | CpsStore (w, ptr, v, b) -> materializeVals lazyBox [ptr; v] (function [p'; v'] -> CpsStore(w, p', v', go b) | _ -> expr)
        | CpsLetAllocBox (v, init, b) -> materializeSingle lazyBox init (fun i' -> CpsLetAllocBox(v, i', go b))
        | CpsLetLoadBox (v, bx, b) -> materializeSingle lazyBox bx (fun b' -> CpsLetLoadBox(v, b', go b))
        | CpsStoreBox (bx, v, b) -> materializeVals lazyBox [bx; v] (function [b'; v'] -> CpsStoreBox(b', v', go b) | _ -> expr)
        | CpsLetMakeClosure (v, fn, caps, b) -> materializeVals lazyBox caps (fun cs' -> CpsLetMakeClosure(v, fn, cs', go b))
        | CpsLetEnvGet (v, slot, b) -> CpsLetEnvGet(v, slot, go b)
        | CpsLetJsPropGet (v, o, p, b) -> materializeSingle lazyBox o (fun o' -> CpsLetJsPropGet(v, o', p, go b))
        | CpsJsPropSet (o, p, v, b) -> materializeVals lazyBox [o; v] (function [o'; v'] -> CpsJsPropSet(o', p, v', go b) | _ -> expr)
        | CpsLetJsPropGetDyn (v, o, k, b) -> materializeVals lazyBox [o; k] (function [o'; k'] -> CpsLetJsPropGetDyn(v, o', k', go b) | _ -> expr)
        | CpsJsPropSetDyn (o, k, v, b) -> materializeVals lazyBox [o; k; v] (function [o'; k'; v'] -> CpsJsPropSetDyn(o', k', v', go b) | _ -> expr)
        | CpsLetJsNewArray (v, es, b) -> materializeVals lazyBox es (fun es' -> CpsLetJsNewArray(v, es', go b))
        | CpsLetFuncAddr (v, fn, b) -> CpsLetFuncAddr(v, fn, go b)
        | CpsLetICGet (v, o, ph, addr, b) -> materializeSingle lazyBox o (fun o' -> CpsLetICGet(v, o', ph, addr, go b))
        | CpsPushCatch (h, b) -> CpsPushCatch(h, rewrite enc (h :: catches) gamma lazyBox promoted b)
        | CpsPopCatch b ->
            let catches' = match catches with _ :: t -> t | [] -> []
            CpsPopCatch(rewrite enc catches' gamma lazyBox promoted b)
        | CpsGuard (c, sid, la, b) ->
            adaptTransferSite gamma lazyBox sid la (fun sid' la' -> CpsGuard(c, sid', la', go b))
        | CpsTransfer (sid, la) ->
            adaptTransferSite gamma lazyBox sid la (fun sid' la' -> CpsTransfer(sid', la'))
        | CpsHalt v -> materializeSingle lazyBox v CpsHalt
        | CpsThrow (t, ps) -> materializeVals lazyBox ps (fun ps' -> CpsThrow(t, ps'))
        | CpsAppFun (fn, args, k) -> materializeVals lazyBox args (fun as' -> CpsAppFun(fn, as', k))
        | CpsAppFunIndirect (a, args, k) -> materializeVals lazyBox (a :: args) (function a' :: as' -> CpsAppFunIndirect(a', as', k) | _ -> expr)
        | CpsAppJsFun (fn, args, k) -> materializeVals lazyBox args (fun as' -> CpsAppJsFun(fn, as', k))
        | CpsAppJsFunIndirect (a, args, k) -> materializeVals lazyBox (a :: args) (function a' :: as' -> CpsAppJsFunIndirect(a', as', k) | _ -> expr)
        | CpsAppJsClosure (cl, args, k) -> materializeVals lazyBox (cl :: args) (function cl' :: as' -> CpsAppJsClosure(cl', as', k) | _ -> expr)
        | CpsAppInternalClosure (cl, args, k) -> materializeVals lazyBox (cl :: args) (function cl' :: as' -> CpsAppInternalClosure(cl', as', k) | _ -> expr)
        | CpsTry (b, cs, ca) ->
            CpsTry(go b, cs |> List.map (fun (t, ps, cb) -> t, ps, go cb), ca |> Option.map go)
        | CpsLetRec (fs, b) ->
            CpsLetRec(fs |> List.map (fun f -> { f with Body = rewrite [] [] Map.empty Map.empty Map.empty f.Body }), go b)

    { prog with Functions = prog.Functions |> List.map (fun f -> { f with Body = rewrite [] [] Map.empty Map.empty Map.empty f.Body }) }

let speculateNumbers (funcId: int) (prog: CpsProgram) (stats: SpecStats) : CpsProgram =
    speculateNumbersWithFeedback funcId Map.empty prog stats

// ============================================================================
// Combined speculation pipeline
// ============================================================================

/// Run all lexical-Γ speculation passes in optimal order:
///   `speculateInline` -> `speculatePropsWithWriteFeedback` -> `speculateArraysWithFeedback` -> `speculateStrings` -> `speculateNumbersWithFeedback`.
let speculateProgramWithAllFeedback
    (funcId: int)
    (callFeedback: Map<Ident, int * Js.Compile.JsIR.FuncDef>)
    (typeFeedback: Map<Ident, int64>)
    (arrayFeedback: Map<Ident, int64>)
    (writeFeedback: Map<string * string, int64>)
    (lowerCallee: Js.Compile.JsIR.FuncDef -> Result<CpsFunDef, string>)
    (prog: CpsProgram)
    : CpsProgram * SpecStats =
    let stats = emptyStats ()
    let p1 = speculateInline funcId callFeedback lowerCallee prog stats
    let p2 = speculatePropsWithWriteFeedback funcId writeFeedback p1 stats
    let p3 = speculateArraysWithFeedback funcId arrayFeedback p2 stats
    let p4 = speculateStrings funcId p3 stats
    let p5 = speculateNumbersWithFeedback funcId typeFeedback p4 stats
    p5, stats

let speculateProgramWithFeedback
    (funcId: int)
    (callFeedback: Map<Ident, int * Js.Compile.JsIR.FuncDef>)
    (typeFeedback: Map<Ident, int64>)
    (arrayFeedback: Map<Ident, int64>)
    (lowerCallee: Js.Compile.JsIR.FuncDef -> Result<CpsFunDef, string>)
    (prog: CpsProgram)
    : CpsProgram * SpecStats =
    speculateProgramWithAllFeedback funcId callFeedback typeFeedback arrayFeedback Map.empty lowerCallee prog

let speculateProgram
    (funcId: int)
    (callFeedback: Map<Ident, int * Js.Compile.JsIR.FuncDef>)
    (lowerCallee: Js.Compile.JsIR.FuncDef -> Result<CpsFunDef, string>)
    (prog: CpsProgram)
    : CpsProgram * SpecStats =
    speculateProgramWithFeedback funcId callFeedback Map.empty Map.empty lowerCallee prog
