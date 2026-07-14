/// CPS readoff: walk the dominator tree over an SSA CFG and emit CpsConvert.CpsExpr.
/// Blocks → CpsLetCont, phis → params, edges → CpsAppCont.
/// Children in the dom tree are nested inside their dominator's CpsLetCont.
module Js.IR.CpsEmit

open Js.IR.Types
open Js.IR.Ident
open Js.IR.CfgIR
open Js.IR.SSA
open Js.IR.Dominators
open Js.IR.CpsConvert
open Js.IR.FrameState
open Js.IR.SemanticDomains

// ============================================================================
// Name generation for continuations
// ============================================================================

type private CpsGen() =
    let mutable counter = 0
    member _.Counter = counter
    member _.Fresh(prefix: string) : Ident =
        counter <- counter + 1
        Ident.gen (prefix + "_" + string counter)

// ============================================================================
// Atom → CpsValue conversion
// ============================================================================

let mutable allocPermanentString: (string -> int64) = fun _ -> Tag.Undefined
let mutable allocPermanentNumber: (float -> int64) = fun _ -> Tag.Undefined

let private smiBits (n: int64) : int64 =
    (n <<< 3) ||| Tag.Smi

let private floatToSmiConst (f: float) : int64 option =
    if System.Double.IsFinite f then
        let i = int64 f
        if double i = f && i >= -268435456L && i <= 268435455L then
            Some(smiBits i)
        else
            None
    else
        None

let private atomToValue (a: Atom) : CpsValue =
    match a with
    | AVar v -> CpsVar v
    | AInt n -> CpsConst n
    | AFloat f ->
        match floatToSmiConst f with
        | Some bits -> CpsConst bits
        | None -> CpsConst (allocPermanentNumber f)
    | ABool b -> CpsConst(if b then Tag.True else Tag.False)
    | AString s -> CpsConst (allocPermanentString s)
    | ANull -> CpsConst Tag.Null
    | AUndefined -> CpsConst Tag.Undefined

let private atomToRawBoolValue (a: Atom) : CpsValue =
    match a with
    | ABool b -> CpsConst(if b then 1L else 0L)
    | _ -> atomToValue a

let private atomsToValues (atoms: Atom list) : CpsValue list =
    atoms |> List.map atomToValue

let private originOfAtom = function
    | AVar v -> FrameState.getOrUnknown v
    | AInt n -> FrameConst n
    | AFloat f ->
        match floatToSmiConst f with
        | Some bits -> FrameConst bits
        | None -> FrameConst (allocPermanentNumber f)
    | ABool b -> FrameConst(if b then Tag.True else Tag.False)
    | ANull -> FrameConst Tag.Null
    | AUndefined -> FrameConst Tag.Undefined
    | AString _ -> FrameUnknown "literal"

let private bindUnknown (v: Ident) =
    match FrameState.tryGet v with
    | Some _ -> ()
    | None ->
        if Ident.isSource v then FrameState.set v (FrameLocal(Ident.name v))
        else FrameState.set v (FrameUnknown(Ident.toLabel v))

let private bindCallResult (v: Ident) =
    match FrameState.tryGet v with
    | Some _ -> ()
    | None ->
        if Ident.isSource v then
            FrameState.set v (FrameLocal(Ident.name v))
        else
            match FrameState.tryTakeJsResultOriginKind ResultCall with
            | Some origin -> FrameState.set v origin
            | None -> FrameState.set v (FrameUnknown(Ident.toLabel v))

let private evalCounter = System.Threading.ThreadLocal<int>(fun () -> 0)

let private resetEvalOrigins () =
    evalCounter.Value <- 0

let private freshEvalOrigin () =
    let i = evalCounter.Value
    evalCounter.Value <- i + 1
    FrameResult i

let private bindCopy (dst: Ident) (src: Atom) =
    FrameState.set dst (originOfAtom src)

let private bindExprOrigin (dst: Ident) (expr: Expr) =
    let bind () =
        if Ident.isSource dst then
            FrameState.set dst (FrameLocal(Ident.name dst))
        else
            let jsResultOrFresh kind =
                match FrameState.tryTakeJsResultOriginKind kind with
                | Some origin -> origin
                | None -> freshEvalOrigin()
            match expr with
            | EAtom a -> bindCopy dst a
            | EEnvGet slot -> FrameState.set dst (FrameEnvSlot slot)
            | EMakeClosure(fn, caps) -> FrameState.set dst (FrameClosure(Ident.toLabel fn, caps |> List.map originOfAtom))
            | EFuncAddr fn -> FrameState.set dst (FrameLocal(Ident.name fn))
            | EJsPropGet(obj, prop) ->
                match FrameState.tryTakeJsResultOriginKind ResultPropGet with
                | Some origin -> FrameState.set dst origin
                | None ->
                    match originOfAtom obj with
                    | FrameGlobalThis
                    | FrameEnvSlot 1 -> FrameState.set dst (FrameLocal prop)
                    | baseOrigin -> FrameState.set dst (FrameProperty(baseOrigin, prop))
            | EJsPropGetDyn _ -> FrameState.set dst (jsResultOrFresh ResultPropGetDyn)
            | EJsArrayGet _ -> FrameState.set dst (jsResultOrFresh ResultArrayGet)
            | EJsNewArray _ -> FrameState.set dst (jsResultOrFresh ResultNewArray)
            | EJsNewObject _ -> FrameState.set dst (jsResultOrFresh ResultNewObject)
            | EAllocBox initial -> FrameState.set dst (FrameBox(Ident.toLabel dst, originOfAtom initial))
            | EOp _
            | EJsOp _
            | ELoad _
            | EICGet _
            | ELoadBox _ -> FrameState.set dst (freshEvalOrigin())
    let canReplaceEval =
        match expr with
        | EAtom _
        | EJsPropGet _ -> true
        | _ -> false
    match FrameState.tryGet dst with
    | Some (FrameResult _) when canReplaceEval -> bind ()
    | Some _ -> ()
    | None -> bind ()

let rec private originEq a b =
    match a, b with
    | FrameThis, FrameThis -> true
    | FrameArg a, FrameArg b -> a = b
    | FrameLocal a, FrameLocal b -> a = b
    | FrameCapture a, FrameCapture b -> a = b
    | FrameEval a, FrameEval b -> a = b
    | FrameResult a, FrameResult b -> a = b
    | FrameControl a, FrameControl b -> a = b
    | FrameCatch a, FrameCatch b -> a = b
    | FrameCompletionKind a, FrameCompletionKind b -> a = b
    | FrameCompletionValue a, FrameCompletionValue b -> originEq a b
    | FrameConst a, FrameConst b -> a = b
    | FrameGlobalThis, FrameGlobalThis -> true
    | FrameEnv, FrameEnv -> true
    | FrameEnvSlot a, FrameEnvSlot b -> a = b
    | FrameAsyncPromise, FrameAsyncPromise -> true
    | FrameAsyncResolve, FrameAsyncResolve -> true
    | FrameAsyncReject, FrameAsyncReject -> true
    | FrameClosure(a, ac), FrameClosure(b, bc) -> a = b && List.length ac = List.length bc && List.forall2 originEq ac bc
    | FrameBox(an, a), FrameBox(bn, b) -> an = bn && originEq a b
    | FrameProperty(ab, an), FrameProperty(bb, bn) -> an = bn && originEq ab bb
    | FrameUnknown a, FrameUnknown b -> a = b
    | _ -> false

let private mergePhiOrigin (fallbackVar: Ident) (args: Map<BlockId, Atom>) =
    let fallbackOrigin =
        match FrameState.tryGet fallbackVar with
        | Some (FrameUnknown _) | None -> None
        | Some origin -> Some origin
    match fallbackOrigin with
    | Some origin -> origin
    | None ->
    if Ident.isSource fallbackVar then FrameLocal(Ident.name fallbackVar)
    else
        let origins = args |> Seq.map (fun kv -> originOfAtom kv.Value) |> Seq.toList
        match origins with
        | first :: rest when rest |> List.forall (originEq first) -> first
        | _ ->
            // Loop/header phis often include an initial undefined placeholder for
            // values that are only meaningful after the first iteration. If all
            // non-undefined incoming values agree on a semantic origin, keep it.
            let meaningful = origins |> List.filter (fun o -> not (originEq o (FrameConst Tag.Undefined)))
            match meaningful with
            | first :: rest when rest |> List.forall (originEq first) -> first
            | _ -> FrameUnknown(Ident.toLabel fallbackVar)

// ============================================================================
// Block naming
// ============================================================================

let private contName (bid: BlockId) : Ident =
    Ident.gen ("K_B" + string bid)

// ============================================================================
// Detect loop headers (blocks with back-edge predecessors)
// ============================================================================

let private findLoopHeaders (ssa: SSACFG) (dom: DomInfo) : Set<BlockId> =
    let mutable headers = Set.empty
    for KeyValue(bid, block) in ssa.Blocks do
        for pred in block.Preds do
            // A back-edge: pred is dominated by bid (or pred == bid)
            if pred = bid || dominates dom ssa.Entry bid pred then
                headers <- Set.add bid headers
    headers

/// The suspension sites this function body contains, by the ids their JsIR nodes
/// carry. This is how the CPS tier names the function's frame-metadata scope: the
/// owning JsIR FuncId is derived from these ids, never from `ssa.Name`.
let private awaitSiteIds (ssa: SSACFG) =
    ssa.Blocks
    |> Seq.collect (fun (KeyValue(_, block)) ->
        block.Stmts |> Seq.choose (function SAwait(_, _, site, _) -> Some site.SiteId | _ -> None))
    |> List.ofSeq

// Module-level counter for yield continuation names (must be unique across calls)
let private yieldGen = CpsGen()

// ============================================================================
// Statement → CpsExpr (thread body as continuation)
// ============================================================================

let private callGen = CpsGen()
let getCpsCounter () = callGen.Counter

let private emitStmt (s: Stmt) (body: CpsExpr) : CpsExpr =
    let preCount = callGen.Counter
    match s with
    | SLet(vars, expr) ->
        let v = if vars.IsEmpty then Ident.gen "_unused" else List.head vars
        bindExprOrigin v expr
        let contBody = body
        match expr with
        | EAtom a ->
            let k = callGen.Fresh("K_stmt")
            CpsLetCont(k, [v], OneShot, contBody, CpsLetVal(v, atomToValue a, CpsAppCont(k, [CpsVar v])))
        | EOp(op, args) ->
            let k = callGen.Fresh("K_stmt")
            CpsLetCont(k, [v], OneShot, contBody, CpsLetPrim(v, CpsOp op, atomsToValues args, CpsAppCont(k, [CpsVar v])))
        | EJsOp(op, args) ->
            let k = callGen.Fresh("K_stmt")
            CpsLetCont(k, [v], OneShot, contBody, CpsLetPrim(v, CpsJsOp op, atomsToValues args, CpsAppCont(k, [CpsVar v])))
        | ELoad(w, ptr) ->
            let k = callGen.Fresh("K_stmt")
            CpsLetCont(k, [v], OneShot, contBody, CpsLetLoad(v, w, atomToValue ptr, CpsAppCont(k, [CpsVar v])))
        | EJsPropGet(obj, prop) ->
            let k = callGen.Fresh("K_stmt")
            CpsLetCont(k, [v], OneShot, contBody, CpsLetJsPropGet(v, atomToValue obj, prop, CpsAppCont(k, [CpsVar v])))
        | EJsPropGetDyn(obj, key) ->
            let k = callGen.Fresh("K_stmt")
            CpsLetCont(k, [v], OneShot, contBody, CpsLetJsPropGetDyn(v, atomToValue obj, atomToValue key, CpsAppCont(k, [CpsVar v])))
        | EJsArrayGet(arr, idx) ->
            let k = callGen.Fresh("K_stmt")
            CpsLetCont(k, [v], OneShot, contBody, CpsLetJsArrayGet(v, atomToValue arr, atomToValue idx, CpsAppCont(k, [CpsVar v])))
        | EJsNewArray elems ->
            let k = callGen.Fresh("K_stmt")
            CpsLetCont(k, [v], OneShot, contBody, CpsLetJsNewArray(v, atomsToValues elems, CpsAppCont(k, [CpsVar v])))
        | EJsNewObject props ->
            let k = callGen.Fresh("K_stmt")
            let ps = props |> List.map (fun (k, a) -> (k, atomToValue a))
            CpsLetCont(k, [v], OneShot, contBody, CpsLetJsNewObject(v, ps, CpsAppCont(k, [CpsVar v])))
        | EFuncAddr name ->
            let k = callGen.Fresh("K_stmt")
            CpsLetCont(k, [v], OneShot, contBody, CpsLetFuncAddr(v, name, CpsAppCont(k, [CpsVar v])))
        | EICGet(obj, h, ic) ->
            let k = callGen.Fresh("K_stmt")
            let n = callGen.Counter
            if System.Environment.GetEnvironmentVariable("JS_CPS_DIAG_ICGET_RANGE") = "1" && n >= 241935 && n <= 241960 then
                eprintfn "[CPS-DIAG] K_stmt_%d: EICGet obj=%A propHash=0x%X var=%s" n obj h (Ident.toLabel v)
            CpsLetCont(k, [v], OneShot, contBody, CpsLetICGet(v, atomToValue obj, h, ic, CpsAppCont(k, [CpsVar v])))
        | EAllocBox a ->
            let k = callGen.Fresh("K_stmt")
            CpsLetCont(k, [v], OneShot, contBody, CpsLetAllocBox(v, atomToValue a, CpsAppCont(k, [CpsVar v])))
        | ELoadBox a ->
            let k = callGen.Fresh("K_stmt")
            CpsLetCont(k, [v], OneShot, contBody, CpsLetLoadBox(v, atomToValue a, CpsAppCont(k, [CpsVar v])))
        | EMakeClosure(f, caps) ->
            let k = callGen.Fresh("K_stmt")
            CpsLetCont(k, [v], OneShot, contBody, CpsLetMakeClosure(v, f, atomsToValues caps, CpsAppCont(k, [CpsVar v])))
        | EEnvGet slot ->
            let k = callGen.Fresh("K_stmt")
            CpsLetCont(k, [v], OneShot, contBody, CpsLetEnvGet(v, slot, CpsAppCont(k, [CpsVar v])))
    | SStore(w, ptr, v) ->
        let k = callGen.Fresh("K_stmt")
        CpsLetCont(k, [], OneShot, body, CpsStore(w, atomToValue ptr, atomToValue v, CpsAppCont(k, [])))
    | SJsPropSet(obj, prop, v) ->
        let k = callGen.Fresh("K_stmt")
        CpsLetCont(k, [], OneShot, body, CpsJsPropSet(atomToValue obj, prop, atomToValue v, CpsAppCont(k, [])))
    | SJsPropSetDyn(obj, key, v) ->
        let k = callGen.Fresh("K_stmt")
        CpsLetCont(k, [], OneShot, body, CpsJsPropSetDyn(atomToValue obj, atomToValue key, atomToValue v, CpsAppCont(k, [])))
    | SJsArraySet(arr, idx, v) ->
        let k = callGen.Fresh("K_stmt")
        CpsLetCont(k, [], OneShot, body, CpsJsArraySet(atomToValue arr, atomToValue idx, atomToValue v, CpsAppCont(k, [])))
    | SStoreBox(b, v) ->
        let k = callGen.Fresh("K_stmt")
        CpsLetCont(k, [], OneShot, body, CpsStoreBox(atomToValue b, atomToValue v, CpsAppCont(k, [])))
    | SCall(r, f, args) ->
        bindCallResult r
        let k = callGen.Fresh("K_call")
        CpsLetCont(k, [r], OneShot, body, CpsAppFun(f, atomsToValues args, k))
    | SCallIndirect(r, addr, args) ->
        bindCallResult r
        let k = callGen.Fresh("K_calli")
        CpsLetCont(k, [r], OneShot, body, CpsAppFunIndirect(atomToValue addr, atomsToValues args, k))
    | SJsCall(r, f, args) ->
        bindCallResult r
        let k = callGen.Fresh("K_js_call")
        CpsLetCont(k, [r], OneShot, body, CpsAppJsFun(f, atomsToValues args, k))
    | SJsCallIndirect(r, addr, args) ->
        bindCallResult r
        let k = callGen.Fresh("K_js_calli")
        CpsLetCont(k, [r], OneShot, body, CpsAppJsFunIndirect(atomToValue addr, atomsToValues args, k))
    | SJsClosureCall(r, clo, args) ->
        bindCallResult r
        let k = callGen.Fresh("K_js_clo")
        CpsLetCont(k, [r], OneShot, body, CpsAppJsClosure(atomToValue clo, atomsToValues args, k))
    | SInternalClosureCall(r, clo, args) ->
        bindCallResult r
        let k = callGen.Fresh("K_clo")
        CpsLetCont(k, [r], OneShot, body, CpsAppInternalClosure(atomToValue clo, atomsToValues args, k))
    | SFSharpClosureCall(r, clo, args) ->
        bindCallResult r
        let k = callGen.Fresh("K_fsharp_clo")
        CpsLetCont(k, [r], OneShot, body, CpsAppFSharpClosure(atomToValue clo, atomsToValues args, k))
    | SBuiltin(_, name, _) ->
        failwithf
            "CpsEmit requires explicit SSemanticBuiltin nodes before lowering; found legacy builtin '%s'"
            name
    | SSemanticBuiltin(r, builtin, args) ->
        CfgIR.requireStmtSemanticDomain "CpsEmit.emitStmt" s |> ignore
        if builtin.Name = "load_global_this" then FrameState.set r FrameGlobalThis else bindUnknown r
        CpsLetPrim(r, CpsSemanticBuiltin builtin, atomsToValues args, body)
    | SIntrinsic(r, intr, args) -> bindUnknown r; CpsLetPrim(r, CpsIntrinsic intr, atomsToValues args, body)
    | SSet _ ->
        // Should not exist after SSA — SSet is converted to SLet during rename
        failwith "SSet should not exist after SSA construction"
    | SAwait(r, p, site, rejectedHandler) ->
        let ap = site.AsyncPromise
        FrameState.set ap FrameAsyncPromise
        let controlStack =
            // The safepoint is named by the id the JsIR node stamped on this await
            // and carried down here. Nothing is counted, popped, or matched by name.
            match FrameState.tryAwaitSafepointForSite site.SiteId with
            | Some sp ->
                match p with
                | AVar pv -> FrameState.set pv sp.Pending
                | _ -> ()
                FrameState.set r sp.ResumeValue
                FrameState.setAwaitEvalStack r sp.EvalStack
                FrameState.setAwaitControlStack r sp.ControlStack
                FrameState.setAwaitSite r sp.SiteId sp.Ordinal
                sp.ControlStack
            | None ->
                FrameState.set r (FrameEval 0)
                []
        let nearestCatchControl =
            controlStack
            |> List.rev
            |> List.tryPick (function FrameCatch _ as origin -> Some origin | _ -> None)
        match rejectedHandler, nearestCatchControl with
        | Some handlerBlock, Some controlOrigin ->
            FrameState.setAwaitRejectedControlTarget r controlOrigin (contName handlerBlock)
        | Some handlerBlock, None ->
            FrameState.setAwaitRejectedContinuation r (contName handlerBlock)
        | None, _ -> ()
        let k = callGen.Fresh("K_stmt")
        CpsLetCont(k, [r], AwaitResume, body, CpsLetPrim(r, CpsSemanticBuiltin(HighLang.semanticBuiltinRef RuntimeSemantics "await"), [atomToValue p; CpsVar ap], CpsAppCont(k, [CpsVar r])))
    | SYield(r, v, genState) ->
        // Yield: save continuation to generator state, halt with yielded value
        // The rest of the code (body) becomes the resume continuation
        let kResume = yieldGen.Fresh("K_yield")
        // After yield resumes, check throwPending: if not undefined, return it
        // (full exception handling via CpsThrow requires CpsTry support in the pipeline;
        // for now, the thrown value is returned directly and gen_throw handles it)
        let throwVal = yieldGen.Fresh("_throwVal")
        let isThrow = yieldGen.Fresh("_isThrow")
        let throwCheckBody =
            CpsLetPrim(throwVal, CpsSemanticBuiltin(HighLang.semanticBuiltinRef RuntimeSemantics "gen_check_throw"), [CpsVar genState],
                CpsLetPrim(isThrow, CpsOp (ICmp(W64, Ne)), [CpsVar throwVal; CpsConst 3L],
                    CpsIfRawBool(CpsVar isThrow,
                        CpsHalt(CpsVar throwVal),
                        body)))
        CpsLetCont(kResume, [r], AwaitResume,
            throwCheckBody,
            CpsLetPrim(Ident.gen "_ysc", CpsSemanticBuiltin(HighLang.semanticBuiltinRef RuntimeSemantics "gen_save_cont"),
                [CpsVar genState; CpsVar kResume],
                CpsHalt(atomToValue v)))
    | SPushCatch(handlerBlock) ->
        let k = callGen.Fresh("K_stmt")
        CpsLetCont(k, [], OneShot, body, CpsPushCatch(contName handlerBlock, CpsAppCont(k, [])))
    | SPopCatch ->
        let k = callGen.Fresh("K_stmt")
        CpsLetCont(k, [], OneShot, body, CpsPopCatch(CpsAppCont(k, [])))

// ============================================================================
// Emit statements as a chain, followed by the terminator CPS
// ============================================================================

/// Simple statement chain emitter
let private emitStmts (stmts: Stmt list) (termCps: CpsExpr) : CpsExpr =
    List.foldBack (fun s body -> emitStmt s body) stmts termCps

// ============================================================================
// Build phi arguments for an edge from srcBlock to targetBlock
// ============================================================================

let private phiArgsForEdge (ssa: SSACFG) (srcBlock: BlockId) (targetBlock: BlockId) : CpsValue list =
    let target = Map.find targetBlock ssa.Blocks
    target.Phis |> List.map (fun phi ->
        match Map.tryFind srcBlock phi.Args with
        | Some atom -> atomToValue atom
        | None -> CpsConst Tag.Undefined)

// ============================================================================
// Terminator → CpsExpr
// ============================================================================

let private emitTerm (ssa: SSACFG) (bid: BlockId) (t: Term) : CpsExpr =
    match t with
    | TGoto target ->
        let args = phiArgsForEdge ssa bid target
        CpsAppCont(contName target, args)
    | TIfJsBool(cond, thenBlock, elseBlock) ->
        let thenArgs = phiArgsForEdge ssa bid thenBlock
        let elseArgs = phiArgsForEdge ssa bid elseBlock
        CpsIfJsBool(atomToValue cond,
              CpsAppCont(contName thenBlock, thenArgs),
              CpsAppCont(contName elseBlock, elseArgs))
    | TIfRawBool(cond, thenBlock, elseBlock) ->
        let thenArgs = phiArgsForEdge ssa bid thenBlock
        let elseArgs = phiArgsForEdge ssa bid elseBlock
        CpsIfRawBool(atomToRawBoolValue cond,
                     CpsAppCont(contName thenBlock, thenArgs),
                     CpsAppCont(contName elseBlock, elseArgs))
    | TReturn a -> CpsHalt(atomToValue a)
    | THalt a -> CpsHalt(atomToValue a)
    | TThrow(tag, payload) -> CpsThrow(tag, atomsToValues payload)

// ============================================================================
// Escape analysis: promote continuations referenced from lifted bodies
// ============================================================================

/// Collect all continuation definitions: name -> (kind, contBody, params)
let private collectContDefs (e: CpsExpr) : Map<Ident, LambdaKind * CpsExpr * Ident list> =
    let mutable defs = Map.empty
    let worklist = System.Collections.Generic.Stack<CpsExpr>()
    worklist.Push(e)
    while worklist.Count > 0 do
        let mutable cur = worklist.Pop()
        let mutable linear = true
        while linear do
            match cur with
            | CpsLetCont(name, pars, kind, contBody, body) ->
                defs <- Map.add name (kind, contBody, pars) defs
                worklist.Push(contBody)
                cur <- body
            | CpsLetVal(_, _, body) | CpsLetPrim(_, _, _, body)
            | CpsLetLoad(_, _, _, body) | CpsStore(_, _, _, body)
            | CpsLetAllocBox(_, _, body) | CpsLetLoadBox(_, _, body) | CpsStoreBox(_, _, body)
            | CpsLetMakeClosure(_, _, _, body) | CpsLetEnvGet(_, _, body)
            | CpsLetJsPropGet(_, _, _, body) | CpsJsPropSet(_, _, _, body)
            | CpsLetJsPropGetDyn(_, _, _, body) | CpsJsPropSetDyn(_, _, _, body)
            | CpsLetJsArrayGet(_, _, _, body) | CpsJsArraySet(_, _, _, body)
            | CpsLetJsNewArray(_, _, body) | CpsLetJsNewObject(_, _, body)
            | CpsLetFuncAddr(_, _, body) | CpsLetICGet(_, _, _, _, body)
            | CpsPushCatch(_, body) | CpsPopCatch body ->
                cur <- body
            | CpsAppFun _ | CpsAppFunIndirect _ | CpsAppJsFun _ | CpsAppJsFunIndirect _ | CpsAppJsClosure _ | CpsAppInternalClosure _ | CpsAppFSharpClosure _ ->
                linear <- false
            | CpsIfJsBool(_, thn, els)
            | CpsIfRawBool(_, thn, els) -> worklist.Push(els); cur <- thn
            | CpsTry(body, catches, catchAll) ->
                for (_, _, h) in catches do worklist.Push(h)
                match catchAll with Some c -> worklist.Push(c) | None -> ()
                cur <- body
            | CpsLetRec(funs, body) ->
                for f in funs do worklist.Push(f.Body)
                cur <- body
            | CpsAppCont _ | CpsHalt _ | CpsThrow _ | CpsRethrow _ -> linear <- false
    defs

/// Collect AppCont targets in an expression
let private collectAppContTargets (e: CpsExpr) : Set<Ident> =
    let mutable targets = Set.empty
    let worklist = System.Collections.Generic.Stack<CpsExpr>()
    worklist.Push(e)
    while worklist.Count > 0 do
        let mutable cur = worklist.Pop()
        let mutable linear = true
        while linear do
            match cur with
            | CpsAppCont(cont, _) -> targets <- Set.add cont targets; linear <- false
            | CpsLetCont(_, _, _, contBody, body) ->
                worklist.Push(contBody); cur <- body
            | CpsLetVal(_, _, body) | CpsLetPrim(_, _, _, body)
            | CpsLetLoad(_, _, _, body) | CpsStore(_, _, _, body)
            | CpsLetAllocBox(_, _, body) | CpsLetLoadBox(_, _, body) | CpsStoreBox(_, _, body)
            | CpsLetMakeClosure(_, _, _, body) | CpsLetEnvGet(_, _, body)
            | CpsLetJsPropGet(_, _, _, body) | CpsJsPropSet(_, _, _, body)
            | CpsLetJsPropGetDyn(_, _, _, body) | CpsJsPropSetDyn(_, _, _, body)
            | CpsLetJsArrayGet(_, _, _, body) | CpsJsArraySet(_, _, _, body)
            | CpsLetJsNewArray(_, _, body) | CpsLetJsNewObject(_, _, body)
            | CpsLetFuncAddr(_, _, body) | CpsLetICGet(_, _, _, _, body)
            | CpsPushCatch(_, body) | CpsPopCatch body ->
                cur <- body
            | CpsAppFun _ | CpsAppFunIndirect _ | CpsAppJsFun _ | CpsAppJsFunIndirect _ | CpsAppJsClosure _ | CpsAppInternalClosure _ | CpsAppFSharpClosure _ ->
                linear <- false
            | CpsIfJsBool(_, thn, els)
            | CpsIfRawBool(_, thn, els) -> worklist.Push(els); cur <- thn
            | CpsTry(body, catches, catchAll) ->
                for (_, _, h) in catches do worklist.Push(h)
                match catchAll with Some c -> worklist.Push(c) | None -> ()
                cur <- body
            | CpsLetRec(funs, body) ->
                for f in funs do worklist.Push(f.Body)
                cur <- body
            | CpsHalt _ | CpsThrow _ | CpsRethrow _ -> linear <- false
    targets

/// Compute the set of continuations that must become Escaping.
/// A cont must escape if referenced via AppCont from inside a lifted body (AwaitResume/Escaping).
/// Computed transitively via fixed-point.
let private computeMustEscape (defs: Map<Ident, LambdaKind * CpsExpr * Ident list>) : Set<Ident> =
    let mutable mustEscape = Set.empty
    let mutable changed = true
    while changed do
        changed <- false
        for KeyValue(name, (kind, contBody, _)) in defs do
            if kind = AwaitResume || kind = Escaping || Set.contains name mustEscape then
                let localDefs : Set<Ident> =
                    let mutable local = Set.empty
                    let wl = System.Collections.Generic.Stack<CpsExpr>()
                    wl.Push(contBody)
                    while wl.Count > 0 do
                        let mutable cur = wl.Pop()
                        let mutable lin = true
                        while lin do
                            match cur with
                            | CpsLetCont(n, _, _, cb, b) ->
                                local <- Set.add n local
                                wl.Push(cb); cur <- b
                            | CpsLetVal(_, _, b) | CpsLetPrim(_, _, _, b)
                            | CpsLetLoad(_, _, _, b) | CpsStore(_, _, _, b)
                            | CpsLetAllocBox(_, _, b) | CpsLetLoadBox(_, _, b) | CpsStoreBox(_, _, b)
                            | CpsLetMakeClosure(_, _, _, b) | CpsLetEnvGet(_, _, b)
                            | CpsLetJsPropGet(_, _, _, b) | CpsJsPropSet(_, _, _, b)
                            | CpsLetJsPropGetDyn(_, _, _, b) | CpsJsPropSetDyn(_, _, _, b)
                            | CpsLetJsArrayGet(_, _, _, b) | CpsJsArraySet(_, _, _, b)
                            | CpsLetJsNewArray(_, _, b) | CpsLetJsNewObject(_, _, b)
                            | CpsLetFuncAddr(_, _, b) | CpsLetICGet(_, _, _, _, b)
                            | CpsPushCatch(_, b) | CpsPopCatch b ->
                                cur <- b
                            | CpsAppFun _ | CpsAppFunIndirect _ | CpsAppJsFun _ | CpsAppJsFunIndirect _ | CpsAppJsClosure _ | CpsAppInternalClosure _ | CpsAppFSharpClosure _ ->
                                lin <- false
                            | CpsIfJsBool(_, t, e)
                            | CpsIfRawBool(_, t, e) -> wl.Push(e); cur <- t
                            | CpsTry(b, catches, catchAll) ->
                                for (_, _, h) in catches do wl.Push(h)
                                match catchAll with Some c -> wl.Push(c) | None -> ()
                                cur <- b
                            | CpsLetRec(funs, body) ->
                                for f in funs do wl.Push(f.Body)
                                cur <- body
                            | CpsAppCont _ | CpsHalt _ | CpsThrow _ | CpsRethrow _ -> lin <- false
                    local
                let targets = collectAppContTargets contBody
                for t in targets do
                    if not (Set.contains t localDefs) && Map.containsKey t defs && not (Set.contains t mustEscape) then
                        mustEscape <- Set.add t mustEscape
                        changed <- true
    mustEscape

/// Rewrite CPS tree: promote must-escape conts to Escaping, convert their AppCont to ClosureCall
/// Uses iterative traversal for linear chains to avoid stack overflow.
let rec private rewriteEscaping (mustEscape: Set<Ident>) (e: CpsExpr) : CpsExpr =
    // Collect linear chain of "wrap body" frames, then rebuild iteratively
    let frames = ResizeArray<CpsExpr -> CpsExpr>()
    let mutable cur = e
    let mutable iterating = true
    while iterating do
        match cur with
        | CpsLetCont(name, pars, kind, contBody, body) ->
            let newKind = if Set.contains name mustEscape then Escaping else kind
            let rewrittenContBody = rewriteEscaping mustEscape contBody
            frames.Add(fun b -> CpsLetCont(name, pars, newKind, rewrittenContBody, b))
            cur <- body
        | CpsLetVal(v, value, body) -> frames.Add(fun b -> CpsLetVal(v, value, b)); cur <- body
        | CpsLetPrim(v, p, args, body) -> frames.Add(fun b -> CpsLetPrim(v, p, args, b)); cur <- body
        | CpsLetLoad(v, w, ptr, body) -> frames.Add(fun b -> CpsLetLoad(v, w, ptr, b)); cur <- body
        | CpsStore(w, ptr, value, body) -> frames.Add(fun b -> CpsStore(w, ptr, value, b)); cur <- body
        | CpsLetAllocBox(v, init, body) -> frames.Add(fun b -> CpsLetAllocBox(v, init, b)); cur <- body
        | CpsLetLoadBox(v, bx, body) -> frames.Add(fun b -> CpsLetLoadBox(v, bx, b)); cur <- body
        | CpsStoreBox(bx, v, body) -> frames.Add(fun b -> CpsStoreBox(bx, v, b)); cur <- body
        | CpsLetMakeClosure(v, f, caps, body) -> frames.Add(fun b -> CpsLetMakeClosure(v, f, caps, b)); cur <- body
        | CpsLetEnvGet(v, s, body) -> frames.Add(fun b -> CpsLetEnvGet(v, s, b)); cur <- body
        | CpsLetJsPropGet(v, obj, p, body) -> frames.Add(fun b -> CpsLetJsPropGet(v, obj, p, b)); cur <- body
        | CpsJsPropSet(obj, p, v, body) -> frames.Add(fun b -> CpsJsPropSet(obj, p, v, b)); cur <- body
        | CpsLetJsPropGetDyn(v, obj, k, body) -> frames.Add(fun b -> CpsLetJsPropGetDyn(v, obj, k, b)); cur <- body
        | CpsJsPropSetDyn(obj, k, v, body) -> frames.Add(fun b -> CpsJsPropSetDyn(obj, k, v, b)); cur <- body
        | CpsLetJsArrayGet(v, arr, idx, body) -> frames.Add(fun b -> CpsLetJsArrayGet(v, arr, idx, b)); cur <- body
        | CpsJsArraySet(arr, idx, v, body) -> frames.Add(fun b -> CpsJsArraySet(arr, idx, v, b)); cur <- body
        | CpsLetJsNewArray(v, elems, body) -> frames.Add(fun b -> CpsLetJsNewArray(v, elems, b)); cur <- body
        | CpsLetJsNewObject(v, props, body) -> frames.Add(fun b -> CpsLetJsNewObject(v, props, b)); cur <- body
        | CpsLetFuncAddr(v, f, body) -> frames.Add(fun b -> CpsLetFuncAddr(v, f, b)); cur <- body
        | CpsLetICGet(v, obj, h, ic, body) -> frames.Add(fun b -> CpsLetICGet(v, obj, h, ic, b)); cur <- body
        | CpsPushCatch(handler, body) -> frames.Add(fun b -> CpsPushCatch(handler, b)); cur <- body
        | CpsPopCatch body -> frames.Add(fun b -> CpsPopCatch b); cur <- body
        | CpsAppFun _ | CpsAppFunIndirect _ | CpsAppJsFun _ | CpsAppJsFunIndirect _ | CpsAppJsClosure _ | CpsAppInternalClosure _ | CpsAppFSharpClosure _ ->
            iterating <- false
        | _ -> iterating <- false
    // Handle the tail (non-linear) node
    let mutable result =
        match cur with
        | CpsAppCont(cont, args) when Set.contains cont mustEscape ->
            let retVar = Ident.gen ("_esc_" + Ident.toLabel cont)
            let k = callGen.Fresh("K_app")
            // Internal closure calls carry user arguments only; lowering supplies
            // the closure object as the env argument.
            CpsLetCont(k, [retVar], OneShot, CpsHalt(CpsVar retVar), CpsAppInternalClosure(CpsVar cont, args, k))
        | CpsIfJsBool(c, thn, els) -> CpsIfJsBool(c, rewriteEscaping mustEscape thn, rewriteEscaping mustEscape els)
        | CpsIfRawBool(c, thn, els) -> CpsIfRawBool(c, rewriteEscaping mustEscape thn, rewriteEscaping mustEscape els)
        | CpsTry(body, catches, catchAll) ->
            CpsTry(rewriteEscaping mustEscape body,
                   catches |> List.map (fun (tag, pars, h) -> (tag, pars, rewriteEscaping mustEscape h)),
                   catchAll |> Option.map (rewriteEscaping mustEscape))
        | CpsPushCatch(handler, body) ->
            CpsPushCatch(handler, rewriteEscaping mustEscape body)
        | CpsPopCatch body ->
            CpsPopCatch(rewriteEscaping mustEscape body)
        | CpsLetRec(funs, body) ->
            CpsLetRec(
                funs |> List.map (fun f -> { f with Body = rewriteEscaping mustEscape f.Body }),
                rewriteEscaping mustEscape body)
        | _ -> cur  // CpsAppCont, CpsHalt, CpsThrow, CpsRethrow — unchanged
    // Rebuild chain from frames in reverse
    for i = frames.Count - 1 downto 0 do
        result <- frames.[i] result
    result

/// Run escape analysis and rewrite on a CPS expression
let private fixupEscaping (e: CpsExpr) : CpsExpr =
    let defs = collectContDefs e
    let mustEscape = computeMustEscape defs
    if Set.isEmpty mustEscape then e
    else rewriteEscaping mustEscape e

// ============================================================================
// Sort dom-tree children to respect CPS scoping
// ============================================================================

/// Sort dom-tree siblings so that if child A's subtree has CFG edges to sibling B,
/// B comes before A in the list (making B outermost in the CpsLetCont chain,
/// visible to A's contBody). Uses Kahn's topological sort.
let private sortDomChildren (ssa: SSACFG) (dom: DomInfo) (children: BlockId list) : BlockId list =
    if children.Length <= 1 then children
    else
        let childSet = System.Collections.Generic.HashSet<BlockId>(children)
        // Collect all CFG successors from bid's dom subtree that are siblings
        // Uses iterative DFS with ResizeArray accumulator instead of list append
        let subtreeTargets (root: BlockId) : BlockId list =
            let result = System.Collections.Generic.HashSet<BlockId>()
            let stack = System.Collections.Generic.Stack<BlockId>()
            stack.Push(root)
            while stack.Count > 0 do
                let bid = stack.Pop()
                let succs = (Map.find bid ssa.Blocks).Succs
                for s in succs do
                    if childSet.Contains(s) then
                        result.Add(s) |> ignore
                let sub = Map.tryFind bid dom.DomChildren |> Option.defaultValue []
                for c in sub do stack.Push(c)
            result |> Seq.toList
        // Build edges: if A's subtree targets B (A≠B), B must come before A
        let fwd = System.Collections.Generic.Dictionary<BlockId, ResizeArray<BlockId>>()
        let inDeg = System.Collections.Generic.Dictionary<BlockId, int>()
        for c in children do
            let targets = subtreeTargets c
            for t in targets do
                if t <> c then
                    match fwd.TryGetValue(t) with
                    | true, lst -> lst.Add(c)
                    | false, _ ->
                        let lst = ResizeArray()
                        lst.Add(c)
                        fwd.[t] <- lst
                    match inDeg.TryGetValue(c) with
                    | true, d -> inDeg.[c] <- d + 1
                    | false, _ -> inDeg.[c] <- 1
        // Kahn's algorithm with Queue instead of list append
        let queue = System.Collections.Generic.Queue<BlockId>()
        for c in children do
            match inDeg.TryGetValue(c) with
            | true, d when d > 0 -> ()
            | _ -> queue.Enqueue(c)
        let sorted = ResizeArray<BlockId>(children.Length)
        while queue.Count > 0 do
            let n = queue.Dequeue()
            sorted.Add(n)
            match fwd.TryGetValue(n) with
            | true, neighbors ->
                for m in neighbors do
                    match inDeg.TryGetValue(m) with
                    | true, d ->
                        let d' = d - 1
                        inDeg.[m] <- d'
                        if d' = 0 then queue.Enqueue(m)
                    | false, _ -> ()
            | false, _ -> ()
        // Append any cycle members in original order (shouldn't happen with valid CFGs)
        if sorted.Count < children.Length then
            let sortedSet = System.Collections.Generic.HashSet<BlockId>(sorted)
            for c in children do
                if not (sortedSet.Contains(c)) then sorted.Add(c)
        Seq.toList sorted

// ============================================================================
// Main readoff: walk dominator tree, emit CpsExpr
// ============================================================================

/// Read off CPS from an SSA CFG by walking the dominator tree.
/// Each block becomes a CpsLetCont; children in the dom tree are nested.
let emitFunction (ssa: SSACFG) (dom: DomInfo) : CpsFunDef =
    resetEvalOrigins()
    FrameState.enterFunctionFrameMetadataScope (awaitSiteIds ssa)
    let loopHeaders = findLoopHeaders ssa dom

    /// Emit block B as a CpsLetCont, with its dom-tree children nested inside.
    let rec emitBlock (bid: BlockId) (inBody: CpsExpr) : CpsExpr =
        let block = Map.find bid ssa.Blocks
        let kName = contName bid
        for p in block.Phis do
            FrameState.set p.Result (mergePhiOrigin p.Var p.Args)
        let phiParams = block.Phis |> List.map (fun p -> p.Result)
        let kind = if Set.contains bid loopHeaders then OneShot else OneShot

        let termCps = emitTerm ssa bid block.Term
        let children = Map.tryFind bid dom.DomChildren |> Option.defaultValue []
                       |> sortDomChildren ssa dom

        let childrenBody =
            List.foldBack (fun childId innerBody ->
                emitBlock childId innerBody) children termCps
        let blockBody = emitStmts block.Stmts childrenBody

        CpsLetCont(kName, phiParams, kind, blockBody, inBody)

    let isThisParam (p: Ident) =
        let name = Ident.name p
        name = "this"
        || name = "thisArg"
        || name = "_thisArg"
        || name = "thisValue"
        || name = "_thisValue"
        || name.StartsWith("thisArg_")
        || name.StartsWith("_thisArg_")
        || name.StartsWith("arrowThis")

    let isEnvParam (p: Ident) =
        match FrameState.tryGet p with
        | Some FrameEnv -> true
        | _ ->
            let name = Ident.name p
            name = "env" || name.StartsWith("env_") || name.StartsWith("env$")

    let firstParamUsesThisSlot =
        match ssa.Params with
        | _ :: second :: _ when isEnvParam second -> true
        | first :: _ -> isThisParam first
        | [] -> false

    for i, p in ssa.Params |> List.indexed do
        if i = 0 && firstParamUsesThisSlot then
            FrameState.set p FrameThis
        else
            FrameState.set p (FrameLocal(Ident.name p))

    // The entry block is special: its body is the function body.
    let entryBlock = Map.find ssa.Entry ssa.Blocks
    let entryTerm = emitTerm ssa ssa.Entry entryBlock.Term
    let entryChildren = Map.tryFind ssa.Entry dom.DomChildren |> Option.defaultValue []
                        |> sortDomChildren ssa dom

    let childrenBody =
        List.foldBack (fun childId innerBody ->
            emitBlock childId innerBody) entryChildren entryTerm
    let body = emitStmts entryBlock.Stmts childrenBody

    { Name = ssa.Name
      Params = ssa.Params
      Body = fixupEscaping body }

/// Read off CPS for main code (no function wrapper)
let emitMain (ssa: SSACFG) (dom: DomInfo) : CpsExpr =
    resetEvalOrigins()
    FrameState.enterFunctionFrameMetadataScope (awaitSiteIds ssa)
    let loopHeaders = findLoopHeaders ssa dom

    let rec emitBlock (bid: BlockId) (inBody: CpsExpr) : CpsExpr =
        let block = Map.find bid ssa.Blocks
        let kName = contName bid
        for p in block.Phis do
            FrameState.set p.Result (mergePhiOrigin p.Var p.Args)
        let phiParams = block.Phis |> List.map (fun p -> p.Result)
        let kind = if Set.contains bid loopHeaders then OneShot else OneShot

        let termCps = emitTerm ssa bid block.Term
        let children = Map.tryFind bid dom.DomChildren |> Option.defaultValue []
                       |> sortDomChildren ssa dom

        let childrenBody =
            List.foldBack (fun childId innerBody ->
                emitBlock childId innerBody) children termCps
        let blockBody = emitStmts block.Stmts childrenBody

        CpsLetCont(kName, phiParams, kind, blockBody, inBody)

    let entryBlock = Map.find ssa.Entry ssa.Blocks
    let entryTerm = emitTerm ssa ssa.Entry entryBlock.Term
    let entryChildren = Map.tryFind ssa.Entry dom.DomChildren |> Option.defaultValue []
                        |> sortDomChildren ssa dom

    let childrenBody =
        List.foldBack (fun childId innerBody ->
            emitBlock childId innerBody) entryChildren entryTerm
    let body = emitStmts entryBlock.Stmts childrenBody
    fixupEscaping body
