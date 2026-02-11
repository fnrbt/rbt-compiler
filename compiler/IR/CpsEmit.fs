/// CPS readoff: walk the dominator tree over an SSA CFG and emit CpsConvert.CpsExpr.
/// Blocks → CpsLetCont, phis → params, edges → CpsAppCont.
/// Children in the dom tree are nested inside their dominator's CpsLetCont.
module Js.IR.CpsEmit

open Js.IR.Types
open Js.IR.CfgIR
open Js.IR.SSA
open Js.IR.Dominators
open Js.IR.CpsConvert

// ============================================================================
// Name generation for continuations
// ============================================================================

type private CpsGen() =
    let mutable counter = 0
    member _.Fresh(prefix: string) =
        counter <- counter + 1
        sprintf "%s_%d" prefix counter

// ============================================================================
// Atom → CpsValue conversion
// ============================================================================

let private atomToValue (a: Atom) : CpsValue =
    match a with
    | AVar v -> CpsVar v
    | AInt n -> CpsConst n
    | AFloat _ -> failwith "Float not yet supported in CPS readoff"
    | ABool b -> CpsConst(if b then Tag.True else Tag.False)
    | AString _ -> failwith "String not yet supported in CPS readoff"
    | ANull -> CpsConst Tag.Null
    | AUndefined -> CpsConst Tag.Undefined

let private atomsToValues (atoms: Atom list) : CpsValue list =
    atoms |> List.map atomToValue

// ============================================================================
// Block naming
// ============================================================================

let private contName (bid: BlockId) : string =
    sprintf "K_B%d" bid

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

// Module-level counter for yield continuation names (must be unique across calls)
let private yieldGen = CpsGen()

// ============================================================================
// Statement → CpsExpr (thread body as continuation)
// ============================================================================

let private emitStmt (s: Stmt) (body: CpsExpr) : CpsExpr =
    match s with
    | SLet(vars, expr) ->
        let v = if vars.IsEmpty then "_unused" else List.head vars
        match expr with
        | EAtom a -> CpsLetVal(v, atomToValue a, body)
        | EOp(op, args) -> CpsLetPrim(v, CpsOp op, atomsToValues args, body)
        | EJsOp(op, args) -> CpsLetPrim(v, CpsJsOp op, atomsToValues args, body)
        | ELoad(w, ptr) -> CpsLetLoad(v, w, atomToValue ptr, body)
        | EJsPropGet(obj, prop) -> CpsLetJsPropGet(v, atomToValue obj, prop, body)
        | EJsPropGetDyn(obj, key) -> CpsLetJsPropGetDyn(v, atomToValue obj, atomToValue key, body)
        | EJsArrayGet(arr, idx) -> CpsLetJsArrayGet(v, atomToValue arr, atomToValue idx, body)
        | EJsNewArray elems -> CpsLetJsNewArray(v, atomsToValues elems, body)
        | EJsNewObject props ->
            CpsLetJsNewObject(v, props |> List.map (fun (k, a) -> (k, atomToValue a)), body)
        | EFuncAddr name -> CpsLetFuncAddr(v, name, body)
        | EThis -> CpsLetThis(v, body)
        | EJsArgCount -> CpsLetJsArgCount(v, body)
        | EJsArgsBase -> CpsLetJsArgsBase(v, body)
        | EICGet(obj, h, ic) -> CpsLetICGet(v, atomToValue obj, h, ic, body)
        | EAllocBox a -> CpsLetAllocBox(v, atomToValue a, body)
        | ELoadBox a -> CpsLetLoadBox(v, atomToValue a, body)
        | EMakeClosure(f, caps) -> CpsLetMakeClosure(v, f, atomsToValues caps, body)
        | EEnvGet slot -> CpsLetEnvGet(v, slot, body)
    | SStore(w, ptr, v) -> CpsStore(w, atomToValue ptr, atomToValue v, body)
    | SJsPropSet(obj, prop, v) -> CpsJsPropSet(atomToValue obj, prop, atomToValue v, body)
    | SJsPropSetDyn(obj, key, v) -> CpsJsPropSetDyn(atomToValue obj, atomToValue key, atomToValue v, body)
    | SJsArraySet(arr, idx, v) -> CpsJsArraySet(atomToValue arr, atomToValue idx, atomToValue v, body)
    | SStoreBox(b, v) -> CpsStoreBox(atomToValue b, atomToValue v, body)
    | SCall(r, f, args) -> CpsCall(r, f, atomsToValues args, body)
    | SCallIndirect(r, addr, args) -> CpsCallIndirect(r, atomToValue addr, atomsToValues args, body)
    | SJsCall(r, f, this', args) -> CpsJsCall(r, f, atomToValue this', atomsToValues args, body)
    | SJsCallIndirect(r, addr, this', args) ->
        CpsJsCallIndirect(r, atomToValue addr, atomToValue this', atomsToValues args, body)
    | SClosureCall(r, clo, args) -> CpsClosureCall(r, atomToValue clo, atomsToValues args, body)
    | SBuiltin(r, name, args) -> CpsLetPrim(r, CpsBuiltin name, atomsToValues args, body)
    | SIntrinsic(r, intr, args) -> CpsLetPrim(r, CpsIntrinsic intr, atomsToValues args, body)
    | SSet _ ->
        // Should not exist after SSA — SSet is converted to SLet during rename
        failwith "SSet should not exist after SSA construction"
    | SAwait(r, p, ap) ->
        // Await becomes a builtin call + continuation for now
        CpsLetPrim(r, CpsBuiltin "await", [atomToValue p; CpsVar ap], body)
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
            CpsLetPrim(throwVal, CpsBuiltin "gen_check_throw", [CpsVar genState],
                CpsLetPrim(isThrow, CpsOp (ICmp(W64, Ne)), [CpsVar throwVal; CpsConst 3L],
                    CpsIf(CpsVar isThrow,
                        CpsHalt(CpsVar throwVal),
                        body)))
        CpsLetCont(kResume, [r], AwaitResume,
            throwCheckBody,
            CpsLetPrim("_ysc", CpsBuiltin "gen_save_cont",
                [CpsVar genState; CpsVar kResume],
                CpsHalt(atomToValue v)))

// ============================================================================
// Emit statements as a chain, followed by the terminator CPS
// ============================================================================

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
    | TIf(cond, thenBlock, elseBlock) ->
        let thenArgs = phiArgsForEdge ssa bid thenBlock
        let elseArgs = phiArgsForEdge ssa bid elseBlock
        CpsIf(atomToValue cond,
              CpsAppCont(contName thenBlock, thenArgs),
              CpsAppCont(contName elseBlock, elseArgs))
    | TReturn a -> CpsHalt(atomToValue a)
    | THalt a -> CpsHalt(atomToValue a)
    | TThrow(tag, payload) -> CpsThrow(tag, atomsToValues payload)

// ============================================================================
// Escape analysis: promote continuations referenced from lifted bodies
// ============================================================================

/// Collect all continuation definitions: name -> (kind, contBody, params)
let private collectContDefs (e: CpsExpr) : Map<string, LambdaKind * CpsExpr * string list> =
    let mutable defs = Map.empty
    let rec walk e =
        match e with
        | CpsLetCont(name, pars, kind, contBody, body) ->
            defs <- Map.add name (kind, contBody, pars) defs
            walk contBody
            walk body
        | CpsLetVal(_, _, body) | CpsLetPrim(_, _, _, body)
        | CpsLetLoad(_, _, _, body) | CpsStore(_, _, _, body)
        | CpsLetAllocBox(_, _, body) | CpsLetLoadBox(_, _, body) | CpsStoreBox(_, _, body)
        | CpsLetMakeClosure(_, _, _, body) | CpsLetEnvGet(_, _, body)
        | CpsLetJsPropGet(_, _, _, body) | CpsJsPropSet(_, _, _, body)
        | CpsLetJsPropGetDyn(_, _, _, body) | CpsJsPropSetDyn(_, _, _, body)
        | CpsLetJsArrayGet(_, _, _, body) | CpsJsArraySet(_, _, _, body)
        | CpsLetJsNewArray(_, _, body) | CpsLetJsNewObject(_, _, body)
        | CpsLetThis(_, body) | CpsLetJsArgCount(_, body) | CpsLetJsArgsBase(_, body) | CpsLetFuncAddr(_, _, body) | CpsLetICGet(_, _, _, _, body)
        | CpsCall(_, _, _, body) | CpsCallIndirect(_, _, _, body)
        | CpsClosureCall(_, _, _, body)
        | CpsJsCall(_, _, _, _, body) | CpsJsCallIndirect(_, _, _, _, body) ->
            walk body
        | CpsIf(_, thn, els) -> walk thn; walk els
        | CpsTry(body, catches, catchAll) ->
            walk body
            for (_, _, h) in catches do walk h
            match catchAll with Some c -> walk c | None -> ()
        | CpsLetRec(funs, body) ->
            for f in funs do walk f.Body
            walk body
        | CpsAppCont _ | CpsHalt _ | CpsThrow _ | CpsRethrow _ -> ()
    walk e
    defs

/// Collect AppCont targets in an expression
let private collectAppContTargets (e: CpsExpr) : Set<string> =
    let mutable targets = Set.empty
    let rec walk e =
        match e with
        | CpsAppCont(cont, _) -> targets <- Set.add cont targets
        | CpsLetCont(_, _, _, contBody, body) ->
            walk contBody; walk body
        | CpsLetVal(_, _, body) | CpsLetPrim(_, _, _, body)
        | CpsLetLoad(_, _, _, body) | CpsStore(_, _, _, body)
        | CpsLetAllocBox(_, _, body) | CpsLetLoadBox(_, _, body) | CpsStoreBox(_, _, body)
        | CpsLetMakeClosure(_, _, _, body) | CpsLetEnvGet(_, _, body)
        | CpsLetJsPropGet(_, _, _, body) | CpsJsPropSet(_, _, _, body)
        | CpsLetJsPropGetDyn(_, _, _, body) | CpsJsPropSetDyn(_, _, _, body)
        | CpsLetJsArrayGet(_, _, _, body) | CpsJsArraySet(_, _, _, body)
        | CpsLetJsNewArray(_, _, body) | CpsLetJsNewObject(_, _, body)
        | CpsLetThis(_, body) | CpsLetJsArgCount(_, body) | CpsLetJsArgsBase(_, body) | CpsLetFuncAddr(_, _, body) | CpsLetICGet(_, _, _, _, body)
        | CpsCall(_, _, _, body) | CpsCallIndirect(_, _, _, body)
        | CpsClosureCall(_, _, _, body)
        | CpsJsCall(_, _, _, _, body) | CpsJsCallIndirect(_, _, _, _, body) ->
            walk body
        | CpsIf(_, thn, els) -> walk thn; walk els
        | CpsTry(body, catches, catchAll) ->
            walk body
            for (_, _, h) in catches do walk h
            match catchAll with Some c -> walk c | None -> ()
        | CpsLetRec(funs, body) ->
            for f in funs do walk f.Body
            walk body
        | CpsHalt _ | CpsThrow _ | CpsRethrow _ -> ()
    walk e
    targets

/// Compute the set of continuations that must become Escaping.
/// A cont must escape if referenced via AppCont from inside a lifted body (AwaitResume/Escaping).
/// Computed transitively via fixed-point.
let private computeMustEscape (defs: Map<string, LambdaKind * CpsExpr * string list>) : Set<string> =
    let mutable mustEscape = Set.empty
    let mutable changed = true
    while changed do
        changed <- false
        for KeyValue(name, (kind, contBody, _)) in defs do
            if kind = AwaitResume || kind = Escaping || Set.contains name mustEscape then
                let localDefs =
                    let mutable local = Set.empty
                    let rec collectLocal e =
                        match e with
                        | CpsLetCont(n, _, _, cb, b) ->
                            local <- Set.add n local
                            collectLocal cb; collectLocal b
                        | CpsLetVal(_, _, b) | CpsLetPrim(_, _, _, b)
                        | CpsLetLoad(_, _, _, b) | CpsStore(_, _, _, b)
                        | CpsLetAllocBox(_, _, b) | CpsLetLoadBox(_, _, b) | CpsStoreBox(_, _, b)
                        | CpsLetMakeClosure(_, _, _, b) | CpsLetEnvGet(_, _, b)
                        | CpsLetJsPropGet(_, _, _, b) | CpsJsPropSet(_, _, _, b)
                        | CpsLetJsPropGetDyn(_, _, _, b) | CpsJsPropSetDyn(_, _, _, b)
                        | CpsLetJsArrayGet(_, _, _, b) | CpsJsArraySet(_, _, _, b)
                        | CpsLetJsNewArray(_, _, b) | CpsLetJsNewObject(_, _, b)
                        | CpsLetThis(_, b) | CpsLetJsArgCount(_, b) | CpsLetJsArgsBase(_, b) | CpsLetFuncAddr(_, _, b) | CpsLetICGet(_, _, _, _, b)
                        | CpsCall(_, _, _, b) | CpsCallIndirect(_, _, _, b)
                        | CpsClosureCall(_, _, _, b)
                        | CpsJsCall(_, _, _, _, b) | CpsJsCallIndirect(_, _, _, _, b) ->
                            collectLocal b
                        | CpsIf(_, t, e) -> collectLocal t; collectLocal e
                        | CpsTry(b, catches, catchAll) ->
                            collectLocal b
                            for (_, _, h) in catches do collectLocal h
                            match catchAll with Some c -> collectLocal c | None -> ()
                        | CpsLetRec(funs, body) ->
                            for f in funs do collectLocal f.Body
                            collectLocal body
                        | CpsAppCont _ | CpsHalt _ | CpsThrow _ | CpsRethrow _ -> ()
                    collectLocal contBody
                    local
                let targets = collectAppContTargets contBody
                for t in targets do
                    if not (Set.contains t localDefs) && Map.containsKey t defs && not (Set.contains t mustEscape) then
                        mustEscape <- Set.add t mustEscape
                        changed <- true
    mustEscape

/// Rewrite CPS tree: promote must-escape conts to Escaping, convert their AppCont to ClosureCall
let rec private rewriteEscaping (mustEscape: Set<string>) (e: CpsExpr) : CpsExpr =
    match e with
    | CpsLetCont(name, pars, kind, contBody, body) ->
        let newKind = if Set.contains name mustEscape then Escaping else kind
        CpsLetCont(name, pars, newKind,
            rewriteEscaping mustEscape contBody,
            rewriteEscaping mustEscape body)
    | CpsAppCont(cont, args) when Set.contains cont mustEscape ->
        let retVar = sprintf "_esc_%s" cont
        CpsClosureCall(retVar, CpsVar cont, args, CpsHalt(CpsVar retVar))
    | CpsLetVal(v, value, body) -> CpsLetVal(v, value, rewriteEscaping mustEscape body)
    | CpsLetPrim(v, p, args, body) -> CpsLetPrim(v, p, args, rewriteEscaping mustEscape body)
    | CpsLetLoad(v, w, ptr, body) -> CpsLetLoad(v, w, ptr, rewriteEscaping mustEscape body)
    | CpsStore(w, ptr, value, body) -> CpsStore(w, ptr, value, rewriteEscaping mustEscape body)
    | CpsLetAllocBox(v, init, body) -> CpsLetAllocBox(v, init, rewriteEscaping mustEscape body)
    | CpsLetLoadBox(v, b, body) -> CpsLetLoadBox(v, b, rewriteEscaping mustEscape body)
    | CpsStoreBox(b, v, body) -> CpsStoreBox(b, v, rewriteEscaping mustEscape body)
    | CpsLetMakeClosure(v, f, caps, body) -> CpsLetMakeClosure(v, f, caps, rewriteEscaping mustEscape body)
    | CpsLetEnvGet(v, s, body) -> CpsLetEnvGet(v, s, rewriteEscaping mustEscape body)
    | CpsLetJsPropGet(v, obj, p, body) -> CpsLetJsPropGet(v, obj, p, rewriteEscaping mustEscape body)
    | CpsJsPropSet(obj, p, v, body) -> CpsJsPropSet(obj, p, v, rewriteEscaping mustEscape body)
    | CpsLetJsPropGetDyn(v, obj, k, body) -> CpsLetJsPropGetDyn(v, obj, k, rewriteEscaping mustEscape body)
    | CpsJsPropSetDyn(obj, k, v, body) -> CpsJsPropSetDyn(obj, k, v, rewriteEscaping mustEscape body)
    | CpsLetJsArrayGet(v, arr, idx, body) -> CpsLetJsArrayGet(v, arr, idx, rewriteEscaping mustEscape body)
    | CpsJsArraySet(arr, idx, v, body) -> CpsJsArraySet(arr, idx, v, rewriteEscaping mustEscape body)
    | CpsLetJsNewArray(v, elems, body) -> CpsLetJsNewArray(v, elems, rewriteEscaping mustEscape body)
    | CpsLetJsNewObject(v, props, body) -> CpsLetJsNewObject(v, props, rewriteEscaping mustEscape body)
    | CpsLetThis(v, body) -> CpsLetThis(v, rewriteEscaping mustEscape body)
    | CpsLetJsArgCount(v, body) -> CpsLetJsArgCount(v, rewriteEscaping mustEscape body)
    | CpsLetJsArgsBase(v, body) -> CpsLetJsArgsBase(v, rewriteEscaping mustEscape body)
    | CpsLetFuncAddr(v, f, body) -> CpsLetFuncAddr(v, f, rewriteEscaping mustEscape body)
    | CpsLetICGet(v, obj, h, ic, body) -> CpsLetICGet(v, obj, h, ic, rewriteEscaping mustEscape body)
    | CpsCall(v, f, args, body) -> CpsCall(v, f, args, rewriteEscaping mustEscape body)
    | CpsCallIndirect(v, addr, args, body) -> CpsCallIndirect(v, addr, args, rewriteEscaping mustEscape body)
    | CpsClosureCall(v, clo, args, body) -> CpsClosureCall(v, clo, args, rewriteEscaping mustEscape body)
    | CpsJsCall(v, f, t, args, body) -> CpsJsCall(v, f, t, args, rewriteEscaping mustEscape body)
    | CpsJsCallIndirect(v, addr, t, args, body) -> CpsJsCallIndirect(v, addr, t, args, rewriteEscaping mustEscape body)
    | CpsIf(c, thn, els) -> CpsIf(c, rewriteEscaping mustEscape thn, rewriteEscaping mustEscape els)
    | CpsTry(body, catches, catchAll) ->
        CpsTry(rewriteEscaping mustEscape body,
               catches |> List.map (fun (tag, pars, h) -> (tag, pars, rewriteEscaping mustEscape h)),
               catchAll |> Option.map (rewriteEscaping mustEscape))
    | CpsLetRec(funs, body) ->
        CpsLetRec(
            funs |> List.map (fun f -> { f with Body = rewriteEscaping mustEscape f.Body }),
            rewriteEscaping mustEscape body)
    | CpsAppCont _ | CpsHalt _ | CpsThrow _ | CpsRethrow _ -> e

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
        let childSet = Set.ofList children
        // Collect all CFG successors from bid's dom subtree that are siblings
        let rec subtreeTargets bid =
            let succs = (Map.find bid ssa.Blocks).Succs
            let direct = succs |> List.filter (fun s -> Set.contains s childSet)
            let sub = Map.tryFind bid dom.DomChildren |> Option.defaultValue []
            List.fold (fun acc c -> acc @ subtreeTargets c) direct sub
        // Build edges: if A's subtree targets B (A≠B), B must come before A
        let edges =
            children |> List.collect (fun c ->
                subtreeTargets c |> List.distinct
                |> List.filter (fun t -> t <> c)
                |> List.map (fun t -> (t, c)))
        let fwd = edges |> List.fold (fun m (src, dst) ->
            Map.add src (dst :: (Map.tryFind src m |> Option.defaultValue [])) m) Map.empty
        let inDeg = edges |> List.fold (fun m (_, dst) ->
            Map.add dst ((Map.tryFind dst m |> Option.defaultValue 0) + 1) m) Map.empty
        // Kahn's algorithm (functional)
        let ready = children |> List.filter (fun c ->
            Map.tryFind c inDeg |> Option.defaultValue 0 = 0)
        let rec kahn queue inDeg acc =
            match queue with
            | [] -> List.rev acc
            | n :: rest ->
                let neighbors = Map.tryFind n fwd |> Option.defaultValue []
                let inDeg', newReady =
                    neighbors |> List.fold (fun (deg, rdy) m ->
                        let d = (Map.tryFind m deg |> Option.defaultValue 0) - 1
                        (Map.add m d deg, if d = 0 then m :: rdy else rdy)) (inDeg, [])
                kahn (rest @ newReady) inDeg' (n :: acc)
        let sorted = kahn ready inDeg []
        // Append any cycle members in original order (shouldn't happen with valid CFGs)
        let sortedSet = Set.ofList sorted
        sorted @ (children |> List.filter (fun c -> not (Set.contains c sortedSet)))

// ============================================================================
// Main readoff: walk dominator tree, emit CpsExpr
// ============================================================================

/// Read off CPS from an SSA CFG by walking the dominator tree.
/// Each block becomes a CpsLetCont; children in the dom tree are nested.
let emitFunction (ssa: SSACFG) (dom: DomInfo) : CpsFunDef =
    let loopHeaders = findLoopHeaders ssa dom

    /// Emit block B as a CpsLetCont, with its dom-tree children nested inside.
    /// Returns a function that wraps `inBody` (the code that should see K_B in scope).
    let rec emitBlock (bid: BlockId) (inBody: CpsExpr) : CpsExpr =
        let block = Map.find bid ssa.Blocks
        let kName = contName bid
        let phiParams = block.Phis |> List.map (fun p -> p.Result)

        let kind = if Set.contains bid loopHeaders then OneShot else OneShot

        // Build the block body: statements wrap around (children wrap around terminator).
        // This ordering ensures that when a child is a loop header, the letcont's
        // body (after 'in') is a bare AppCont, which LowerToLowIR requires for Label/Goto.
        let termCps = emitTerm ssa bid block.Term
        let children = Map.tryFind bid dom.DomChildren |> Option.defaultValue []
                       |> sortDomChildren ssa dom
        let childrenBody =
            List.foldBack (fun childId innerBody ->
                emitBlock childId innerBody) children termCps
        let blockBody = emitStmts block.Stmts childrenBody

        CpsLetCont(kName, phiParams, kind, blockBody, inBody)

    // The entry block is special: its body is the function body.
    // Statements wrap around (children wrap around terminator).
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
    let loopHeaders = findLoopHeaders ssa dom

    let rec emitBlock (bid: BlockId) (inBody: CpsExpr) : CpsExpr =
        let block = Map.find bid ssa.Blocks
        let kName = contName bid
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
    fixupEscaping (emitStmts entryBlock.Stmts childrenBody)
