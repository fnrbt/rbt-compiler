/// CPS readoff: walk the dominator tree over an SSA CFG and emit CpsConvert.CpsExpr.
/// Blocks → CpsLetCont, phis → params, edges → CpsAppCont.
/// Children in the dom tree are nested inside their dominator's CpsLetCont.
module Js.IR.CpsReadoff

open Js.IR.Types
open Js.IR.Core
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
        CpsLetPrim(r, CpsBuiltin "__await", [atomToValue p; CpsVar ap], body)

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
        match phi.Args |> List.tryFind (fun (pred, _) -> pred = srcBlock) with
        | Some(_, atom) -> atomToValue atom
        | None ->
            // No phi arg from this predecessor — use undefined
            CpsConst Tag.Undefined)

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
// Main readoff: walk dominator tree, emit CpsExpr
// ============================================================================

/// Read off CPS from an SSA CFG by walking the dominator tree.
/// Each block becomes a CpsLetCont; children in the dom tree are nested.
let readoffFunction (ssa: SSACFG) (dom: DomInfo) : CpsFunDef =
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
    let childrenBody =
        List.foldBack (fun childId innerBody ->
            emitBlock childId innerBody) entryChildren entryTerm
    let body = emitStmts entryBlock.Stmts childrenBody

    { Name = ssa.Name
      Params = ssa.Params
      Body = body }

/// Read off CPS for main code (no function wrapper)
let readoffMain (ssa: SSACFG) (dom: DomInfo) : CpsExpr =
    let loopHeaders = findLoopHeaders ssa dom

    let rec emitBlock (bid: BlockId) (inBody: CpsExpr) : CpsExpr =
        let block = Map.find bid ssa.Blocks
        let kName = contName bid
        let phiParams = block.Phis |> List.map (fun p -> p.Result)
        let kind = if Set.contains bid loopHeaders then OneShot else OneShot

        let termCps = emitTerm ssa bid block.Term
        let children = Map.tryFind bid dom.DomChildren |> Option.defaultValue []
        let childrenBody =
            List.foldBack (fun childId innerBody ->
                emitBlock childId innerBody) children termCps
        let blockBody = emitStmts block.Stmts childrenBody

        CpsLetCont(kName, phiParams, kind, blockBody, inBody)

    let entryBlock = Map.find ssa.Entry ssa.Blocks
    let entryTerm = emitTerm ssa ssa.Entry entryBlock.Term
    let entryChildren = Map.tryFind ssa.Entry dom.DomChildren |> Option.defaultValue []
    let childrenBody =
        List.foldBack (fun childId innerBody ->
            emitBlock childId innerBody) entryChildren entryTerm
    emitStmts entryBlock.Stmts childrenBody
