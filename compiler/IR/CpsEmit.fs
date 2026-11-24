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

/// -0 is integral and in range but has no Smi: it stays a (permanent) heap number.
let private floatToSmiConst (f: float) : int64 option =
    if System.Double.IsFinite f && not (f = 0.0 && System.Double.IsNegative f) then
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

// ============================================================================
// Block naming
// ============================================================================

let private contName (bid: BlockId) : Ident =
    Ident.gen ("K_B" + string bid)

// ============================================================================
// Statement → CpsExpr (thread body as continuation)
// ============================================================================

let private callGen = CpsGen()
let getCpsCounter () = callGen.Counter

let private emitStmt (s: Stmt) (body: CpsExpr) : CpsExpr =
    match s with
    | SLet(vars, expr) ->
        let v = if vars.IsEmpty then Ident.gen "_unused" else List.head vars
        // An SSA binding already scopes the remaining statements. Only a call
        // that transfers control needs a named return continuation.
        match expr with
        | EAtom a -> CpsLetVal(v, atomToValue a, body)
        | EOp(op, args) -> CpsLetPrim(v, CpsOp op, atomsToValues args, body)
        | EJsOp(op, args) -> CpsLetPrim(v, CpsJsOp op, atomsToValues args, body)
        | ELoad(w, lk, ptr) -> CpsLetLoad(v, w, lk, atomToValue ptr, body)
        | EJsPropGet(obj, prop) -> CpsLetJsPropGet(v, atomToValue obj, prop, body)
        | EJsPropGetDyn(obj, key) -> CpsLetJsPropGetDyn(v, atomToValue obj, atomToValue key, body)
        | EJsNewArray elems -> CpsLetJsNewArray(v, atomsToValues elems, body)
        | EFuncAddr name -> CpsLetFuncAddr(v, name, body)
        | EICGet(obj, h, ic) -> CpsLetICGet(v, atomToValue obj, h, ic, body)
        | EAllocBox a -> CpsLetAllocBox(v, atomToValue a, body)
        | ELoadBox a -> CpsLetLoadBox(v, atomToValue a, body)
        | EMakeClosure(f, caps) -> CpsLetMakeClosure(v, f, atomsToValues caps, body)
        | EEnvGet slot -> CpsLetEnvGet(v, slot, body)
    | SStore(w, ptr, v) -> CpsStore(w, atomToValue ptr, atomToValue v, body)
    | SJsPropSet(obj, prop, v) -> CpsJsPropSet(atomToValue obj, prop, atomToValue v, body)
    | SJsPropSetDyn(obj, key, v) -> CpsJsPropSetDyn(atomToValue obj, atomToValue key, atomToValue v, body)
    | SStoreBox(b, v) -> CpsStoreBox(atomToValue b, atomToValue v, body)
    | SCall(r, f, args) ->
        let k = callGen.Fresh("K_call")
        CpsLetCont(k, [r], OneShot, body, CpsAppFun(f, atomsToValues args, k))
    | SCallIndirect(r, addr, args) ->
        let k = callGen.Fresh("K_calli")
        CpsLetCont(k, [r], OneShot, body, CpsAppFunIndirect(atomToValue addr, atomsToValues args, k))
    | SJsCall(r, f, args) ->
        let k = callGen.Fresh("K_js_call")
        CpsLetCont(k, [r], OneShot, body, CpsAppJsFun(f, atomsToValues args, k))
    | SJsCallIndirect(r, addr, args) ->
        let k = callGen.Fresh("K_js_calli")
        CpsLetCont(k, [r], OneShot, body, CpsAppJsFunIndirect(atomToValue addr, atomsToValues args, k))
    | SJsClosureCall(r, clo, args) ->
        let k = callGen.Fresh("K_js_clo")
        CpsLetCont(k, [r], OneShot, body, CpsAppJsClosure(atomToValue clo, atomsToValues args, k))
    | SInternalClosureCall(r, clo, args) ->
        let k = callGen.Fresh("K_clo")
        CpsLetCont(k, [r], OneShot, body, CpsAppInternalClosure(atomToValue clo, atomsToValues args, k))
    | SBuiltin(_, name, _) ->
        failwithf
            "CpsEmit requires explicit SSemanticBuiltin nodes before lowering; found legacy builtin '%s'"
            name
    | SSemanticBuiltin(r, builtin, args) ->
        CfgIR.requireStmtSemanticDomain "CpsEmit.emitStmt" s |> ignore
        CpsLetPrim(r, CpsSemanticBuiltin builtin, atomsToValues args, body)
    | SIntrinsic(r, intr, args) -> CpsLetPrim(r, CpsIntrinsic intr, atomsToValues args, body)
    | SSet _ ->
        // Should not exist after SSA — SSet is converted to SLet during rename
        failwith "SSet should not exist after SSA construction"
    | SPushCatch handlerBlock -> CpsPushCatch(contName handlerBlock, body)
    | SPopCatch -> CpsPopCatch body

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

let private emitEdge (ssa: SSACFG) (inlineLeaves: System.Collections.Generic.Dictionary<BlockId, CpsExpr>)
                     (bid: BlockId) (target: BlockId) : CpsExpr =
    match inlineLeaves.TryGetValue target with
    | true, body -> body
    | _ -> CpsAppCont(contName target, phiArgsForEdge ssa bid target)

let private emitTerm (ssa: SSACFG) (inlineLeaves: System.Collections.Generic.Dictionary<BlockId, CpsExpr>)
                     (bid: BlockId) (t: Term) : CpsExpr =
    match t with
    | TGoto target -> emitEdge ssa inlineLeaves bid target
    | TIfTaggedBool(cond, thenBlock, elseBlock) ->
        CpsIfTaggedBool(atomToValue cond,
                        emitEdge ssa inlineLeaves bid thenBlock,
                        emitEdge ssa inlineLeaves bid elseBlock)
    | TIfRawBool(cond, thenBlock, elseBlock) ->
        CpsIfRawBool(atomToRawBoolValue cond,
                     emitEdge ssa inlineLeaves bid thenBlock,
                     emitEdge ssa inlineLeaves bid elseBlock)
    | TReturn a -> CpsHalt(atomToValue a)
    | THalt a -> CpsHalt(atomToValue a)
    | TThrow(tag, payload) -> CpsThrow(tag, atomsToValues payload)


// ============================================================================
// Sort dom-tree children to respect CPS scoping
// ============================================================================

/// Sort dom-tree siblings so that a continuation is in scope at every jump to
/// it from a different child's subtree. Inspect the target child's incoming
/// CFG edges instead of repeatedly walking entire dominator subtrees.
let private sortDomChildren (ssa: SSACFG) (dom: DomInfo) (parent: BlockId) (children: BlockId list) : BlockId list =
    if children.Length <= 1 then children
    else
        let indexed = children |> List.toArray
        let byDomIn = Array.copy indexed
        Array.sortInPlaceBy (fun bid -> dom.DomIn.[bid]) byDomIn
        let childIn = byDomIn |> Array.map (fun bid -> dom.DomIn.[bid])
        let parentIn = dom.DomIn.[parent]
        let parentOut = dom.DomOut.[parent]
        let childIndex = System.Collections.Generic.Dictionary<BlockId, int>(indexed.Length)
        for i = 0 to indexed.Length - 1 do
            childIndex.[indexed.[i]] <- i

        // Each predecessor belongs to at most one child subtree. DomIn/Out
        // let us identify that child in logarithmic time without walking the
        // subtree once for every branching ancestor (quadratic on a comb).
        let ownerOf (pred: BlockId) =
            let mutable predIn = 0
            match dom.DomIn.TryGetValue(pred, &predIn) with
            | true when parentIn < predIn && predIn < parentOut ->
                let mutable lo = 0
                let mutable hi = childIn.Length
                while lo < hi do
                    let mid = lo + (hi - lo) / 2
                    if childIn.[mid] <= predIn then lo <- mid + 1
                    else hi <- mid
                let owner = byDomIn.[lo - 1]
                if predIn < dom.DomOut.[owner] then Some owner else None
            | _ -> None

        // target -> sources, ordered by the original child order so that
        // Kahn's FIFO tie-break and the cycle fallback remain deterministic.
        let fwd = Array.init indexed.Length (fun _ -> ResizeArray<int>())
        let inDeg = Array.zeroCreate indexed.Length
        let seen = System.Collections.Generic.HashSet<struct (int * int)>()
        for targetIndex = 0 to indexed.Length - 1 do
            let target = indexed.[targetIndex]
            for pred in ssa.Blocks.[target].Preds do
                match ownerOf pred with
                | Some source when source <> target ->
                    let sourceIndex = childIndex.[source]
                    if seen.Add(struct (targetIndex, sourceIndex)) then
                        fwd.[targetIndex].Add(sourceIndex)
                        inDeg.[sourceIndex] <- inDeg.[sourceIndex] + 1
                | _ -> ()
        for neighbors in fwd do
            neighbors.Sort()

        let queue = System.Collections.Generic.Queue<int>()
        for i = 0 to indexed.Length - 1 do
            if inDeg.[i] = 0 then queue.Enqueue(i)
        let sorted = ResizeArray<BlockId>(indexed.Length)
        while queue.Count > 0 do
            let n = queue.Dequeue()
            sorted.Add(indexed.[n])
            for m in fwd.[n] do
                inDeg.[m] <- inDeg.[m] - 1
                if inDeg.[m] = 0 then queue.Enqueue(m)
        // Cyclic dependencies cannot be nested lexically; retain the existing
        // fallback of appending the remaining children in their input order.
        if sorted.Count < indexed.Length then
            let sortedSet = System.Collections.Generic.HashSet<BlockId>(sorted)
            for c in indexed do
                if not (sortedSet.Contains(c)) then sorted.Add(c)
        Seq.toList sorted

// ============================================================================
// Main readoff: walk dominator tree, emit CpsExpr
// ============================================================================

/// Pending sibling chain while constructing one block's CPS body.
type private EmitFrame = {
    Block: SSABlock
    After: CpsExpr option
    Children: BlockId array
    mutable NextChild: int
    mutable ChildrenBody: CpsExpr
}

/// Read off CPS without recursing down a deep dominator tree or a wide sibling
/// list. Process siblings from right to left, exactly as the old foldBack did.
let private emitBody (ssa: SSACFG) (dom: DomInfo) : CpsExpr =
    // A leaf reached through exactly one ordinary edge needs no continuation:
    // splice its already SSA-renamed body into that edge instead. Never inline
    // catch handlers (SPushCatch names their continuation), join points, or
    // blocks with phi parameters. The dom-tree ordering still scopes sibling
    // continuations around the inlined body.
    let handlerTargets = System.Collections.Generic.HashSet<BlockId>()
    for KeyValue(_, block) in ssa.Blocks do
        for stmt in block.Stmts do
            match stmt with
            | SPushCatch handler -> handlerTargets.Add handler |> ignore
            | _ -> ()
    let inlineLeaves = System.Collections.Generic.Dictionary<BlockId, CpsExpr>()
    for KeyValue(bid, block) in ssa.Blocks do
        match block.Preds with
        | [source] when bid <> ssa.Entry && block.Phis.IsEmpty
                        && not (handlerTargets.Contains bid)
                        && not (dom.DomChildren.ContainsKey bid) ->
            let oneEdge =
                match ssa.Blocks.[source].Term with
                | TGoto target -> target = bid
                | TIfRawBool(_, yes, no) | TIfTaggedBool(_, yes, no) ->
                    (yes = bid) <> (no = bid)
                | _ -> false
            if oneEdge then
                inlineLeaves.Add(bid, emitStmts block.Stmts (emitTerm ssa inlineLeaves bid block.Term))
        | _ -> ()
    let frames = System.Collections.Generic.Stack<EmitFrame>()
    let mutable nextBlock = Some(ssa.Entry, None)
    let mutable completed: CpsExpr option = None
    while Option.isSome nextBlock || frames.Count > 0 do
        match nextBlock with
        | Some (bid, after) ->
            let block = ssa.Blocks.[bid]
            let term = emitTerm ssa inlineLeaves bid block.Term
            let children =
                (match dom.DomChildren.TryGetValue bid with
                 | true, kids -> kids
                 | false, _ -> [])
                |> sortDomChildren ssa dom bid
                |> List.filter (fun child -> not (inlineLeaves.ContainsKey child))
                |> List.toArray
            frames.Push {
                Block = block
                After = after
                Children = children
                NextChild = children.Length - 1
                ChildrenBody = term
            }
            nextBlock <- None
        | None ->
            let frame = frames.Peek()
            match completed with
            | Some childBody ->
                frame.ChildrenBody <- childBody
                completed <- None
            | None -> ()
            if frame.NextChild >= 0 then
                let child = frame.Children.[frame.NextChild]
                frame.NextChild <- frame.NextChild - 1
                nextBlock <- Some(child, Some frame.ChildrenBody)
            else
                frames.Pop() |> ignore
                let body = emitStmts frame.Block.Stmts frame.ChildrenBody
                completed <-
                    Some(
                        match frame.After with
                        | Some after ->
                            let pars = frame.Block.Phis |> List.map (fun p -> p.Result)
                            CpsLetCont(contName frame.Block.Id, pars, OneShot, body, after)
                        | None -> body)
    completed.Value

/// Read off CPS from an SSA CFG by walking the dominator tree.
/// Shared and join blocks become CpsLetCont; single-edge leaves are inlined.
let emitFunction (ssa: SSACFG) (dom: DomInfo) : CpsFunDef =
    { Name = ssa.Name
      Params = ssa.Params
      Conv = ssa.Conv
      Body = emitBody ssa dom }

/// Read off CPS for main code (no function wrapper).
let emitMain (ssa: SSACFG) (dom: DomInfo) : CpsExpr =
    emitBody ssa dom
