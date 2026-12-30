/// Dominator analysis: thin adapter delegating to freestanding Rbt.Compiler.Core.Dominators.
module Js.IR.Dominators

open Js.IR.CfgIR
open Js.IR.CFG

module CoreBlockId = Rbt.Compiler.Core.BlockId
module CoreDenseMap = Rbt.Compiler.Core.DenseMap
module CoreCfg = Rbt.Compiler.Core.Cfg
module CoreDom = Rbt.Compiler.Core.Dominators

// ============================================================================
// Dominator info
// ============================================================================

type DomInfo = {
    /// Immediate dominator of each block (entry has no idom)
    IDom: System.Collections.Generic.Dictionary<BlockId, BlockId>
    /// Dominance frontier of each block
    DomFrontier: System.Collections.Generic.Dictionary<BlockId, Set<BlockId>>
    /// Children in dominator tree, in ascending block order (blocks with children only)
    DomChildren: System.Collections.Generic.Dictionary<BlockId, BlockId list>
    /// Pre-order traversal of dominator tree
    DomPreorder: BlockId list
    /// DFS in-number for interval dominance queries
    DomIn: System.Collections.Generic.Dictionary<BlockId, int>
    /// DFS out-number for interval dominance queries
    DomOut: System.Collections.Generic.Dictionary<BlockId, int>
}

// ============================================================================
// FunCFG -> Rbt.Compiler.Core.CfgView adapter
// ============================================================================

/// Build a compact 0..N-1 Rbt.Compiler.Core.CfgView over cfg.Blocks (sorted in ascending
/// BlockId order via Map iteration), combining normal Succs followed by ExnSucc.
let private toCoreCfgView (cfg: FunCFG) : Rbt.Compiler.Core.CfgView * BlockId[] =
    let n = cfg.Blocks.Count
    let idxToBid = Array.zeroCreate<BlockId> n
    let bidToIdx = System.Collections.Generic.Dictionary<BlockId, int>(n)
    let mutable k = 0
    for KeyValue(bid, _) in cfg.Blocks do
        idxToBid.[k] <- bid
        bidToIdx.Add(bid, k)
        k <- k + 1

    let succsMap = CoreDenseMap.createForBlocks n
    let seen = System.Collections.Generic.HashSet<int>()
    let buf = ResizeArray<Rbt.Compiler.Core.BlockId>()
    let mutable i = 0
    for KeyValue(_, block) in cfg.Blocks do
        seen.Clear()
        buf.Clear()
        let mutable idx = 0
        for succ in block.Succs do
            if bidToIdx.TryGetValue(succ, &idx) && seen.Add(idx) then
                buf.Add(CoreBlockId.ofIndex idx)
        match block.ExnSucc with
        | Some h when bidToIdx.TryGetValue(h, &idx) && seen.Add(idx) ->
            buf.Add(CoreBlockId.ofIndex idx)
        | _ -> ()
        CoreDenseMap.set succsMap (CoreBlockId.ofIndex i) (buf.ToArray())
        i <- i + 1

    let mutable entryIdx = -1
    let entryId =
        if bidToIdx.TryGetValue(cfg.Entry, &entryIdx) then CoreBlockId.ofIndex entryIdx
        else CoreBlockId.invalid

    let view : Rbt.Compiler.Core.CfgView =
        { Entry = entryId
          BlockCount = n
          Succs = succsMap }
    view, idxToBid

// ============================================================================
// Reverse postorder & dominator tree preorder
// ============================================================================

let reversePostorder (cfg: FunCFG) : BlockId list =
    let view, idxToBid = toCoreCfgView cfg
    if not (CoreBlockId.isValid view.Entry) then [cfg.Entry]
    else
        let order = CoreCfg.rpo view
        List.init order.Length (fun i -> idxToBid.[CoreBlockId.index order.[i]])

let private preorderFrom (root: BlockId) (tryGetChildren: BlockId -> BlockId list option) : BlockId list =
    let result = ResizeArray<BlockId>()
    let stack = System.Collections.Generic.Stack<BlockId>()
    stack.Push(root)
    while stack.Count > 0 do
        let bid = stack.Pop()
        result.Add(bid)
        match tryGetChildren bid with
        | Some kids ->
            for child in List.rev kids do stack.Push(child)
        | None -> ()
    Seq.toList result

let domTreePreorder (root: BlockId) (children: Map<BlockId, BlockId list>) : BlockId list =
    preorderFrom root (fun bid -> Map.tryFind bid children)

// ============================================================================
// Dominators & Cytron dominance frontiers (via Rbt.Compiler.Core.Dominators)
// ============================================================================

/// Compute immediate dominators, dominance frontiers, dominator tree, and
/// interval numbers by delegating to Rbt.Compiler.Core.Dominators.computeChk.
let computeDominators (cfg: FunCFG) : DomInfo =
    let view, idxToBid = toCoreCfgView cfg
    if not (CoreBlockId.isValid view.Entry) then
        raise (System.Collections.Generic.KeyNotFoundException(sprintf "Entry block %d not found in CFG" cfg.Entry))

    let coreDom = CoreDom.computeChk view
    let reachable = coreDom.RpoOrder
    let rCount = reachable.Length

    let idom = System.Collections.Generic.Dictionary<BlockId, BlockId>(max 0 (rCount - 1))
    let domChildren = System.Collections.Generic.Dictionary<BlockId, BlockId list>()
    let domIn = System.Collections.Generic.Dictionary<BlockId, int>(rCount)
    let domOut = System.Collections.Generic.Dictionary<BlockId, int>(rCount)

    for cb in reachable do
        let bid = idxToBid.[CoreBlockId.index cb]
        match CoreDenseMap.tryGet coreDom.Idom cb with
        | ValueSome parentCb -> idom.Add(bid, idxToBid.[CoreBlockId.index parentCb])
        | ValueNone -> ()

        match CoreDenseMap.tryGet coreDom.DomChildren cb with
        | ValueSome kids when kids.Length > 0 ->
            // Preserve ascending BlockId order and omit leaf blocks.
            let sorted = Array.map (fun c -> idxToBid.[CoreBlockId.index c]) kids
            Array.sortInPlace sorted
            domChildren.Add(bid, Array.toList sorted)
        | _ -> ()

        match CoreDenseMap.tryGet coreDom.DomStart cb, CoreDenseMap.tryGet coreDom.DomSize cb with
        | ValueSome startPos, ValueSome size ->
            domIn.Add(bid, startPos)
            domOut.Add(bid, startPos + size)
        | _ -> ()

    let domPreorder =
        if rCount = 0 then []
        else
            preorderFrom cfg.Entry (fun bid ->
                match domChildren.TryGetValue(bid) with
                | true, kids -> Some kids
                | false, _ -> None)

    let domFrontier = System.Collections.Generic.Dictionary<BlockId, Set<BlockId>>(idxToBid.Length)
    for i = 0 to idxToBid.Length - 1 do
        let bid = idxToBid.[i]
        let dfSet =
            match CoreDenseMap.tryGet coreDom.DomFrontier (CoreBlockId.ofIndex i) with
            | ValueSome frontier when frontier.Length > 0 ->
                frontier |> Array.map (fun f -> idxToBid.[CoreBlockId.index f]) |> Set.ofArray
            | _ -> Set.empty
        domFrontier.Add(bid, dfSet)

    { IDom = idom
      DomFrontier = domFrontier
      DomChildren = domChildren
      DomPreorder = domPreorder
      DomIn = domIn
      DomOut = domOut }

/// Compute dominance frontiers (already computed by computeDominators via
/// Rbt.Compiler.Core.Dominators.computeChk; recomputes if DomFrontier is empty).
let computeDomFrontiers (cfg: FunCFG) (dom: DomInfo) : DomInfo =
    if dom.DomFrontier.Count = cfg.Blocks.Count then dom
    else
        let computed = computeDominators cfg
        { dom with DomFrontier = computed.DomFrontier }

// ============================================================================
// Queries
// ============================================================================

/// Check if block A dominates block B (O(1) interval lookup).
let dominates (dom: DomInfo) (_entry: BlockId) (a: BlockId) (b: BlockId) : bool =
    if a = b then true
    else
        let mutable aIn = 0
        let mutable aOut = 0
        let mutable bIn = 0
        dom.DomIn.TryGetValue(a, &aIn) && dom.DomOut.TryGetValue(a, &aOut) && dom.DomIn.TryGetValue(b, &bIn)
        && aIn <= bIn && bIn < aOut
