/// Dominator analysis: iterative dominators + Cytron dominance frontiers
module Js.IR.Dominators

open Js.IR.CfgIR
open Js.IR.CFG

// ============================================================================
// Dominator info
// ============================================================================

type DomInfo = {
    /// Immediate dominator of each block (entry has no idom)
    IDom: Map<BlockId, BlockId>
    /// Dominance frontier of each block
    DomFrontier: Map<BlockId, Set<BlockId>>
    /// Children in dominator tree
    DomChildren: Map<BlockId, BlockId list>
    /// Pre-order traversal of dominator tree
    DomPreorder: BlockId list
    /// DFS in-number for O(1) dominance queries
    DomIn: Map<BlockId, int>
    /// DFS out-number for O(1) dominance queries
    DomOut: Map<BlockId, int>
}

// ============================================================================
// Reverse postorder computation
// ============================================================================

let reversePostorder (cfg: FunCFG) : BlockId list =
    let visited = System.Collections.Generic.HashSet<BlockId>()
    let postorder = ResizeArray<BlockId>()
    let rec dfs bid =
        if visited.Add(bid) then
            match Map.tryFind bid cfg.Blocks with
            | Some block ->
                for succ in block.Succs do dfs succ
                match block.ExnSucc with
                | Some h -> dfs h
                | None -> ()
            | None -> ()
            postorder.Add(bid)
    dfs cfg.Entry
    postorder |> Seq.toList |> List.rev

// ============================================================================
// Dominator tree preorder
// ============================================================================

let domTreePreorder (root: BlockId) (children: Map<BlockId, BlockId list>) : BlockId list =
    let result = ResizeArray<BlockId>()
    let rec walk bid =
        result.Add(bid)
        match Map.tryFind bid children with
        | Some kids -> for k in kids do walk k
        | None -> ()
    walk root
    Seq.toList result

// ============================================================================
// Cooper-Harvey-Kennedy iterative dominator algorithm
// (simpler than Lengauer-Tarjan, sufficient for CFGs of our size)
// ============================================================================

/// Compute immediate dominators using the iterative algorithm from
/// "A Simple, Fast Dominance Algorithm" by Cooper, Harvey, and Kennedy.
let computeDominators (cfg: FunCFG) : DomInfo =
    // Number blocks in reverse postorder
    let rpo = reversePostorder cfg
    // Find max block id for array sizing
    let maxId = cfg.Blocks |> Seq.fold (fun mx kv -> max mx kv.Key) 0
    let n = maxId + 1

    // Array-based rpoIndex and idom for O(1) access (BlockId = int)
    let rpoIdx = Array.create n -1
    for i = 0 to rpo.Length - 1 do
        rpoIdx.[rpo.[i]] <- i

    let idomArr = Array.create n -1  // -1 = undefined
    idomArr.[cfg.Entry] <- cfg.Entry

    let inline intersect (b1: BlockId) (b2: BlockId) : BlockId =
        let mutable finger1 = b1
        let mutable finger2 = b2
        while finger1 <> finger2 do
            while rpoIdx.[finger1] > rpoIdx.[finger2] do
                finger1 <- idomArr.[finger1]
            while rpoIdx.[finger2] > rpoIdx.[finger1] do
                finger2 <- idomArr.[finger2]
        finger1

    // Iterate until fixed point
    let mutable changed = true
    while changed do
        changed <- false
        for bid in rpo do
            if bid <> cfg.Entry then
                let block = Map.find bid cfg.Blocks
                let preds = block.Preds
                // Find first processed predecessor
                let mutable firstPred = -1
                for p in preds do
                    if firstPred = -1 && idomArr.[p] >= 0 then
                        firstPred <- p
                if firstPred >= 0 then
                    let mutable newIdom = firstPred
                    for p in preds do
                        if p <> firstPred && idomArr.[p] >= 0 then
                            newIdom <- intersect p newIdom
                    if idomArr.[bid] <> newIdom then
                        idomArr.[bid] <- newIdom
                        changed <- true

    // Build idom Map (excluding entry self-loop)
    let mutable idomClean: Map<BlockId, BlockId> = Map.empty
    for i = 0 to n - 1 do
        if i <> cfg.Entry && idomArr.[i] >= 0 then
            idomClean <- Map.add i idomArr.[i] idomClean

    // Build dominator tree children
    let childDict = System.Collections.Generic.Dictionary<BlockId, ResizeArray<BlockId>>()
    for KeyValue(child, parent) in idomClean do
        match childDict.TryGetValue(parent) with
        | true, kids -> kids.Add(child)
        | false, _ ->
            let kids = ResizeArray<BlockId>(4)
            kids.Add(child)
            childDict.[parent] <- kids
    let domChildren =
        childDict |> Seq.fold (fun acc kv -> Map.add kv.Key (Seq.toList kv.Value) acc) Map.empty

    // Dom tree preorder
    let preorder = domTreePreorder cfg.Entry domChildren

    // Compute DFS in/out numbers for O(1) dominance queries
    let mutable domIn: Map<BlockId, int> = Map.empty
    let mutable domOut: Map<BlockId, int> = Map.empty
    let mutable clock = 0
    let rec dfsNumber bid =
        domIn <- Map.add bid clock domIn
        clock <- clock + 1
        match Map.tryFind bid domChildren with
        | Some kids -> for k in kids do dfsNumber k
        | None -> ()
        domOut <- Map.add bid clock domOut
        clock <- clock + 1
    dfsNumber cfg.Entry

    { IDom = idomClean
      DomFrontier = Map.empty  // computed separately
      DomChildren = domChildren
      DomPreorder = preorder
      DomIn = domIn
      DomOut = domOut }

// ============================================================================
// Cytron dominance frontiers
// ============================================================================

/// Compute dominance frontiers using the algorithm from Cytron et al.
/// For each join point (block with >= 2 predecessors), walk up the
/// dominator tree from each predecessor, adding the join to frontiers.
let computeDomFrontiers (cfg: FunCFG) (dom: DomInfo) : DomInfo =
    // Use Dictionary<int, HashSet> for O(1) lookups during the walk
    let dfDict = System.Collections.Generic.Dictionary<BlockId, System.Collections.Generic.HashSet<BlockId>>()
    for KeyValue(id, _) in cfg.Blocks do
        dfDict.[id] <- System.Collections.Generic.HashSet<BlockId>()

    // Pre-compute idom as array for fast lookup
    let maxId = cfg.Blocks |> Seq.fold (fun mx kv -> max mx kv.Key) 0
    let idomArr = Array.create (maxId + 1) -1
    for KeyValue(bid, parent) in dom.IDom do
        idomArr.[bid] <- parent

    for KeyValue(bid, block) in cfg.Blocks do
        let preds = block.Preds
        if preds.Length >= 2 then
            let bidIdom = if bid < idomArr.Length && idomArr.[bid] >= 0 then idomArr.[bid] else -1
            for p in preds do
                let mutable runner = p
                while runner <> bidIdom && runner <> cfg.Entry do
                    let hs = dfDict.[runner]
                    if not (hs.Add(bid)) then
                        () // already in set, but still need to walk up
                    if runner < idomArr.Length && idomArr.[runner] >= 0 then
                        runner <- idomArr.[runner]
                    else
                        runner <- cfg.Entry  // stop at entry

    // Convert to Map<BlockId, Set<BlockId>>
    let mutable df = Map.empty
    for KeyValue(bid, hs) in dfDict do
        df <- Map.add bid (hs |> Set.ofSeq) df

    { dom with DomFrontier = df }

// ============================================================================
// Queries
// ============================================================================

/// Check if block A dominates block B (O(1) using DFS in/out numbers)
let dominates (dom: DomInfo) (_entry: BlockId) (a: BlockId) (b: BlockId) : bool =
    if a = b then true
    else
        match Map.tryFind a dom.DomIn, Map.tryFind a dom.DomOut,
              Map.tryFind b dom.DomIn with
        | Some aIn, Some aOut, Some bIn ->
            aIn <= bIn && bIn < aOut
        | _ -> false

/// Get all blocks dominated by a given block
let dominatedBy (dom: DomInfo) (bid: BlockId) : BlockId list =
    let result = ResizeArray<BlockId>()
    let rec collect b =
        result.Add(b)
        match Map.tryFind b dom.DomChildren with
        | Some kids -> for k in kids do collect k
        | None -> ()
    collect bid
    Seq.toList result
