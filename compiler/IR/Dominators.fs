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
    let rpoIndex =
        rpo |> List.mapi (fun i bid -> (bid, i)) |> Map.ofList

    // Initialize: entry dominates itself, others undefined
    let mutable idom: Map<BlockId, BlockId> = Map.empty
    idom <- Map.add cfg.Entry cfg.Entry idom

    let intersect (b1: BlockId) (b2: BlockId) : BlockId =
        let mutable finger1 = b1
        let mutable finger2 = b2
        while finger1 <> finger2 do
            while Map.find finger1 rpoIndex > Map.find finger2 rpoIndex do
                finger1 <- Map.find finger1 idom
            while Map.find finger2 rpoIndex > Map.find finger1 rpoIndex do
                finger2 <- Map.find finger2 idom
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
                let processed = preds |> List.tryFind (fun p -> Map.containsKey p idom)
                match processed with
                | None -> ()
                | Some firstPred ->
                    let mutable newIdom = firstPred
                    for p in preds do
                        if p <> firstPred && Map.containsKey p idom then
                            newIdom <- intersect p newIdom
                    match Map.tryFind bid idom with
                    | Some old when old = newIdom -> ()
                    | _ ->
                        idom <- Map.add bid newIdom idom
                        changed <- true

    // Remove self-loop for entry
    let idomClean = Map.remove cfg.Entry idom

    // Build dominator tree children
    let domChildren =
        idomClean
        |> Map.toList
        |> List.map (fun (child, parent) -> (parent, child))
        |> List.groupBy fst
        |> List.map (fun (parent, pairs) -> (parent, pairs |> List.map snd))
        |> Map.ofList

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
    let mutable df: Map<BlockId, Set<BlockId>> = Map.empty
    for KeyValue(id, _) in cfg.Blocks do
        df <- Map.add id Set.empty df

    for KeyValue(bid, block) in cfg.Blocks do
        let preds = block.Preds
        if preds.Length >= 2 then
            for p in preds do
                let mutable runner = p
                // Walk up the dom tree until we reach bid's immediate dominator
                let bidIdom = Map.tryFind bid dom.IDom
                while Some runner <> bidIdom && runner <> cfg.Entry do
                    let current = Map.tryFind runner df |> Option.defaultValue Set.empty
                    df <- Map.add runner (Set.add bid current) df
                    match Map.tryFind runner dom.IDom with
                    | Some parent -> runner <- parent
                    | None -> runner <- cfg.Entry  // stop at entry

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
