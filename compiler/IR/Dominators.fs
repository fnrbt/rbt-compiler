/// Dominator analysis: iterative dominators + Cytron dominance frontiers
module Js.IR.Dominators

open Js.IR.CfgIR
open Js.IR.CFG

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
// Reverse postorder computation
// ============================================================================

let reversePostorder (cfg: FunCFG) : BlockId list =
    let visited = System.Collections.Generic.HashSet<BlockId>()
    let postorder = ResizeArray<BlockId>()
    let stack = System.Collections.Generic.Stack<struct (BlockId * bool)>()
    stack.Push(struct (cfg.Entry, false))
    while stack.Count > 0 do
        let struct (bid, finished) = stack.Pop()
        if finished then
            postorder.Add(bid)
        elif visited.Add(bid) then
            stack.Push(struct (bid, true))
            match Map.tryFind bid cfg.Blocks with
            | Some block ->
                match block.ExnSucc with
                | Some h -> stack.Push(struct (h, false))
                | None -> ()
                // Stack order is the reverse of the recursive DFS successor order.
                for succ in List.rev block.Succs do
                    stack.Push(struct (succ, false))
            | None -> ()
    postorder |> Seq.toList |> List.rev
// ============================================================================
// Dominator tree preorder
// ============================================================================

let domTreePreorder (root: BlockId) (children: Map<BlockId, BlockId list>) : BlockId list =
    let result = ResizeArray<BlockId>()
    let stack = System.Collections.Generic.Stack<BlockId>()
    stack.Push(root)
    while stack.Count > 0 do
        let bid = stack.Pop()
        result.Add(bid)
        match Map.tryFind bid children with
        | Some kids ->
            for child in List.rev kids do stack.Push(child)
        | None -> ()
    Seq.toList result
// ============================================================================
// Lengauer-Tarjan immediate dominators
// ============================================================================

/// Compute immediate dominators with DFS semidominators and a compressed
/// ancestor forest. Repeated CHK idom intersections on nested shortcuts can
/// traverse a quadratic number of ancestors despite a linear-size CFG.
let computeDominators (cfg: FunCFG) : DomInfo =
    // DFS numbers are compact even when block IDs have large gaps.
    let vertices = ResizeArray<BlockId>()
    vertices.Add(cfg.Entry) // unused slot zero; DFS root is numbered one
    let indices = System.Collections.Generic.Dictionary<BlockId, int>(cfg.Blocks.Count)
    let parents = ResizeArray<int>()
    parents.Add(0)
    let blocks = ResizeArray<Block>()
    blocks.Add(Unchecked.defaultof<Block>)
    let pending = System.Collections.Generic.Stack<struct (BlockId * int)>()
    pending.Push(struct (cfg.Entry, 0))
    while pending.Count > 0 do
        let struct (bid, parent) = pending.Pop()
        if not (indices.ContainsKey(bid)) then
            let i = vertices.Count
            indices.Add(bid, i)
            vertices.Add(bid)
            parents.Add(parent)
            let block = Map.find bid cfg.Blocks
            blocks.Add(block)
            match block.ExnSucc with
            | Some h -> pending.Push(struct (h, i))
            | None -> ()
            for succ in List.rev block.Succs do
                pending.Push(struct (succ, i))

    let count = vertices.Count
    let semi = Array.init count id
    let label = Array.init count id
    let ancestor = Array.zeroCreate<int> count
    let idom = Array.zeroCreate<int> count
    let buckets = Array.zeroCreate<ResizeArray<int>> count
    let path = ResizeArray<int>()

    let eval v =
        if ancestor.[v] = 0 then label.[v]
        else
            path.Clear()
            let mutable w = v
            while ancestor.[ancestor.[w]] <> 0 do
                path.Add(w)
                w <- ancestor.[w]
            for j = path.Count - 1 downto 0 do
                let x = path.[j]
                let a = ancestor.[x]
                if semi.[label.[a]] < semi.[label.[x]] then
                    label.[x] <- label.[a]
                ancestor.[x] <- ancestor.[a]
            label.[v]

    for i = count - 1 downto 2 do
        for pred in blocks.[i].Preds do
            let mutable p = 0
            if indices.TryGetValue(pred, &p) then
                let u = eval p
                if semi.[u] < semi.[i] then semi.[i] <- semi.[u]
        let s = semi.[i]
        if isNull buckets.[s] then buckets.[s] <- ResizeArray<int>()
        buckets.[s].Add(i)
        let parent = parents.[i]
        ancestor.[i] <- parent
        let bucket = buckets.[parent]
        if not (isNull bucket) then
            for v in bucket do
                let u = eval v
                idom.[v] <- if semi.[u] < semi.[v] then u else parent
            bucket.Clear()

    let idomClean = System.Collections.Generic.Dictionary<BlockId, BlockId>(max 0 (count - 2))
    for i = 2 to count - 1 do
        if idom.[i] <> semi.[i] then
            idom.[i] <- idom.[idom.[i]]
        idomClean.Add(vertices.[i], vertices.[idom.[i]])
    // Dominator tree children, by DFS number, each list in ascending block order:
    // prepend the children in descending block order.
    let byBlock = Array.init (max 0 (count - 2)) (fun k -> k + 2)
    Array.sortInPlaceBy (fun i -> vertices.[i]) byBlock
    let kids = Array.create count ([]: BlockId list)
    for k = byBlock.Length - 1 downto 0 do
        let i = byBlock.[k]
        let parent = idom.[i]
        kids.[parent] <- vertices.[i] :: kids.[parent]
    let domChildren = System.Collections.Generic.Dictionary<BlockId, BlockId list>()
    for i = 1 to count - 1 do
        if not kids.[i].IsEmpty then domChildren.Add(vertices.[i], kids.[i])

    // Dom tree preorder, and DFS in/out numbers for O(1) dominance queries
    let preorder = ResizeArray<BlockId>(count)
    let domIn = System.Collections.Generic.Dictionary<BlockId, int>(max 0 (count - 1))
    let domOut = System.Collections.Generic.Dictionary<BlockId, int>(max 0 (count - 1))
    let mutable clock = 0
    let stack = System.Collections.Generic.Stack<struct (int * bool)>()
    if count > 1 then stack.Push(struct (1, false))
    while stack.Count > 0 do
        let struct (i, finished) = stack.Pop()
        let bid = vertices.[i]
        if finished then
            domOut.[bid] <- clock
            clock <- clock + 1
        else
            preorder.Add bid
            domIn.[bid] <- clock
            clock <- clock + 1
            stack.Push(struct (i, true))
            for child in List.rev kids.[i] do stack.Push(struct (indices.[child], false))

    { IDom = idomClean
      DomFrontier = System.Collections.Generic.Dictionary()  // computed separately
      DomChildren = domChildren
      DomPreorder = Seq.toList preorder
      DomIn = domIn
      DomOut = domOut }

// ============================================================================
// Cytron dominance frontiers
// ============================================================================

/// Compute dominance frontiers using the algorithm from Cytron et al.
/// For each join point (block with >= 2 predecessors), walk up the
/// dominator tree from each predecessor, adding the join to frontiers.
let computeDomFrontiers (cfg: FunCFG) (dom: DomInfo) : DomInfo =
    // Blocks by position in cfg.Blocks; a runner outside cfg.Blocks ends its walk.
    let position = System.Collections.Generic.Dictionary<BlockId, int>(cfg.Blocks.Count)
    for KeyValue(id, _) in cfg.Blocks do
        position.Add(id, position.Count)
    let frontiers = Array.create position.Count ([]: BlockId list)
    // The join last recorded at each runner. All walks of one join run before the
    // next join's, so "the join is already in the runner's frontier" is exactly
    // "it was the last join recorded there".
    let lastJoin = Array.zeroCreate<int> position.Count
    let mutable join = 0

    // Cytron placement cannot build an entry phi with an initial incoming edge:
    // CoreToCFG gives functions a unique predecessor-free entry. Keep the
    // existing treatment of artificial CFGs with entry backedges.
    // Each walk ends at idom(join); once a join was recorded at a runner,
    // its ancestors were already visited by that walk.
    for KeyValue(bid, block) in cfg.Blocks do
        let preds = block.Preds
        if preds.Length >= 2 then
            join <- join + 1
            let mutable bidIdom = 0
            let hasIdom = dom.IDom.TryGetValue(bid, &bidIdom)
            for p in preds do
                let mutable runner = p
                let mutable walking = true
                while walking && runner <> cfg.Entry && not (hasIdom && runner = bidIdom) do
                    let mutable at = 0
                    if position.TryGetValue(runner, &at) && lastJoin.[at] <> join then
                        lastJoin.[at] <- join
                        frontiers.[at] <- bid :: frontiers.[at]
                        let mutable parent = 0
                        if dom.IDom.TryGetValue(runner, &parent) then runner <- parent
                        else walking <- false
                    else walking <- false // already visited, or unreachable

    let df = System.Collections.Generic.Dictionary<BlockId, Set<BlockId>>(position.Count)
    for KeyValue(bid, at) in position do
        df.Add(bid, (if frontiers.[at].IsEmpty then Set.empty else Set.ofList frontiers.[at]))

    { dom with DomFrontier = df }

// ============================================================================
// Queries
// ============================================================================

/// Check if block A dominates block B (dictionary lookups).
let dominates (dom: DomInfo) (_entry: BlockId) (a: BlockId) (b: BlockId) : bool =
    if a = b then true
    else
        let mutable aIn = 0
        let mutable aOut = 0
        let mutable bIn = 0
        dom.DomIn.TryGetValue(a, &aIn) && dom.DomOut.TryGetValue(a, &aOut) && dom.DomIn.TryGetValue(b, &bIn)
        && aIn <= bIn && bIn < aOut
