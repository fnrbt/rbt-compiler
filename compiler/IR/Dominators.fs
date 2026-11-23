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
    /// DFS in-number for interval dominance queries (Map lookup O(log V))
    DomIn: Map<BlockId, int>
    /// DFS out-number for interval dominance queries
    DomOut: Map<BlockId, int>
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
        for pred in cfg.Blocks.[vertices.[i]].Preds do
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

    let mutable idomClean: Map<BlockId, BlockId> = Map.empty
    for i = 2 to count - 1 do
        if idom.[i] <> semi.[i] then
            idom.[i] <- idom.[idom.[i]]
        idomClean <- Map.add vertices.[i] vertices.[idom.[i]] idomClean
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
    let stack = System.Collections.Generic.Stack<struct (BlockId * bool)>()
    stack.Push(struct (cfg.Entry, false))
    while stack.Count > 0 do
        let struct (bid, finished) = stack.Pop()
        if finished then
            domOut <- Map.add bid clock domOut
            clock <- clock + 1
        else
            domIn <- Map.add bid clock domIn
            clock <- clock + 1
            stack.Push(struct (bid, true))
            match Map.tryFind bid domChildren with
            | Some kids ->
                for child in List.rev kids do stack.Push(struct (child, false))
            | None -> ()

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
    let dfDict = System.Collections.Generic.Dictionary<BlockId, System.Collections.Generic.HashSet<BlockId>>()
    for KeyValue(id, _) in cfg.Blocks do
        dfDict.[id] <- System.Collections.Generic.HashSet<BlockId>()

    // Cytron placement cannot build an entry phi with an initial incoming edge:
    // CoreToCFG gives functions a unique predecessor-free entry. Keep the
    // existing treatment of artificial CFGs with entry backedges.
    // Each walk ends at idom(join); once a join was recorded at a runner,
    // its ancestors were already visited by that walk.
    for KeyValue(bid, block) in cfg.Blocks do
        let preds = block.Preds
        if preds.Length >= 2 then
            let bidIdom = Map.tryFind bid dom.IDom
            for p in preds do
                let mutable runner = p
                let mutable walking = true
                while walking && runner <> cfg.Entry && Some runner <> bidIdom do
                    match dfDict.TryGetValue(runner) with
                    | true, frontier when frontier.Add(bid) ->
                        match Map.tryFind runner dom.IDom with
                        | Some parent -> runner <- parent
                        | None -> walking <- false
                    | _ -> walking <- false // already visited, or unreachable

    let mutable df = Map.empty
    for KeyValue(bid, hs) in dfDict do
        df <- Map.add bid (hs |> Set.ofSeq) df

    { dom with DomFrontier = df }

// ============================================================================
// Queries
// ============================================================================

/// Check if block A dominates block B (O(log V) Map lookups).
let dominates (dom: DomInfo) (_entry: BlockId) (a: BlockId) (b: BlockId) : bool =
    if a = b then true
    else
        match Map.tryFind a dom.DomIn, Map.tryFind a dom.DomOut,
              Map.tryFind b dom.DomIn with
        | Some aIn, Some aOut, Some bIn ->
            aIn <= bIn && bIn < aOut
        | _ -> false
