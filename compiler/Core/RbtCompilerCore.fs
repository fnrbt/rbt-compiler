namespace Rbt.Compiler.Core

// =============================================================================
// Rbt.Compiler.Core — Freestanding Opaque-ID À La Carte Compiler Pass Library
// =============================================================================
// 100% pure F#, zero BCL/JS/GC deps — compiles BOTH natively via `rbtc --kernel`
// to `.rbo` (0 undefined symbols, zero .NET, usable inside RBT-OS & Rbt.Gpu.rbo)
// AND on `.NET 10` (for host tools and rbtc itself).
//
// Submodules:
//   - Rbt.Compiler.Core           : Opaque [<Struct>] IDs + DenseBitset + DenseMap
//   - Rbt.Compiler.Core.Cfg       : RPO, preds, isDag, backEdges, naturalLoops
//   - Rbt.Compiler.Core.Dominators: CHK & Lengauer-Tarjan idom, DomStart/DomSize
//                                   O(1) dominates, Cytron dominance frontiers
//   - Rbt.Compiler.Core.Ssa       : Cytron iterated-DF phi placement + dom-tree rename
//   - Rbt.Compiler.Core.Liveness  : Block live-in/out + loop-extended live intervals
//   - Rbt.Compiler.Core.RegAlloc  : Scalar bitset coloring + contiguous multi-reg scan
//   - Rbt.Compiler.Core.ConstTime : Secret taint verification, branchless CT primitives,
//                                   and secret register + stack-slot scrub planning
// =============================================================================

// =============================================================================
// 1. Opaque [<Struct>] IDs (private constructors, ZERO arithmetic operators)
// =============================================================================

[<Struct>]
type BlockId = private BlockId of int

[<Struct>]
type VRegId = private VRegId of int

[<Struct>]
type InstrId = private InstrId of int

[<Struct>]
type PhysReg = private PhysReg of int

[<Struct>]
type SpillSlot = private SpillSlot of int

module BlockId =
    let invalid = BlockId -1
    let isValid (BlockId i) = i >= 0
    let index (BlockId i) = i
    let ofIndex (i: int) = if i < 0 then invalid else BlockId i

module VRegId =
    let invalid = VRegId -1
    let isValid (VRegId i) = i >= 0
    let index (VRegId i) = i
    let ofIndex (i: int) = if i < 0 then invalid else VRegId i

module InstrId =
    let invalid = InstrId -1
    let isValid (InstrId i) = i >= 0
    let index (InstrId i) = i
    let ofIndex (i: int) = if i < 0 then invalid else InstrId i

module PhysReg =
    let invalid = PhysReg -1
    let isValid (PhysReg i) = i >= 0
    let index (PhysReg i) = i
    let ofIndex (i: int) = if i < 0 then invalid else PhysReg i

module SpillSlot =
    let invalid = SpillSlot -1
    let isValid (SpillSlot i) = i >= 0
    let index (SpillSlot i) = i
    let ofIndex (i: int) = if i < 0 then invalid else SpillSlot i

// =============================================================================
// 2. [<Struct>] DenseBitset<'K> and [<Struct>] DenseMap<'K, 'V>
// =============================================================================

[<Struct>]
type DenseBitset<'K> =
    private {
        Words: uint64[]
        Cap: int
        ToIndex: 'K -> int
    }

module DenseBitset =
    let private popCount64 (x0: uint64) : int =
        let mutable x = x0
        x <- x - ((x >>> 1) &&& 0x5555555555555555UL)
        x <- (x &&& 0x3333333333333333UL) + ((x >>> 2) &&& 0x3333333333333333UL)
        x <- (x + (x >>> 4)) &&& 0x0F0F0F0F0F0F0F0FUL
        int ((x * 0x0101010101010101UL) >>> 56)

    let create (capacity: int) (toIndex: 'K -> int) : DenseBitset<'K> =
        let cap = if capacity < 0 then 0 else capacity
        let words = (cap + 63) >>> 6
        { Words = Array.zeroCreate<uint64> words; Cap = cap; ToIndex = toIndex }

    let createForBlocks (capacity: int) : DenseBitset<BlockId> = create capacity BlockId.index
    let createForVRegs (capacity: int) : DenseBitset<VRegId> = create capacity VRegId.index
    let createForInstrs (capacity: int) : DenseBitset<InstrId> = create capacity InstrId.index
    let createForPhysRegs (capacity: int) : DenseBitset<PhysReg> = create capacity PhysReg.index
    let createForSpillSlots (capacity: int) : DenseBitset<SpillSlot> = create capacity SpillSlot.index

    let capacity (bs: DenseBitset<'K>) : int = bs.Cap

    let contains (bs: DenseBitset<'K>) (k: 'K) : bool =
        let i = bs.ToIndex k
        if i < 0 || i >= bs.Cap then false
        else ((bs.Words.[i >>> 6] >>> (i &&& 63)) &&& 1UL) <> 0UL

    let add (bs: DenseBitset<'K>) (k: 'K) : unit =
        let i = bs.ToIndex k
        if i >= 0 && i < bs.Cap then
            let w = i >>> 6
            bs.Words.[w] <- bs.Words.[w] ||| (1UL <<< (i &&& 63))

    let remove (bs: DenseBitset<'K>) (k: 'K) : unit =
        let i = bs.ToIndex k
        if i >= 0 && i < bs.Cap then
            let w = i >>> 6
            bs.Words.[w] <- bs.Words.[w] &&& ~~~(1UL <<< (i &&& 63))

    let clear (bs: DenseBitset<'K>) : unit =
        let mutable i = 0
        while i < bs.Words.Length do
            bs.Words.[i] <- 0UL
            i <- i + 1

    let clone (bs: DenseBitset<'K>) : DenseBitset<'K> =
        let copy = Array.zeroCreate<uint64> bs.Words.Length
        let mutable i = 0
        while i < bs.Words.Length do
            copy.[i] <- bs.Words.[i]
            i <- i + 1
        { Words = copy; Cap = bs.Cap; ToIndex = bs.ToIndex }

    /// dst |= src. Returns true iff dst changed.
    let unionWith (dst: DenseBitset<'K>) (src: DenseBitset<'K>) : bool =
        let n = if dst.Words.Length < src.Words.Length then dst.Words.Length else src.Words.Length
        let mutable changed = false
        let mutable i = 0
        while i < n do
            let prev = dst.Words.[i]
            let next = prev ||| src.Words.[i]
            if next <> prev then
                dst.Words.[i] <- next
                changed <- true
            i <- i + 1
        changed

    /// dst |= (src & ~minus). Returns true iff dst changed.
    let unionDiffWith (dst: DenseBitset<'K>) (src: DenseBitset<'K>) (minus: DenseBitset<'K>) : bool =
        let mutable n = dst.Words.Length
        if src.Words.Length < n then n <- src.Words.Length
        if minus.Words.Length < n then n <- minus.Words.Length
        let mutable changed = false
        let mutable i = 0
        while i < n do
            let prev = dst.Words.[i]
            let next = prev ||| (src.Words.[i] &&& ~~~minus.Words.[i])
            if next <> prev then
                dst.Words.[i] <- next
                changed <- true
            i <- i + 1
        changed

    let intersectWith (dst: DenseBitset<'K>) (src: DenseBitset<'K>) : unit =
        let n = if dst.Words.Length < src.Words.Length then dst.Words.Length else src.Words.Length
        let mutable i = 0
        while i < n do
            dst.Words.[i] <- dst.Words.[i] &&& src.Words.[i]
            i <- i + 1
        while i < dst.Words.Length do
            dst.Words.[i] <- 0UL
            i <- i + 1

    let diffWith (dst: DenseBitset<'K>) (src: DenseBitset<'K>) : unit =
        let n = if dst.Words.Length < src.Words.Length then dst.Words.Length else src.Words.Length
        let mutable i = 0
        while i < n do
            dst.Words.[i] <- dst.Words.[i] &&& ~~~src.Words.[i]
            i <- i + 1

    let isEmpty (bs: DenseBitset<'K>) : bool =
        let mutable empty = true
        let mutable i = 0
        while empty && i < bs.Words.Length do
            if bs.Words.[i] <> 0UL then empty <- false
            i <- i + 1
        empty

    let count (bs: DenseBitset<'K>) : int =
        let mutable acc = 0
        let mutable i = 0
        while i < bs.Words.Length do
            acc <- acc + popCount64 bs.Words.[i]
            i <- i + 1
        acc

    let equals (a: DenseBitset<'K>) (b: DenseBitset<'K>) : bool =
        if a.Cap <> b.Cap then false
        else
            let mutable eq = true
            let mutable i = 0
            while eq && i < a.Words.Length do
                if a.Words.[i] <> b.Words.[i] then eq <- false
                i <- i + 1
            eq

    let toKeyArray (ofIndex: int -> 'K) (bs: DenseBitset<'K>) : 'K[] =
        let c = count bs
        let out = Array.zeroCreate<'K> c
        let mutable pos = 0
        let mutable i = 0
        while i < bs.Cap do
            if ((bs.Words.[i >>> 6] >>> (i &&& 63)) &&& 1UL) <> 0UL then
                out.[pos] <- ofIndex i
                pos <- pos + 1
            i <- i + 1
        out

[<Struct>]
type DenseMap<'K, 'V> =
    private {
        Values: 'V[]
        Present: uint64[]
        Cap: int
        ToIndex: 'K -> int
    }

module DenseMap =
    let create (capacity: int) (toIndex: 'K -> int) : DenseMap<'K, 'V> =
        let cap = if capacity < 0 then 0 else capacity
        let words = (cap + 63) >>> 6
        { Values = Array.zeroCreate<'V> cap
          Present = Array.zeroCreate<uint64> words
          Cap = cap
          ToIndex = toIndex }

    let createInit (capacity: int) (toIndex: 'K -> int) (initVal: 'V) : DenseMap<'K, 'V> =
        let cap = if capacity < 0 then 0 else capacity
        let words = (cap + 63) >>> 6
        let vals = Array.create cap initVal
        let pres = Array.zeroCreate<uint64> words
        let mutable i = 0
        while i < cap do
            let w = i >>> 6
            pres.[w] <- pres.[w] ||| (1UL <<< (i &&& 63))
            i <- i + 1
        { Values = vals; Present = pres; Cap = cap; ToIndex = toIndex }

    let createForBlocks (capacity: int) : DenseMap<BlockId, 'V> = create capacity BlockId.index
    let createForVRegs (capacity: int) : DenseMap<VRegId, 'V> = create capacity VRegId.index
    let createForInstrs (capacity: int) : DenseMap<InstrId, 'V> = create capacity InstrId.index
    let createForPhysRegs (capacity: int) : DenseMap<PhysReg, 'V> = create capacity PhysReg.index
    let createForSpillSlots (capacity: int) : DenseMap<SpillSlot, 'V> = create capacity SpillSlot.index

    let capacity (m: DenseMap<'K, 'V>) : int = m.Cap

    let contains (m: DenseMap<'K, 'V>) (k: 'K) : bool =
        let i = m.ToIndex k
        if i < 0 || i >= m.Cap then false
        else ((m.Present.[i >>> 6] >>> (i &&& 63)) &&& 1UL) <> 0UL

    let set (m: DenseMap<'K, 'V>) (k: 'K) (v: 'V) : unit =
        let i = m.ToIndex k
        if i >= 0 && i < m.Cap then
            m.Values.[i] <- v
            let w = i >>> 6
            m.Present.[w] <- m.Present.[w] ||| (1UL <<< (i &&& 63))

    let remove (m: DenseMap<'K, 'V>) (k: 'K) : unit =
        let i = m.ToIndex k
        if i >= 0 && i < m.Cap then
            let w = i >>> 6
            m.Present.[w] <- m.Present.[w] &&& ~~~(1UL <<< (i &&& 63))

    let tryGet (m: DenseMap<'K, 'V>) (k: 'K) : 'V voption =
        let i = m.ToIndex k
        if i < 0 || i >= m.Cap then ValueNone
        elif ((m.Present.[i >>> 6] >>> (i &&& 63)) &&& 1UL) = 0UL then ValueNone
        else ValueSome m.Values.[i]

    let getOr (m: DenseMap<'K, 'V>) (k: 'K) (fallback: 'V) : 'V =
        let i = m.ToIndex k
        if i < 0 || i >= m.Cap then fallback
        elif ((m.Present.[i >>> 6] >>> (i &&& 63)) &&& 1UL) = 0UL then fallback
        else m.Values.[i]

    let count (m: DenseMap<'K, 'V>) : int =
        let mutable c = 0
        let mutable i = 0
        while i < m.Cap do
            if ((m.Present.[i >>> 6] >>> (i &&& 63)) &&& 1UL) <> 0UL then c <- c + 1
            i <- i + 1
        c

// =============================================================================
// 3. Shared IR-Agnostic CFG & Instruction Shapes
// =============================================================================

type CfgView =
    { Entry: BlockId
      BlockCount: int
      Succs: DenseMap<BlockId, BlockId[]> }

[<Struct>]
type InstrDefUse =
    { Id: InstrId
      Defs: VRegId[]
      Uses: VRegId[] }

[<Struct>]
type BackEdge =
    { Source: BlockId
      Header: BlockId }

type NaturalLoop =
    { Header: BlockId
      BackEdgeSources: BlockId[]
      Body: DenseBitset<BlockId> }

type DomInfo =
    { Entry: BlockId
      RpoOrder: BlockId[]
      RpoRank: DenseMap<BlockId, int>
      Idom: DenseMap<BlockId, BlockId>
      DomChildren: DenseMap<BlockId, BlockId[]>
      DomPreorder: BlockId[]
      DomStart: DenseMap<BlockId, int>
      DomSize: DenseMap<BlockId, int>
      DomIn: DenseMap<BlockId, int>
      DomOut: DenseMap<BlockId, int>
      DomFrontier: DenseMap<BlockId, BlockId[]> }

// =============================================================================
// 4. Rbt.Compiler.Core.Cfg — RPO, Predecessors, DAG Check, Back-Edges, Loops
// =============================================================================

module Cfg =
    let private emptyBlocks : BlockId[] = [||]

    /// Compute predecessor arrays for every block in `cfg`.
    let computePreds (cfg: CfgView) : DenseMap<BlockId, BlockId[]> =
        let n = cfg.BlockCount
        let counts = Array.zeroCreate<int> n
        let mutable b = 0
        while b < n do
            let bid = BlockId.ofIndex b
            let succs = DenseMap.getOr cfg.Succs bid emptyBlocks
            let mutable j = 0
            while j < succs.Length do
                let si = BlockId.index succs.[j]
                if si >= 0 && si < n then counts.[si] <- counts.[si] + 1
                j <- j + 1
            b <- b + 1
        let preds = DenseMap.createForBlocks n
        let cursors = Array.zeroCreate<int> n
        let mutable i = 0
        while i < n do
            DenseMap.set preds (BlockId.ofIndex i) (Array.zeroCreate<BlockId> counts.[i])
            i <- i + 1
        b <- 0
        while b < n do
            let bid = BlockId.ofIndex b
            let succs = DenseMap.getOr cfg.Succs bid emptyBlocks
            let mutable j = 0
            while j < succs.Length do
                let s = succs.[j]
                let si = BlockId.index s
                if si >= 0 && si < n then
                    let arr = DenseMap.getOr preds s emptyBlocks
                    arr.[cursors.[si]] <- bid
                    cursors.[si] <- cursors.[si] + 1
                j <- j + 1
            b <- b + 1
        preds

    /// Iterative Reverse Postorder (RPO) of blocks reachable from cfg.Entry.
    let rpo (cfg: CfgView) : BlockId[] =
        let n = cfg.BlockCount
        if n <= 0 || not (BlockId.isValid cfg.Entry) then [||]
        else
            let visited = Array.zeroCreate<byte> n
            let stackBlock = Array.zeroCreate<int> (n * 2 + 4)
            let stackState = Array.zeroCreate<byte> (n * 2 + 4)
            let post = Array.zeroCreate<BlockId> n
            let mutable postLen = 0
            let mutable sp = 0
            let entryIdx = BlockId.index cfg.Entry
            if entryIdx >= 0 && entryIdx < n then
                stackBlock.[sp] <- entryIdx
                stackState.[sp] <- 0uy
                sp <- sp + 1
            while sp > 0 do
                sp <- sp - 1
                let bi = stackBlock.[sp]
                let st = stackState.[sp]
                if st = 1uy then
                    post.[postLen] <- BlockId.ofIndex bi
                    postLen <- postLen + 1
                elif visited.[bi] = 0uy then
                    visited.[bi] <- 1uy
                    stackBlock.[sp] <- bi
                    stackState.[sp] <- 1uy
                    sp <- sp + 1
                    let succs = DenseMap.getOr cfg.Succs (BlockId.ofIndex bi) emptyBlocks
                    let mutable j = succs.Length - 1
                    while j >= 0 do
                        let si = BlockId.index succs.[j]
                        if si >= 0 && si < n && visited.[si] = 0uy then
                            stackBlock.[sp] <- si
                            stackState.[sp] <- 0uy
                            sp <- sp + 1
                        j <- j - 1
            let out = Array.zeroCreate<BlockId> postLen
            let mutable k = 0
            while k < postLen do
                out.[k] <- post.[postLen - 1 - k]
                k <- k + 1
            out

    /// Returns true iff the CFG reachable from cfg.Entry is a strict DAG (zero cycles).
    /// Used by eBPF-style policy verifiers to guarantee termination.
    let isDag (cfg: CfgView) : bool =
        let n = cfg.BlockCount
        if n <= 0 || not (BlockId.isValid cfg.Entry) then true
        else
            let color = Array.zeroCreate<byte> n // 0=unseen, 1=gray, 2=black
            let stackBlock = Array.zeroCreate<int> (n * 2 + 4)
            let stackNext = Array.zeroCreate<int> (n * 2 + 4)
            let mutable sp = 0
            let mutable acyclic = true
            let entryIdx = BlockId.index cfg.Entry
            if entryIdx >= 0 && entryIdx < n then
                color.[entryIdx] <- 1uy
                stackBlock.[sp] <- entryIdx
                stackNext.[sp] <- 0
                sp <- sp + 1
            while acyclic && sp > 0 do
                let top = sp - 1
                let bi = stackBlock.[top]
                let idx = stackNext.[top]
                let succs = DenseMap.getOr cfg.Succs (BlockId.ofIndex bi) emptyBlocks
                if idx < succs.Length then
                    stackNext.[top] <- idx + 1
                    let si = BlockId.index succs.[idx]
                    if si >= 0 && si < n then
                        if color.[si] = 1uy then acyclic <- false
                        elif color.[si] = 0uy then
                            color.[si] <- 1uy
                            stackBlock.[sp] <- si
                            stackNext.[sp] <- 0
                            sp <- sp + 1
                else
                    color.[bi] <- 2uy
                    sp <- sp - 1
            acyclic

    let private domContains (dom: DomInfo) (a: BlockId) (b: BlockId) : bool =
        if BlockId.index a = BlockId.index b then DenseMap.contains dom.DomStart a
        else
            match DenseMap.tryGet dom.DomStart a, DenseMap.tryGet dom.DomSize a, DenseMap.tryGet dom.DomStart b with
            | ValueSome aS, ValueSome aSz, ValueSome bS -> aS <= bS && bS < aS + aSz
            | _ -> false

    /// All natural back-edges (u -> h where h dominates u).
    let backEdges (cfg: CfgView) (dom: DomInfo) : BackEdge[] =
        let n = cfg.BlockCount
        let buf = Array.zeroCreate<BackEdge> (n * 4 + 4)
        let mutable cnt = 0
        let mutable oi = 0
        while oi < dom.RpoOrder.Length do
            let u = dom.RpoOrder.[oi]
            let succs = DenseMap.getOr cfg.Succs u emptyBlocks
            let mutable j = 0
            while j < succs.Length do
                let h = succs.[j]
                if domContains dom h u && cnt < buf.Length then
                    buf.[cnt] <- { Source = u; Header = h }
                    cnt <- cnt + 1
                j <- j + 1
            oi <- oi + 1
        let out = Array.zeroCreate<BackEdge> cnt
        let mutable k = 0
        while k < cnt do
            out.[k] <- buf.[k]
            k <- k + 1
        out

    /// Find natural loops via back-edges (u -> h where h dominates u).
    let naturalLoops (cfg: CfgView) (dom: DomInfo) : NaturalLoop[] =
        let n = cfg.BlockCount
        let preds = computePreds cfg
        let hasLoop = Array.zeroCreate<byte> n
        let bodies = Array.zeroCreate<DenseBitset<BlockId>> n
        let backCounts = Array.zeroCreate<int> n
        let edges = backEdges cfg dom

        let mutable e = 0
        while e < edges.Length do
            let ub = edges.[e].Source
            let hb = edges.[e].Header
            let u = BlockId.index ub
            let h = BlockId.index hb
            if h >= 0 && h < n then
                if hasLoop.[h] = 0uy then
                    hasLoop.[h] <- 1uy
                    bodies.[h] <- DenseBitset.createForBlocks n
                    DenseBitset.add bodies.[h] hb
                backCounts.[h] <- backCounts.[h] + 1
                let wl = Array.zeroCreate<int> (n + 2)
                let mutable wTop = 0
                if not (DenseBitset.contains bodies.[h] ub) then
                    DenseBitset.add bodies.[h] ub
                    wl.[wTop] <- u
                    wTop <- wTop + 1
                while wTop > 0 do
                    wTop <- wTop - 1
                    let cur = wl.[wTop]
                    let ps = DenseMap.getOr preds (BlockId.ofIndex cur) emptyBlocks
                    let mutable k = 0
                    while k < ps.Length do
                        let pb = ps.[k]
                        if not (DenseBitset.contains bodies.[h] pb) then
                            DenseBitset.add bodies.[h] pb
                            wl.[wTop] <- BlockId.index pb
                            wTop <- wTop + 1
                        k <- k + 1
            e <- e + 1

        let mutable loopCount = 0
        let mutable h = 0
        while h < n do
            if hasLoop.[h] <> 0uy then loopCount <- loopCount + 1
            h <- h + 1
        let out = Array.zeroCreate<NaturalLoop> loopCount
        let mutable outIdx = 0
        h <- 0
        while h < n do
            if hasLoop.[h] <> 0uy then
                let srcs = Array.zeroCreate<BlockId> backCounts.[h]
                let mutable sc = 0
                e <- 0
                while e < edges.Length do
                    if BlockId.index edges.[e].Header = h && sc < srcs.Length then
                        srcs.[sc] <- edges.[e].Source
                        sc <- sc + 1
                    e <- e + 1
                out.[outIdx] <- { Header = BlockId.ofIndex h; BackEdgeSources = srcs; Body = bodies.[h] }
                outIdx <- outIdx + 1
            h <- h + 1
        out

// =============================================================================
// 5. Rbt.Compiler.Core.Dominators — CHK & Lengauer-Tarjan + Cytron Frontiers
// =============================================================================

module Dominators =
    let private emptyBlocks : BlockId[] = [||]

    /// O(1) dominance check: true iff block `a` dominates block `b`.
    /// Compact preorder interval: domStart[a] <= domStart[b] < domStart[a] + domSize[a]
    /// (matches SpirVReader.fs's dominates query).
    let dominates (dom: DomInfo) (a: BlockId) (b: BlockId) : bool =
        if BlockId.index a = BlockId.index b then
            DenseMap.contains dom.DomStart a
        else
            match DenseMap.tryGet dom.DomStart a, DenseMap.tryGet dom.DomSize a, DenseMap.tryGet dom.DomStart b with
            | ValueSome aStart, ValueSome aSize, ValueSome bStart ->
                aStart <= bStart && bStart < aStart + aSize
            | _ -> false

    let private finalizeDomInfo (cfg: CfgView) (preds: DenseMap<BlockId, BlockId[]>) (rpoOrder: BlockId[]) (idomMap: DenseMap<BlockId, BlockId>) : DomInfo =
        let n = cfg.BlockCount
        let rpoRank = DenseMap.createForBlocks n
        let reachable = Array.zeroCreate<byte> n
        let mutable i = 0
        while i < rpoOrder.Length do
            let bi = BlockId.index rpoOrder.[i]
            DenseMap.set rpoRank rpoOrder.[i] i
            if bi >= 0 && bi < n then reachable.[bi] <- 1uy
            i <- i + 1

        // Subtree sizes (SpirVReader.fs lines 1076-1080)
        let domSizeArr = Array.zeroCreate<int> n
        i <- rpoOrder.Length - 1
        while i >= 0 do
            let b = rpoOrder.[i]
            let bi = BlockId.index b
            domSizeArr.[bi] <- domSizeArr.[bi] + 1
            if i > 0 then
                match DenseMap.tryGet idomMap b with
                | ValueSome p ->
                    let pi = BlockId.index p
                    if pi >= 0 && pi < n then
                        domSizeArr.[pi] <- domSizeArr.[pi] + domSizeArr.[bi]
                | ValueNone -> ()
            i <- i - 1

        // Compact preorder DomStart (SpirVReader.fs lines 1081-1090)
        let domStartArr = Array.create n -1
        let freePos = Array.zeroCreate<int> n
        let domPreorder = Array.zeroCreate<BlockId> rpoOrder.Length
        i <- 0
        while i < rpoOrder.Length do
            let b = rpoOrder.[i]
            let bi = BlockId.index b
            if i = 0 then
                domStartArr.[bi] <- 0
            else
                match DenseMap.tryGet idomMap b with
                | ValueSome p ->
                    let pi = BlockId.index p
                    domStartArr.[bi] <- freePos.[pi]
                    freePos.[pi] <- freePos.[pi] + domSizeArr.[bi]
                | ValueNone -> ()
            freePos.[bi] <- domStartArr.[bi] + 1
            if domStartArr.[bi] >= 0 && domStartArr.[bi] < domPreorder.Length then
                domPreorder.[domStartArr.[bi]] <- b
            i <- i + 1

        let domStart = DenseMap.createForBlocks n
        let domSize = DenseMap.createForBlocks n
        let domIn = DenseMap.createForBlocks n
        let domOut = DenseMap.createForBlocks n
        let childCount = Array.zeroCreate<int> n
        i <- 0
        while i < rpoOrder.Length do
            let b = rpoOrder.[i]
            let bi = BlockId.index b
            DenseMap.set domStart b domStartArr.[bi]
            DenseMap.set domSize b domSizeArr.[bi]
            DenseMap.set domIn b domStartArr.[bi]
            DenseMap.set domOut b (domStartArr.[bi] + domSizeArr.[bi])
            if i > 0 then
                match DenseMap.tryGet idomMap b with
                | ValueSome p ->
                    let pi = BlockId.index p
                    if pi >= 0 && pi < n then childCount.[pi] <- childCount.[pi] + 1
                | ValueNone -> ()
            i <- i + 1

        let domChildren = DenseMap.createForBlocks n
        let childCursors = Array.zeroCreate<int> n
        i <- 0
        while i < rpoOrder.Length do
            let b = rpoOrder.[i]
            let bi = BlockId.index b
            DenseMap.set domChildren b (Array.zeroCreate<BlockId> childCount.[bi])
            i <- i + 1
        i <- 1
        while i < rpoOrder.Length do
            let b = rpoOrder.[i]
            match DenseMap.tryGet idomMap b with
            | ValueSome p ->
                let pi = BlockId.index p
                let arr = DenseMap.getOr domChildren p emptyBlocks
                arr.[childCursors.[pi]] <- b
                childCursors.[pi] <- childCursors.[pi] + 1
            | ValueNone -> ()
            i <- i + 1

        // Cytron dominance frontiers
        let dfBits = Array.init n (fun _ -> DenseBitset.createForBlocks n)
        let lastJoin = Array.zeroCreate<int> n
        let mutable joinEpoch = 0
        let mutable b = 0
        while b < n do
            if reachable.[b] <> 0uy then
                let bid = BlockId.ofIndex b
                let ps = DenseMap.getOr preds bid emptyBlocks
                if ps.Length >= 2 then
                    joinEpoch <- joinEpoch + 1
                    let idomOpt = DenseMap.tryGet idomMap bid
                    let mutable j = 0
                    while j < ps.Length do
                        let mutable runner = ps.[j]
                        let mutable walking = true
                        while walking do
                            let ri = BlockId.index runner
                            let atIdom =
                                match idomOpt with
                                | ValueSome idb -> BlockId.index idb = ri
                                | ValueNone -> false
                            if ri < 0 || ri >= n || reachable.[ri] = 0uy || atIdom then
                                walking <- false
                            elif lastJoin.[ri] = joinEpoch then
                                walking <- false
                            else
                                lastJoin.[ri] <- joinEpoch
                                DenseBitset.add dfBits.[ri] bid
                                match DenseMap.tryGet idomMap runner with
                                | ValueSome parentBlk -> runner <- parentBlk
                                | ValueNone -> walking <- false
                        j <- j + 1
            b <- b + 1

        let domFrontier = DenseMap.createForBlocks n
        b <- 0
        while b < n do
            if reachable.[b] <> 0uy then
                DenseMap.set domFrontier (BlockId.ofIndex b) (DenseBitset.toKeyArray BlockId.ofIndex dfBits.[b])
            b <- b + 1

        { Entry = cfg.Entry
          RpoOrder = rpoOrder
          RpoRank = rpoRank
          Idom = idomMap
          DomChildren = domChildren
          DomPreorder = domPreorder
          DomStart = domStart
          DomSize = domSize
          DomIn = domIn
          DomOut = domOut
          DomFrontier = domFrontier }

    /// Cooper-Harvey-Kennedy iterative immediate dominators (exact algorithm used by
    /// SpirVReader.fs) + preorder DomStart/DomSize + Cytron dominance frontiers.
    let computeChk (cfg: CfgView) : DomInfo =
        let n = cfg.BlockCount
        let preds = Cfg.computePreds cfg
        let order = Cfg.rpo cfg
        let rank = Array.create n -1
        let mutable i = 0
        while i < order.Length do
            rank.[BlockId.index order.[i]] <- i
            i <- i + 1

        let idom = Array.create n -1
        if order.Length > 0 then
            let e = BlockId.index order.[0]
            idom.[e] <- e

        let intersect (a: int) (b: int) : int =
            let mutable x = a
            let mutable y = b
            while x <> y do
                if rank.[x] > rank.[y] then x <- idom.[x] else y <- idom.[y]
            x

        let mutable changed = true
        while changed do
            changed <- false
            let mutable oi = 1
            while oi < order.Length do
                let b = order.[oi]
                let bi = BlockId.index b
                let ps = DenseMap.getOr preds b emptyBlocks
                let mutable best = -1
                let mutable j = 0
                while j < ps.Length do
                    let pi = BlockId.index ps.[j]
                    if pi >= 0 && pi < n && idom.[pi] >= 0 then
                        best <- if best < 0 then pi else intersect best pi
                    j <- j + 1
                if best >= 0 && best <> idom.[bi] then
                    idom.[bi] <- best
                    changed <- true
                oi <- oi + 1

        let idomMap = DenseMap.createForBlocks n
        i <- 1
        while i < order.Length do
            let b = order.[i]
            let bi = BlockId.index b
            if idom.[bi] >= 0 then
                DenseMap.set idomMap b (BlockId.ofIndex idom.[bi])
            i <- i + 1

        finalizeDomInfo cfg preds order idomMap

    /// Lengauer-Tarjan immediate dominators + preorder DomStart/DomSize + Cytron frontiers.
    let compute (cfg: CfgView) : DomInfo =
        let n = cfg.BlockCount
        let preds = Cfg.computePreds cfg
        let order = Cfg.rpo cfg
        let entryIdx = BlockId.index cfg.Entry

        let vertices = Array.zeroCreate<int> (n + 1)
        let dfsNum = Array.create n 0
        let parent = Array.zeroCreate<int> (n + 1)
        let mutable count = 1

        if n > 0 && entryIdx >= 0 && entryIdx < n then
            let stBlk = Array.zeroCreate<int> (n * 2 + 4)
            let stPar = Array.zeroCreate<int> (n * 2 + 4)
            let mutable sp = 0
            stBlk.[sp] <- entryIdx
            stPar.[sp] <- 0
            sp <- sp + 1
            while sp > 0 do
                sp <- sp - 1
                let bi = stBlk.[sp]
                let p = stPar.[sp]
                if dfsNum.[bi] = 0 then
                    let num = count
                    count <- count + 1
                    dfsNum.[bi] <- num
                    vertices.[num] <- bi
                    parent.[num] <- p
                    let succs = DenseMap.getOr cfg.Succs (BlockId.ofIndex bi) emptyBlocks
                    let mutable j = succs.Length - 1
                    while j >= 0 do
                        let si = BlockId.index succs.[j]
                        if si >= 0 && si < n && dfsNum.[si] = 0 then
                            stBlk.[sp] <- si
                            stPar.[sp] <- num
                            sp <- sp + 1
                        j <- j - 1

        let semi = Array.zeroCreate<int> count
        let label = Array.zeroCreate<int> count
        let ancestor = Array.zeroCreate<int> count
        let idomDfs = Array.zeroCreate<int> count
        let bucketHead = Array.create count 0
        let bucketNext = Array.zeroCreate<int> count
        let pathBuf = Array.zeroCreate<int> count

        let mutable i = 1
        while i < count do
            semi.[i] <- i
            label.[i] <- i
            i <- i + 1

        let eval (v: int) : int =
            if ancestor.[v] = 0 then label.[v]
            else
                let mutable plen = 0
                let mutable w = v
                while ancestor.[ancestor.[w]] <> 0 do
                    pathBuf.[plen] <- w
                    plen <- plen + 1
                    w <- ancestor.[w]
                let mutable j = plen - 1
                while j >= 0 do
                    let x = pathBuf.[j]
                    let a = ancestor.[x]
                    if semi.[label.[a]] < semi.[label.[x]] then
                        label.[x] <- label.[a]
                    ancestor.[x] <- ancestor.[a]
                    j <- j - 1
                label.[v]

        i <- count - 1
        while i >= 2 do
            let bi = vertices.[i]
            let ps = DenseMap.getOr preds (BlockId.ofIndex bi) emptyBlocks
            let mutable j = 0
            while j < ps.Length do
                let pi = BlockId.index ps.[j]
                if pi >= 0 && pi < n then
                    let pDfs = dfsNum.[pi]
                    if pDfs > 0 then
                        let u = eval pDfs
                        if semi.[u] < semi.[i] then semi.[i] <- semi.[u]
                j <- j + 1
            let s = semi.[i]
            bucketNext.[i] <- bucketHead.[s]
            bucketHead.[s] <- i
            let par = parent.[i]
            ancestor.[i] <- par
            let mutable v = bucketHead.[par]
            bucketHead.[par] <- 0
            while v <> 0 do
                let nextV = bucketNext.[v]
                let u = eval v
                idomDfs.[v] <- if semi.[u] < semi.[v] then u else par
                v <- nextV
            i <- i - 1

        let idomMap = DenseMap.createForBlocks n
        i <- 2
        while i < count do
            if idomDfs.[i] <> semi.[i] then
                idomDfs.[i] <- idomDfs.[idomDfs.[i]]
            let bi = vertices.[i]
            let idomBlk = vertices.[idomDfs.[i]]
            DenseMap.set idomMap (BlockId.ofIndex bi) (BlockId.ofIndex idomBlk)
            i <- i + 1

        finalizeDomInfo cfg preds order idomMap

// =============================================================================
// 6. Rbt.Compiler.Core.Ssa — Cytron Phi Placement + Dom-Tree Renaming
// =============================================================================

[<Struct>]
type PhiIncoming =
    { Pred: BlockId
      Value: VRegId }

type SsaPhi =
    { OrigVar: VRegId
      Result: VRegId
      Incoming: PhiIncoming[] }

type SsaResult =
    { TotalSsaVRegs: int
      PhiNodes: DenseMap<BlockId, SsaPhi[]>
      RenamedInstrs: DenseMap<BlockId, InstrDefUse[]>
      OriginOf: DenseMap<VRegId, VRegId> }

module Ssa =
    let private emptyBlocks : BlockId[] = [||]
    let private emptyInstrs : InstrDefUse[] = [||]
    let private emptyVars : VRegId[] = [||]

    /// Cytron et al. iterated dominance frontier phi-placement.
    /// Returns a DenseMap<BlockId, VRegId[]> listing which original variables need
    /// phi nodes at the top of each join block.
    let placePhis
        (cfg: CfgView)
        (dom: DomInfo)
        (varCount: int)
        (defBlocks: DenseMap<VRegId, BlockId[]>) : DenseMap<BlockId, VRegId[]> =
        let n = cfg.BlockCount
        let phiSets = Array.init n (fun _ -> DenseBitset.createForVRegs varCount)
        let hasPhiEpoch = Array.create n -1
        let onWlEpoch = Array.create n -1
        let wl = Array.zeroCreate<int> (n + 2)

        let mutable v = 0
        while v < varCount do
            let vr = VRegId.ofIndex v
            let defs = DenseMap.getOr defBlocks vr emptyBlocks
            let mutable wTop = 0
            let mutable di = 0
            while di < defs.Length do
                let bi = BlockId.index defs.[di]
                if bi >= 0 && bi < n && onWlEpoch.[bi] <> v then
                    onWlEpoch.[bi] <- v
                    wl.[wTop] <- bi
                    wTop <- wTop + 1
                di <- di + 1
            while wTop > 0 do
                wTop <- wTop - 1
                let x = wl.[wTop]
                let df = DenseMap.getOr dom.DomFrontier (BlockId.ofIndex x) emptyBlocks
                let mutable fi = 0
                while fi < df.Length do
                    let y = BlockId.index df.[fi]
                    if y >= 0 && y < n && hasPhiEpoch.[y] <> v then
                        hasPhiEpoch.[y] <- v
                        DenseBitset.add phiSets.[y] vr
                        if onWlEpoch.[y] <> v then
                            onWlEpoch.[y] <- v
                            wl.[wTop] <- y
                            wTop <- wTop + 1
                    fi <- fi + 1
            v <- v + 1

        let phiMap = DenseMap.createForBlocks n
        let mutable b = 0
        while b < n do
            DenseMap.set phiMap (BlockId.ofIndex b) (DenseBitset.toKeyArray VRegId.ofIndex phiSets.[b])
            b <- b + 1
        phiMap

    /// Full Cytron SSA construction: phi placement + dominator-tree renaming.
    /// Produces unique SSA VRegIds for every phi result and instruction def, rewrites
    /// every use and phi incoming operand, and records OriginOf[ssaVReg] = origVar.
    let construct
        (cfg: CfgView)
        (dom: DomInfo)
        (varCount: int)
        (blockInstrs: DenseMap<BlockId, InstrDefUse[]>) : SsaResult =
        let n = cfg.BlockCount
        let preds = Cfg.computePreds cfg

        // Collect defining blocks for each original variable
        let defBlockSets = Array.init varCount (fun _ -> DenseBitset.createForBlocks n)
        let mutable totalDefs = 0
        let mutable oi = 0
        while oi < dom.RpoOrder.Length do
            let bid = dom.RpoOrder.[oi]
            let insArr = DenseMap.getOr blockInstrs bid emptyInstrs
            let mutable i = 0
            while i < insArr.Length do
                let ds = insArr.[i].Defs
                let mutable j = 0
                while j < ds.Length do
                    let vi = VRegId.index ds.[j]
                    if vi >= 0 && vi < varCount then
                        DenseBitset.add defBlockSets.[vi] bid
                    totalDefs <- totalDefs + 1
                    j <- j + 1
                i <- i + 1
            oi <- oi + 1

        let defBlocks = DenseMap.createForVRegs varCount
        let mutable v = 0
        while v < varCount do
            DenseMap.set defBlocks (VRegId.ofIndex v) (DenseBitset.toKeyArray BlockId.ofIndex defBlockSets.[v])
            v <- v + 1

        let phiVars = placePhis cfg dom varCount defBlocks

        // Estimate max SSA VRegs and pre-allocate phi result/incoming arrays
        let mutable totalPhis = 0
        let mutable b = 0
        while b < n do
            totalPhis <- totalPhis + (DenseMap.getOr phiVars (BlockId.ofIndex b) emptyVars).Length
            b <- b + 1

        let maxSsa = varCount + totalDefs + totalPhis + 4
        let originArr = Array.create maxSsa -1
        let mutable nextSsa = 0
        let freshSsa (origVar: int) : VRegId =
            let id = nextSsa
            nextSsa <- nextSsa + 1
            if id < originArr.Length then originArr.[id] <- origVar
            VRegId.ofIndex id

        // Allocate phi slots per block (incoming indexed by predecessor position in preds[b])
        let phiResults = Array.zeroCreate<VRegId[]> n
        let phiInVals = Array.zeroCreate<VRegId[][]> n
        let phiInPreds = Array.zeroCreate<BlockId[]> n
        b <- 0
        while b < n do
            let bid = BlockId.ofIndex b
            let pVars = DenseMap.getOr phiVars bid emptyVars
            let ps = DenseMap.getOr preds bid emptyBlocks
            phiInPreds.[b] <- ps
            phiResults.[b] <- Array.create pVars.Length VRegId.invalid
            phiInVals.[b] <- Array.init pVars.Length (fun _ -> Array.create ps.Length VRegId.invalid)
            b <- b + 1

        // Per-variable version stacks (flat linked-list stack: zero dynamic resizing)
        let stackHead = Array.create varCount -1
        let nodeVal = Array.create (maxSsa + 4) -1
        let nodePrev = Array.create (maxSsa + 4) -1
        let mutable nodeTop = 0

        let pushVer (origVar: int) (ssaId: VRegId) =
            if origVar >= 0 && origVar < varCount && nodeTop < nodeVal.Length then
                let idx = nodeTop
                nodeTop <- nodeTop + 1
                nodeVal.[idx] <- VRegId.index ssaId
                nodePrev.[idx] <- stackHead.[origVar]
                stackHead.[origVar] <- idx

        let popVer (origVar: int) =
            if origVar >= 0 && origVar < varCount && stackHead.[origVar] >= 0 then
                stackHead.[origVar] <- nodePrev.[stackHead.[origVar]]

        let curVer (origVar: int) : VRegId =
            if origVar >= 0 && origVar < varCount && stackHead.[origVar] >= 0 then
                VRegId.ofIndex nodeVal.[stackHead.[origVar]]
            else
                VRegId.invalid

        let renamedInstrs = DenseMap.createForBlocks n

        // Iterative dominator-tree DFS renaming (safe for deep trees, zero recursion stack risk)
        let undoVars = Array.zeroCreate<int> (maxSsa + 4)
        let mutable undoSp = 0
        let frameBlock = Array.zeroCreate<int> (n + 2)
        let frameChild = Array.zeroCreate<int> (n + 2)
        let frameUndoMark = Array.zeroCreate<int> (n + 2)
        let mutable fsp = 0

        let enterBlock (bi: int) =
            let bid = BlockId.ofIndex bi
            let mark = undoSp
            // 1. Fresh SSA defs for phi nodes in `bid`
            let pVars = DenseMap.getOr phiVars bid emptyVars
            let mutable pi = 0
            while pi < pVars.Length do
                let ov = VRegId.index pVars.[pi]
                let nv = freshSsa ov
                phiResults.[bi].[pi] <- nv
                pushVer ov nv
                undoVars.[undoSp] <- ov
                undoSp <- undoSp + 1
                pi <- pi + 1
            // 2. Rename instructions in `bid`
            let insArr = DenseMap.getOr blockInstrs bid emptyInstrs
            let outArr = Array.zeroCreate<InstrDefUse> insArr.Length
            let mutable i = 0
            while i < insArr.Length do
                let ins = insArr.[i]
                let newUses = Array.zeroCreate<VRegId> ins.Uses.Length
                let mutable j = 0
                while j < ins.Uses.Length do
                    let ov = VRegId.index ins.Uses.[j]
                    let cv = curVer ov
                    newUses.[j] <- if VRegId.isValid cv then cv else ins.Uses.[j]
                    j <- j + 1
                let newDefs = Array.zeroCreate<VRegId> ins.Defs.Length
                j <- 0
                while j < ins.Defs.Length do
                    let ov = VRegId.index ins.Defs.[j]
                    let nv = freshSsa ov
                    newDefs.[j] <- nv
                    pushVer ov nv
                    undoVars.[undoSp] <- ov
                    undoSp <- undoSp + 1
                    j <- j + 1
                outArr.[i] <- { Id = ins.Id; Defs = newDefs; Uses = newUses }
                i <- i + 1
            DenseMap.set renamedInstrs bid outArr
            // 3. Populate phi incoming operands in every CFG successor of `bid`
            let succs = DenseMap.getOr cfg.Succs bid emptyBlocks
            let mutable si = 0
            while si < succs.Length do
                let sb = succs.[si]
                let sIdx = BlockId.index sb
                if sIdx >= 0 && sIdx < n then
                    let sPreds = phiInPreds.[sIdx]
                    let sPhiVars = DenseMap.getOr phiVars sb emptyVars
                    let mutable predPos = 0
                    while predPos < sPreds.Length do
                        if BlockId.index sPreds.[predPos] = bi then
                            let mutable k = 0
                            while k < sPhiVars.Length do
                                let ov = VRegId.index sPhiVars.[k]
                                phiInVals.[sIdx].[k].[predPos] <- curVer ov
                                k <- k + 1
                        predPos <- predPos + 1
                si <- si + 1
            frameBlock.[fsp] <- bi
            frameChild.[fsp] <- 0
            frameUndoMark.[fsp] <- mark
            fsp <- fsp + 1

        if dom.RpoOrder.Length > 0 then
            enterBlock (BlockId.index dom.Entry)
            while fsp > 0 do
                let top = fsp - 1
                let bi = frameBlock.[top]
                let children = DenseMap.getOr dom.DomChildren (BlockId.ofIndex bi) emptyBlocks
                let cIdx = frameChild.[top]
                if cIdx < children.Length then
                    frameChild.[top] <- cIdx + 1
                    enterBlock (BlockId.index children.[cIdx])
                else
                    let mark = frameUndoMark.[top]
                    while undoSp > mark do
                        undoSp <- undoSp - 1
                        popVer undoVars.[undoSp]
                    fsp <- fsp - 1

        // Materialize SsaPhi[] per block and OriginOf map
        let phiNodes = DenseMap.createForBlocks n
        b <- 0
        while b < n do
            let bid = BlockId.ofIndex b
            let pVars = DenseMap.getOr phiVars bid emptyVars
            let sPreds = phiInPreds.[b]
            let phis = Array.zeroCreate<SsaPhi> pVars.Length
            let mutable k = 0
            while k < pVars.Length do
                let inc = Array.zeroCreate<PhiIncoming> sPreds.Length
                let mutable p = 0
                while p < sPreds.Length do
                    inc.[p] <- { Pred = sPreds.[p]; Value = phiInVals.[b].[k].[p] }
                    p <- p + 1
                phis.[k] <- { OrigVar = pVars.[k]; Result = phiResults.[b].[k]; Incoming = inc }
                k <- k + 1
            DenseMap.set phiNodes bid phis
            b <- b + 1

        let originOf = DenseMap.createForVRegs nextSsa
        let mutable sv = 0
        while sv < nextSsa do
            if originArr.[sv] >= 0 then
                DenseMap.set originOf (VRegId.ofIndex sv) (VRegId.ofIndex originArr.[sv])
            sv <- sv + 1

        { TotalSsaVRegs = nextSsa
          PhiNodes = phiNodes
          RenamedInstrs = renamedInstrs
          OriginOf = originOf }

// =============================================================================
// 7. Rbt.Compiler.Core.Liveness — Block Dataflow + Loop-Extended Intervals
// =============================================================================

type BlockDefUse =
    { VRegCount: int
      Use: DenseMap<BlockId, DenseBitset<VRegId>>
      Def: DenseMap<BlockId, DenseBitset<VRegId>> }

type BlockLiveness =
    { LiveIn: DenseMap<BlockId, DenseBitset<VRegId>>
      LiveOut: DenseMap<BlockId, DenseBitset<VRegId>> }

[<Struct>]
type LiveRange =
    { VReg: VRegId
      Start: InstrId
      End: InstrId
      RegClass: int }

module Liveness =
    let private emptyBlocks : BlockId[] = [||]

    /// Standard iterative backward dataflow liveness over a CFG.
    let computeBlockLiveness (cfg: CfgView) (du: BlockDefUse) : BlockLiveness =
        let n = cfg.BlockCount
        let vCount = du.VRegCount
        let liveIn = DenseMap.createForBlocks n
        let liveOut = DenseMap.createForBlocks n
        let emptyV = DenseBitset.createForVRegs vCount

        let mutable b = 0
        while b < n do
            let bid = BlockId.ofIndex b
            DenseMap.set liveIn bid (DenseBitset.createForVRegs vCount)
            DenseMap.set liveOut bid (DenseBitset.createForVRegs vCount)
            b <- b + 1

        let order = Cfg.rpo cfg
        let mutable changed = true
        while changed do
            changed <- false
            let mutable idx = order.Length - 1
            while idx >= 0 do
                let bid = order.[idx]
                let outSet = DenseMap.getOr liveOut bid emptyV
                let inSet = DenseMap.getOr liveIn bid emptyV
                let succs = DenseMap.getOr cfg.Succs bid emptyBlocks
                let mutable j = 0
                while j < succs.Length do
                    let sIn = DenseMap.getOr liveIn succs.[j] emptyV
                    if DenseBitset.unionWith outSet sIn then changed <- true
                    j <- j + 1
                let useSet = DenseMap.getOr du.Use bid emptyV
                let defSet = DenseMap.getOr du.Def bid emptyV
                if DenseBitset.unionWith inSet useSet then changed <- true
                if DenseBitset.unionDiffWith inSet outSet defSet then changed <- true
                idx <- idx - 1

        { LiveIn = liveIn; LiveOut = liveOut }

    /// Compute linear instruction-level live ranges [Start .. End] for each VRegId,
    /// extending any range crossing a loop boundary [loopStart, loopEnd] to cover
    /// the entire loop (matching IntelBackend.fs lines 791-806).
    let computeLinearRanges
        (vregCount: int)
        (regClasses: DenseMap<VRegId, int>)
        (instrs: InstrDefUse[])
        (loops: (InstrId * InstrId)[]) : DenseMap<VRegId, LiveRange> =
        let starts = Array.create vregCount -1
        let ends = Array.create vregCount -1

        let inline touch (v: VRegId) (pos: int) =
            let vi = VRegId.index v
            if vi >= 0 && vi < vregCount then
                if starts.[vi] < 0 || pos < starts.[vi] then starts.[vi] <- pos
                if pos > ends.[vi] then ends.[vi] <- pos

        let mutable i = 0
        while i < instrs.Length do
            let ins = instrs.[i]
            let pos = InstrId.index ins.Id
            let mutable j = 0
            while j < ins.Uses.Length do
                touch ins.Uses.[j] pos
                j <- j + 1
            j <- 0
            while j < ins.Defs.Length do
                touch ins.Defs.[j] pos
                j <- j + 1
            i <- i + 1

        let mutable changed = true
        while changed do
            changed <- false
            let mutable li = 0
            while li < loops.Length do
                let hPos = InstrId.index (fst loops.[li])
                let ePos = InstrId.index (snd loops.[li])
                let mutable vi = 0
                while vi < vregCount do
                    if starts.[vi] >= 0 then
                        let sIn = starts.[vi] >= hPos && starts.[vi] <= ePos
                        let eIn = ends.[vi] >= hPos && ends.[vi] <= ePos
                        if sIn <> eIn then
                            let sNext = if starts.[vi] < hPos then starts.[vi] else hPos
                            let eNext = if ends.[vi] > ePos then ends.[vi] else ePos
                            if sNext <> starts.[vi] || eNext <> ends.[vi] then
                                starts.[vi] <- sNext
                                ends.[vi] <- eNext
                                changed <- true
                    vi <- vi + 1
                li <- li + 1

        let ranges = DenseMap.createForVRegs vregCount
        let mutable vi = 0
        while vi < vregCount do
            if starts.[vi] >= 0 then
                let vr = VRegId.ofIndex vi
                DenseMap.set ranges vr
                    { VReg = vr
                      Start = InstrId.ofIndex starts.[vi]
                      End = InstrId.ofIndex ends.[vi]
                      RegClass = DenseMap.getOr regClasses vr 0 }
            vi <- vi + 1
        ranges

    /// Compute CFG-wide instruction live ranges combining block LiveIn/LiveOut with
    /// per-block ordered instructions.
    let computeCfgLiveRanges
        (cfg: CfgView)
        (vregCount: int)
        (regClasses: DenseMap<VRegId, int>)
        (blockInstrs: DenseMap<BlockId, InstrDefUse[]>) : BlockLiveness * DenseMap<VRegId, LiveRange> =
        let n = cfg.BlockCount
        let useMap = DenseMap.createForBlocks n
        let defMap = DenseMap.createForBlocks n
        let emptyInstrs : InstrDefUse[] = [||]

        let mutable b = 0
        while b < n do
            let bid = BlockId.ofIndex b
            let uSet = DenseBitset.createForVRegs vregCount
            let dSet = DenseBitset.createForVRegs vregCount
            let insArr = DenseMap.getOr blockInstrs bid emptyInstrs
            let mutable i = 0
            while i < insArr.Length do
                let ins = insArr.[i]
                let mutable j = 0
                while j < ins.Uses.Length do
                    let v = ins.Uses.[j]
                    if not (DenseBitset.contains dSet v) then DenseBitset.add uSet v
                    j <- j + 1
                j <- 0
                while j < ins.Defs.Length do
                    DenseBitset.add dSet ins.Defs.[j]
                    j <- j + 1
                i <- i + 1
            DenseMap.set useMap bid uSet
            DenseMap.set defMap bid dSet
            b <- b + 1

        let blockLive = computeBlockLiveness cfg { VRegCount = vregCount; Use = useMap; Def = defMap }
        let starts = Array.create vregCount -1
        let ends = Array.create vregCount -1
        let inline touch (v: VRegId) (pos: int) =
            let vi = VRegId.index v
            if vi >= 0 && vi < vregCount then
                if starts.[vi] < 0 || pos < starts.[vi] then starts.[vi] <- pos
                if pos > ends.[vi] then ends.[vi] <- pos

        let emptyV = DenseBitset.createForVRegs vregCount
        let order = Cfg.rpo cfg
        let mutable oi = 0
        while oi < order.Length do
            let bid = order.[oi]
            let insArr = DenseMap.getOr blockInstrs bid emptyInstrs
            if insArr.Length > 0 then
                let firstPos = InstrId.index insArr.[0].Id
                let lastPos = InstrId.index insArr.[insArr.Length - 1].Id
                let lIn = DenseMap.getOr blockLive.LiveIn bid emptyV
                let lOut = DenseMap.getOr blockLive.LiveOut bid emptyV
                let mutable vi = 0
                while vi < vregCount do
                    let vr = VRegId.ofIndex vi
                    if DenseBitset.contains lIn vr then touch vr firstPos
                    if DenseBitset.contains lOut vr then touch vr lastPos
                    vi <- vi + 1
                let mutable i = 0
                while i < insArr.Length do
                    let ins = insArr.[i]
                    let pos = InstrId.index ins.Id
                    let mutable j = 0
                    while j < ins.Uses.Length do
                        touch ins.Uses.[j] pos
                        j <- j + 1
                    j <- 0
                    while j < ins.Defs.Length do
                        touch ins.Defs.[j] pos
                        j <- j + 1
                    i <- i + 1
            oi <- oi + 1

        let ranges = DenseMap.createForVRegs vregCount
        let mutable vi = 0
        while vi < vregCount do
            if starts.[vi] >= 0 then
                let vr = VRegId.ofIndex vi
                DenseMap.set ranges vr
                    { VReg = vr
                      Start = InstrId.ofIndex starts.[vi]
                      End = InstrId.ofIndex ends.[vi]
                      RegClass = DenseMap.getOr regClasses vr 0 }
            vi <- vi + 1
        blockLive, ranges

// =============================================================================
// 8. Rbt.Compiler.Core.RegAlloc — Bitset Coloring + Contiguous Linear Scan
// =============================================================================

[<Struct>]
type Allocation =
    | Reg of reg: PhysReg
    | Spill of slot: SpillSlot

type ColorAllocResult =
    { Allocations: DenseMap<VRegId, Allocation>
      SpillCount: int
      UsedRegs: DenseBitset<PhysReg> }

type ContigAllocResult =
    { Allocations: DenseMap<VRegId, Allocation>
      SpanWidths: DenseMap<VRegId, int>
      SpillCount: int
      PeakRegs: int }

[<Struct>]
type ClassPressureReport =
    { RegClass: int
      PeakLive: int
      PeakInstr: InstrId
      TotalRanges: int }

type PressureReport =
    { ByClass: ClassPressureReport[]
      OverallPeakLive: int
      OverallPeakInstr: InstrId }

type RegClassConfig =
    { ClassId: int
      Regs: PhysReg[]
      /// Ascending register-budget occupancy tiers (e.g. [| 32; 64; 128 |] for GPU VGPRs).
      /// Empty array defaults to a single tier equal to Regs.Length.
      OccupancyTiers: int[]
      /// Maximum spill cost tolerated before widening to the next occupancy tier.
      /// 0L prefers widening over any spill; positive values trade cheap cold spills for higher occupancy.
      OccupancySpillThreshold: int64 }

type MultiClassAllocResult =
    { Allocations: DenseMap<VRegId, Allocation>
      SpillCount: int
      SpillCountByClass: int[]
      PeakRegsByClass: int[]
      SelectedTierByClass: int[]
      TotalSpillCost: int64
      UsedRegs: DenseBitset<PhysReg>
      Pressure: PressureReport }

/// Affinity edge between two VRegs (Copy, Phi incoming/dst, or loop back-edge).
/// Satisfying a hint assigns both VRegs to the same physical register, eliminating a MOV.
[<Struct>]
type MoveHint =
    { Src: VRegId
      Dst: VRegId
      Weight: int64 }

/// Fixed physical-register preference hint (e.g., incoming/outgoing internal call-arg or return register).
[<Struct>]
type RegHint =
    { VReg: VRegId
      Preferred: PhysReg
      Weight: int64 }

/// Cheap rematerialization class for definitions that can be re-emitted instead of spilled to stack.
type RematKind =
    | RematNone = 0
    | RematConstInt = 1
    | RematConstFloat = 2
    | RematFrameAddr = 3

/// Rematerialization metadata for a single-definition VReg.
[<Struct>]
type RematSpec =
    { Kind: RematKind
      Payload: int64
      Cost: int64 }

/// Result of multi-class coalescing, biased-coloring, rematerialization-aware register allocation.
type CoalescedAllocResult =
    { Allocations: DenseMap<VRegId, Allocation>
      /// VRegs that were rematerialized instead of consuming a stack spill slot.
      Rematerialized: DenseBitset<VRegId>
      /// Number of MoveHints + RegHints satisfied by the final coloring.
      CoalescedMoves: int
      /// Total valid MoveHints + RegHints considered.
      TotalHints: int
      SpillCount: int
      SpillCountByClass: int[]
      PeakRegsByClass: int[]
      SelectedTierByClass: int[]
      TotalSpillCost: int64
      UsedRegs: DenseBitset<PhysReg>
      Pressure: PressureReport }

/// Live-range split plan isolating a hot inner-loop segment from cold call crossings outside the loop.
[<Struct>]
type LiveRangeSplit =
    { OriginalVReg: VRegId
      HotRange: LiveRange
      ColdBefore: LiveRange voption
      ColdAfter: LiveRange voption
      SplitPointBefore: int
      SplitPointAfter: int }

module RegAlloc =
    let inline private overlaps (inclusiveEnd: bool) (a: LiveRange) (b: LiveRange) : bool =
        let aS = InstrId.index a.Start
        let aE = InstrId.index a.End
        let bS = InstrId.index b.Start
        let bE = InstrId.index b.End
        if inclusiveEnd then
            aS <= bE && bS <= aE
        else
            if aS = aE && bS = bE then aS = bS
            elif aS = aE then bS <= aS && aS < bE
            elif bS = bE then aS <= bS && bS < aE
            else aS < bE && bS < aE

    let private sortIndicesByKey (indices: int[]) (keys: int[]) (tieBreak: int[]) : unit =
        let mutable i = 1
        while i < indices.Length do
            let cur = indices.[i]
            let kCur = keys.[cur]
            let tCur = tieBreak.[cur]
            let mutable j = i - 1
            let mutable moving = true
            while moving && j >= 0 do
                let prev = indices.[j]
                let kPrev = keys.[prev]
                if kPrev > kCur || (kPrev = kCur && tieBreak.[prev] > tCur) then
                    indices.[j + 1] <- prev
                    j <- j - 1
                else
                    moving <- false
            indices.[j + 1] <- cur
            i <- i + 1

    /// Bitset interference graph coloring for scalar GPR / XMM / NEON register files.
    let colorBitset
        (vregCount: int)
        (ranges: DenseMap<VRegId, LiveRange>)
        (classRegs: PhysReg[][])
        (precolored: DenseMap<VRegId, PhysReg>) : ColorAllocResult =
        let allocs = DenseMap.createForVRegs vregCount
        let mutable maxPhys = 0
        let mutable ci = 0
        while ci < classRegs.Length do
            let regs = classRegs.[ci]
            let mutable j = 0
            while j < regs.Length do
                let pi = PhysReg.index regs.[j]
                if pi + 1 > maxPhys then maxPhys <- pi + 1
                j <- j + 1
            ci <- ci + 1
        let usedRegs = DenseBitset.createForPhysRegs (if maxPhys < 64 then 64 else maxPhys)

        let active = Array.zeroCreate<int> vregCount
        let mutable activeCount = 0
        let rangeArr = Array.zeroCreate<LiveRange> vregCount
        let mutable vi = 0
        while vi < vregCount do
            let vr = VRegId.ofIndex vi
            match DenseMap.tryGet ranges vr with
            | ValueSome lr ->
                rangeArr.[vi] <- lr
                active.[activeCount] <- vi
                activeCount <- activeCount + 1
            | ValueNone -> ()
            vi <- vi + 1

        let adj = Array.init vregCount (fun _ -> DenseBitset.createForVRegs vregCount)
        let degree = Array.zeroCreate<int> vregCount
        let mutable a = 0
        while a < activeCount do
            let u = active.[a]
            let lrU = rangeArr.[u]
            let mutable b = a + 1
            while b < activeCount do
                let v = active.[b]
                let lrV = rangeArr.[v]
                if lrU.RegClass = lrV.RegClass && overlaps false lrU lrV then
                    DenseBitset.add adj.[u] (VRegId.ofIndex v)
                    DenseBitset.add adj.[v] (VRegId.ofIndex u)
                    degree.[u] <- degree.[u] + 1
                    degree.[v] <- degree.[v] + 1
                b <- b + 1
            a <- a + 1

        let removed = Array.zeroCreate<byte> vregCount
        let curDeg = Array.copy degree
        let orderStack = Array.zeroCreate<int> activeCount
        let mutable stackTop = 0

        let mutable remaining = 0
        a <- 0
        while a < activeCount do
            let u = active.[a]
            let vr = VRegId.ofIndex u
            match DenseMap.tryGet precolored vr with
            | ValueSome pr ->
                DenseMap.set allocs vr (Reg pr)
                DenseBitset.add usedRegs pr
                removed.[u] <- 1uy
            | ValueNone ->
                remaining <- remaining + 1
            a <- a + 1

        while remaining > 0 do
            let mutable picked = -1
            let mutable k = 0
            while picked < 0 && k < activeCount do
                let u = active.[k]
                if removed.[u] = 0uy then
                    let cls = rangeArr.[u].RegClass
                    let budget = if cls >= 0 && cls < classRegs.Length then classRegs.[cls].Length else 0
                    if curDeg.[u] < budget then picked <- u
                k <- k + 1
            if picked < 0 then
                let mutable bestDeg = -1
                k <- 0
                while k < activeCount do
                    let u = active.[k]
                    if removed.[u] = 0uy && curDeg.[u] > bestDeg then
                        bestDeg <- curDeg.[u]
                        picked <- u
                    k <- k + 1
            removed.[picked] <- 1uy
            orderStack.[stackTop] <- picked
            stackTop <- stackTop + 1
            remaining <- remaining - 1
            let neighbors = adj.[picked]
            k <- 0
            while k < activeCount do
                let w = active.[k]
                if removed.[w] = 0uy && DenseBitset.contains neighbors (VRegId.ofIndex w) then
                    curDeg.[w] <- curDeg.[w] - 1
                k <- k + 1

        let mutable spillCount = 0
        let forbiddenRegs = DenseBitset.createForPhysRegs (if maxPhys < 64 then 64 else maxPhys)
        let forbiddenSpills = DenseBitset.createForSpillSlots (if vregCount < 64 then 64 else vregCount)

        let mutable s = stackTop - 1
        while s >= 0 do
            let u = orderStack.[s]
            let vr = VRegId.ofIndex u
            let cls = rangeArr.[u].RegClass
            let regs = if cls >= 0 && cls < classRegs.Length then classRegs.[cls] else [||]
            DenseBitset.clear forbiddenRegs
            DenseBitset.clear forbiddenSpills
            let neighbors = adj.[u]
            let mutable k = 0
            while k < activeCount do
                let w = active.[k]
                if DenseBitset.contains neighbors (VRegId.ofIndex w) then
                    match DenseMap.tryGet allocs (VRegId.ofIndex w) with
                    | ValueSome (Reg pr) -> DenseBitset.add forbiddenRegs pr
                    | ValueSome (Spill sp) -> DenseBitset.add forbiddenSpills sp
                    | ValueNone -> ()
                k <- k + 1

            let mutable chosenReg = PhysReg.invalid
            let mutable rIdx = 0
            while not (PhysReg.isValid chosenReg) && rIdx < regs.Length do
                if not (DenseBitset.contains forbiddenRegs regs.[rIdx]) then
                    chosenReg <- regs.[rIdx]
                rIdx <- rIdx + 1

            if PhysReg.isValid chosenReg then
                DenseMap.set allocs vr (Reg chosenReg)
                DenseBitset.add usedRegs chosenReg
            else
                // Spill slots share one frame address space across all RegClasses, so any
                // overlapping already-spilled VReg from another RegClass also forbids its slot.
                let lrU = rangeArr.[u]
                let mutable m = 0
                while m < activeCount do
                    let w = active.[m]
                    if w <> u && rangeArr.[w].RegClass <> cls && overlaps false lrU rangeArr.[w] then
                        match DenseMap.tryGet allocs (VRegId.ofIndex w) with
                        | ValueSome (Spill sp) -> DenseBitset.add forbiddenSpills sp
                        | _ -> ()
                    m <- m + 1
                let mutable slot = 0
                while DenseBitset.contains forbiddenSpills (SpillSlot.ofIndex slot) do
                    slot <- slot + 1
                if slot + 1 > spillCount then spillCount <- slot + 1
                DenseMap.set allocs vr (Spill (SpillSlot.ofIndex slot))
            s <- s - 1

        { Allocations = allocs; SpillCount = spillCount; UsedRegs = usedRegs }

    /// Contiguous multi-register linear scan for GPU GRF / VGPR register files.
    let linearScanContigEx
        (vregCount: int)
        (ranges: DenseMap<VRegId, LiveRange>)
        (spanWidths: DenseMap<VRegId, int>)
        (spanAligns: DenseMap<VRegId, int>)
        (regBudget: int)
        (reserved: DenseBitset<PhysReg>)
        (precolored: DenseMap<VRegId, PhysReg>)
        (inclusiveEnd: bool) : ContigAllocResult =
        let allocs = DenseMap.createForVRegs vregCount
        let widthsOut = DenseMap.createForVRegs vregCount

        let mutable n = 0
        let mutable vi = 0
        while vi < vregCount do
            if DenseMap.contains ranges (VRegId.ofIndex vi) then n <- n + 1
            vi <- vi + 1

        let order = Array.zeroCreate<int> n
        let starts = Array.zeroCreate<int> vregCount
        let ends = Array.zeroCreate<int> vregCount
        let tieIdx = Array.init vregCount id
        let widths = Array.create vregCount 1
        let aligns = Array.create vregCount 1
        let mutable k = 0
        vi <- 0
        while vi < vregCount do
            let vr = VRegId.ofIndex vi
            match DenseMap.tryGet ranges vr with
            | ValueSome lr ->
                order.[k] <- vi
                starts.[vi] <- InstrId.index lr.Start
                ends.[vi] <- InstrId.index lr.End
                let w = DenseMap.getOr spanWidths vr 1
                let a = DenseMap.getOr spanAligns vr 1
                widths.[vi] <- if w < 1 then 1 else w
                aligns.[vi] <- if a < 1 then 1 else a
                DenseMap.set widthsOut vr widths.[vi]
                k <- k + 1
            | ValueNone -> ()
            vi <- vi + 1

        sortIndicesByKey order starts tieIdx

        let busy = Array.zeroCreate<byte> regBudget
        let mutable r = 0
        while r < regBudget do
            if DenseBitset.contains reserved (PhysReg.ofIndex r) then busy.[r] <- 1uy
            r <- r + 1

        let activeVReg = Array.zeroCreate<int> n
        let activeBase = Array.zeroCreate<int> n
        let activeWidth = Array.zeroCreate<int> n
        let activeEnd = Array.zeroCreate<int> n
        let activePinned = Array.zeroCreate<byte> n
        let mutable activeLen = 0
        let mutable spillCount = 0
        let mutable peakRegs = 0

        let findContig (w: int) (al: int) : int =
            let mutable cand = 0
            let mutable found = -1
            while found < 0 && cand + w <= regBudget do
                if cand % al = 0 then
                    let mutable ok = true
                    let mutable j = 0
                    while ok && j < w do
                        if busy.[cand + j] <> 0uy then ok <- false
                        j <- j + 1
                    if ok then found <- cand
                cand <- cand + 1
            found

        let markRange (b: int) (w: int) (v: byte) =
            let mutable j = 0
            while j < w do
                busy.[b + j] <- v
                j <- j + 1

        let mutable idx = 0
        while idx < n do
            let cur = order.[idx]
            let curVr = VRegId.ofIndex cur
            let curStart = starts.[cur]
            let curEnd = ends.[cur]
            let curW = widths.[cur]
            let curAl = aligns.[cur]

            let mutable a = 0
            while a < activeLen do
                let expired =
                    if inclusiveEnd then activeEnd.[a] < curStart
                    else activeEnd.[a] <= curStart && not (activeEnd.[a] = curStart && starts.[activeVReg.[a]] = curStart)
                if expired then
                    markRange activeBase.[a] activeWidth.[a] 0uy
                    activeLen <- activeLen - 1
                    activeVReg.[a] <- activeVReg.[activeLen]
                    activeBase.[a] <- activeBase.[activeLen]
                    activeWidth.[a] <- activeWidth.[activeLen]
                    activeEnd.[a] <- activeEnd.[activeLen]
                    activePinned.[a] <- activePinned.[activeLen]
                else
                    a <- a + 1

            match DenseMap.tryGet precolored curVr with
            | ValueSome fixedReg ->
                let b = PhysReg.index fixedReg
                markRange b curW 1uy
                DenseMap.set allocs curVr (Reg fixedReg)
                if b + curW > peakRegs then peakRegs <- b + curW
                activeVReg.[activeLen] <- cur
                activeBase.[activeLen] <- b
                activeWidth.[activeLen] <- curW
                activeEnd.[activeLen] <- curEnd
                activePinned.[activeLen] <- 1uy
                activeLen <- activeLen + 1
            | ValueNone ->
                let mutable baseReg = findContig curW curAl
                let mutable spillSelf = false
                while baseReg < 0 && not spillSelf do
                    let mutable victim = -1
                    let mutable farthest = curEnd
                    a <- 0
                    while a < activeLen do
                        if activePinned.[a] = 0uy && activeEnd.[a] > curEnd then
                            let better =
                                if activeEnd.[a] > farthest then true
                                elif activeEnd.[a] = farthest && victim >= 0 then
                                    let av = activeVReg.[a]
                                    let vv = activeVReg.[victim]
                                    starts.[av] < starts.[vv] || (starts.[av] = starts.[vv] && av < vv)
                                else false
                            if better then
                                farthest <- activeEnd.[a]
                                victim <- a
                        a <- a + 1
                    if victim < 0 then
                        spillSelf <- true
                    else
                        let vicVReg = activeVReg.[victim]
                        markRange activeBase.[victim] activeWidth.[victim] 0uy
                        DenseMap.set allocs (VRegId.ofIndex vicVReg) (Spill (SpillSlot.ofIndex spillCount))
                        spillCount <- spillCount + 1
                        activeLen <- activeLen - 1
                        activeVReg.[victim] <- activeVReg.[activeLen]
                        activeBase.[victim] <- activeBase.[activeLen]
                        activeWidth.[victim] <- activeWidth.[activeLen]
                        activeEnd.[victim] <- activeEnd.[activeLen]
                        activePinned.[victim] <- activePinned.[activeLen]
                        baseReg <- findContig curW curAl

                if not spillSelf && baseReg >= 0 then
                    markRange baseReg curW 1uy
                    DenseMap.set allocs curVr (Reg (PhysReg.ofIndex baseReg))
                    if baseReg + curW > peakRegs then peakRegs <- baseReg + curW
                    activeVReg.[activeLen] <- cur
                    activeBase.[activeLen] <- baseReg
                    activeWidth.[activeLen] <- curW
                    activeEnd.[activeLen] <- curEnd
                    activePinned.[activeLen] <- 0uy
                    activeLen <- activeLen + 1
                else
                    DenseMap.set allocs curVr (Spill (SpillSlot.ofIndex spillCount))
                    spillCount <- spillCount + 1

            idx <- idx + 1

        { Allocations = allocs; SpanWidths = widthsOut; SpillCount = spillCount; PeakRegs = peakRegs }

    let linearScanContig
        (vregCount: int)
        (ranges: DenseMap<VRegId, LiveRange>)
        (spanWidths: DenseMap<VRegId, int>)
        (spanAligns: DenseMap<VRegId, int>)
        (regBudget: int)
        (reserved: DenseBitset<PhysReg>) : ContigAllocResult =
        linearScanContigEx vregCount ranges spanWidths spanAligns regBudget reserved (DenseMap.createForVRegs vregCount) true

    /// Verify that no two overlapping VRegs receive overlapping physical registers (or contiguous spans).
    let verifyNoInterference
        (inclusiveEnd: bool)
        (vregCount: int)
        (ranges: DenseMap<VRegId, LiveRange>)
        (allocs: DenseMap<VRegId, Allocation>)
        (spanWidths: DenseMap<VRegId, int>) : bool =
        let mutable ok = true
        let mutable i = 0
        while ok && i < vregCount do
            let vi = VRegId.ofIndex i
            match DenseMap.tryGet ranges vi, DenseMap.tryGet allocs vi with
            | ValueSome ri, ValueSome (Reg pi) ->
                let bi = PhysReg.index pi
                let wi = DenseMap.getOr spanWidths vi 1
                let mutable j = i + 1
                while ok && j < vregCount do
                    let vj = VRegId.ofIndex j
                    match DenseMap.tryGet ranges vj, DenseMap.tryGet allocs vj with
                    | ValueSome rj, ValueSome (Reg pj) when ri.RegClass = rj.RegClass && overlaps inclusiveEnd ri rj ->
                        let bj = PhysReg.index pj
                        let wj = DenseMap.getOr spanWidths vj 1
                        if bi < bj + wj && bj < bi + wi then ok <- false
                    | _ -> ()
                    j <- j + 1
            | _ -> ()
            i <- i + 1
        ok

    /// Sweep-line live-range pressure report across register classes, weighted by span width.
    let analyzePressureWithSpans
        (vregCount: int)
        (classCount: int)
        (ranges: DenseMap<VRegId, LiveRange>)
        (spanWidths: DenseMap<VRegId, int>)
        (inclusiveEnd: bool) : PressureReport =
        let safeClasses = if classCount < 1 then 1 else classCount
        let totalRangesByClass = Array.zeroCreate<int> safeClasses
        let mutable rangeCount = 0
        let mutable vi = 0
        while vi < vregCount do
            let vr = VRegId.ofIndex vi
            match DenseMap.tryGet ranges vr with
            | ValueSome lr ->
                rangeCount <- rangeCount + 1
                if lr.RegClass >= 0 && lr.RegClass < safeClasses then
                    totalRangesByClass.[lr.RegClass] <- totalRangesByClass.[lr.RegClass] + 1
            | ValueNone -> ()
            vi <- vi + 1

        // Build sweep events: +w at Start, -w at End (ordered so starts come before ends if inclusiveEnd,
        // or ends come before starts if exclusiveEnd).
        let evCount = rangeCount * 2
        let evPos = Array.zeroCreate<int> evCount
        let evKind = Array.zeroCreate<int> evCount // 0 = release before acquire (exclusive), 1 = acquire, 2 = release after acquire (inclusive)
        let evDelta = Array.zeroCreate<int> evCount
        let evClass = Array.zeroCreate<int> evCount
        let evOrder = Array.init evCount id
        let mutable ei = 0
        vi <- 0
        while vi < vregCount do
            let vr = VRegId.ofIndex vi
            match DenseMap.tryGet ranges vr with
            | ValueSome lr ->
                let w0 = DenseMap.getOr spanWidths vr 1
                let w = if w0 < 1 then 1 else w0
                let sPos = InstrId.index lr.Start
                let ePos = InstrId.index lr.End
                evPos.[ei] <- sPos
                evKind.[ei] <- 1
                evDelta.[ei] <- w
                evClass.[ei] <- lr.RegClass
                ei <- ei + 1

                evPos.[ei] <- ePos
                evKind.[ei] <- if inclusiveEnd || sPos = ePos then 2 else 0
                evDelta.[ei] <- -w
                evClass.[ei] <- lr.RegClass
                ei <- ei + 1
            | ValueNone -> ()
            vi <- vi + 1

        sortIndicesByKey evOrder evPos evKind

        let curByClass = Array.zeroCreate<int> safeClasses
        let peakByClass = Array.zeroCreate<int> safeClasses
        let peakInstrByClass = Array.create safeClasses -1
        let mutable curAll = 0
        let mutable peakAll = 0
        let mutable peakAllInstr = -1

        let mutable k = 0
        while k < evCount do
            let idx = evOrder.[k]
            let pos = evPos.[idx]
            let delta = evDelta.[idx]
            let cls = evClass.[idx]
            curAll <- curAll + delta
            if curAll > peakAll then
                peakAll <- curAll
                peakAllInstr <- pos
            if cls >= 0 && cls < safeClasses then
                curByClass.[cls] <- curByClass.[cls] + delta
                if curByClass.[cls] > peakByClass.[cls] then
                    peakByClass.[cls] <- curByClass.[cls]
                    peakInstrByClass.[cls] <- pos
            k <- k + 1

        let byClass = Array.zeroCreate<ClassPressureReport> safeClasses
        let mutable c = 0
        while c < safeClasses do
            byClass.[c] <-
                { RegClass = c
                  PeakLive = peakByClass.[c]
                  PeakInstr = if peakInstrByClass.[c] >= 0 then InstrId.ofIndex peakInstrByClass.[c] else InstrId.invalid
                  TotalRanges = totalRangesByClass.[c] }
            c <- c + 1

        { ByClass = byClass
          OverallPeakLive = peakAll
          OverallPeakInstr = if peakAllInstr >= 0 then InstrId.ofIndex peakAllInstr else InstrId.invalid }

    /// Scalar live-range pressure report (each VReg has unit width 1).
    let analyzePressure
        (vregCount: int)
        (classCount: int)
        (ranges: DenseMap<VRegId, LiveRange>)
        (inclusiveEnd: bool) : PressureReport =
        analyzePressureWithSpans vregCount classCount ranges (DenseMap.createForVRegs vregCount) inclusiveEnd

    /// Compute loop-depth-weighted spill costs for every VReg: each def or use in a block
    /// at natural-loop nesting depth `d` adds `10^(min(d, 6))`.
    let computeSpillCosts
        (cfg: CfgView)
        (dom: DomInfo)
        (vregCount: int)
        (blockInstrs: DenseMap<BlockId, InstrDefUse[]>) : DenseMap<VRegId, int64> =
        let n = cfg.BlockCount
        let depths = Array.zeroCreate<int> n
        let loops = Cfg.naturalLoops cfg dom
        let mutable li = 0
        while li < loops.Length do
            let body = loops.[li].Body
            let mutable b = 0
            while b < n do
                if DenseBitset.contains body (BlockId.ofIndex b) then
                    depths.[b] <- depths.[b] + 1
                b <- b + 1
            li <- li + 1

        let pow10 (d: int) : int64 =
            let clamped = if d < 0 then 0 elif d > 6 then 6 else d
            let mutable acc = 1L
            let mutable k = 0
            while k < clamped do
                acc <- acc * 10L
                k <- k + 1
            acc

        let costs = Array.zeroCreate<int64> vregCount
        let emptyInstrs : InstrDefUse[] = [||]
        let mutable oi = 0
        while oi < dom.RpoOrder.Length do
            let bid = dom.RpoOrder.[oi]
            let bi = BlockId.index bid
            let weight = if bi >= 0 && bi < n then pow10 depths.[bi] else 1L
            let insArr = DenseMap.getOr blockInstrs bid emptyInstrs
            let mutable i = 0
            while i < insArr.Length do
                let ins = insArr.[i]
                let mutable j = 0
                while j < ins.Uses.Length do
                    let vi = VRegId.index ins.Uses.[j]
                    if vi >= 0 && vi < vregCount then costs.[vi] <- costs.[vi] + weight
                    j <- j + 1
                j <- 0
                while j < ins.Defs.Length do
                    let vi = VRegId.index ins.Defs.[j]
                    if vi >= 0 && vi < vregCount then costs.[vi] <- costs.[vi] + weight
                    j <- j + 1
                i <- i + 1
            oi <- oi + 1

        let out = DenseMap.createForVRegs vregCount
        let mutable vi = 0
        while vi < vregCount do
            if costs.[vi] > 0L then
                DenseMap.set out (VRegId.ofIndex vi) costs.[vi]
            vi <- vi + 1
        out

    /// Multi-class, occupancy-aware, loop-depth-spill-weighted Chaitin-Briggs graph coloring.
    /// Independently colors each register class (e.g. SGPR/VGPR or GPR/FPR), tries ascending
    /// occupancy tiers before widening, spills lowest `spillCost / degree` VRegs first, and
    /// returns full per-class register peaks, spill counts, and live-range pressure report.
    let colorOccupancyAware
        (vregCount: int)
        (ranges: DenseMap<VRegId, LiveRange>)
        (classConfigs: RegClassConfig[])
        (spillCosts: DenseMap<VRegId, int64>)
        (precolored: DenseMap<VRegId, PhysReg>) : MultiClassAllocResult =
        let mutable classCount = classConfigs.Length
        let mutable maxPhys = 0
        let mutable ci = 0
        while ci < classConfigs.Length do
            let cfg = classConfigs.[ci]
            if cfg.ClassId + 1 > classCount then classCount <- cfg.ClassId + 1
            let mutable r = 0
            while r < cfg.Regs.Length do
                let pi = PhysReg.index cfg.Regs.[r]
                if pi + 1 > maxPhys then maxPhys <- pi + 1
                r <- r + 1
            ci <- ci + 1

        let safeClasses = if classCount < 1 then 1 else classCount
        let cfgByClass = Array.zeroCreate<RegClassConfig voption> safeClasses
        ci <- 0
        while ci < classConfigs.Length do
            let cfg = classConfigs.[ci]
            if cfg.ClassId >= 0 && cfg.ClassId < safeClasses then
                cfgByClass.[cfg.ClassId] <- ValueSome cfg
            ci <- ci + 1

        let pressure = analyzePressure vregCount safeClasses ranges false
        let allocs = DenseMap.createForVRegs vregCount
        let usedRegs = DenseBitset.createForPhysRegs (if maxPhys < 64 then 64 else maxPhys)
        let spillCountByClass = Array.zeroCreate<int> safeClasses
        let peakRegsByClass = Array.zeroCreate<int> safeClasses
        let selectedTierByClass = Array.zeroCreate<int> safeClasses
        let mutable totalSpillCount = 0
        let mutable totalSpillCost = 0L

        let forbiddenRegs = DenseBitset.createForPhysRegs (if maxPhys < 64 then 64 else maxPhys)
        let forbiddenSpills = DenseBitset.createForSpillSlots (if vregCount < 64 then 64 else vregCount)

        // Color each register class independently so classes like SGPR/VGPR or GPR/FPR never interfere.
        let mutable cls = 0
        while cls < safeClasses do
            // Collect VRegs belonging to this class
            let members = Array.zeroCreate<int> vregCount
            let memberRanges = Array.zeroCreate<LiveRange> vregCount
            let mutable mCount = 0
            let mutable vi = 0
            while vi < vregCount do
                let vr = VRegId.ofIndex vi
                match DenseMap.tryGet ranges vr with
                | ValueSome lr when lr.RegClass = cls ->
                    members.[mCount] <- vi
                    memberRanges.[mCount] <- lr
                    mCount <- mCount + 1
                | _ -> ()
                vi <- vi + 1

            let classCfgOpt = cfgByClass.[cls]
            let allRegs, rawTiers, spillThreshold =
                match classCfgOpt with
                | ValueSome cc -> cc.Regs, cc.OccupancyTiers, cc.OccupancySpillThreshold
                | ValueNone -> [||], [||], 0L

            let tiers =
                if rawTiers.Length > 0 then rawTiers
                else [| allRegs.Length |]

            if mCount > 0 then
                // Build local interference graph on 0 .. mCount-1
                let adj = Array.init mCount (fun _ -> DenseBitset.create mCount id)
                let baseDeg = Array.zeroCreate<int> mCount
                let mutable a = 0
                while a < mCount do
                    let lrA = memberRanges.[a]
                    let mutable b = a + 1
                    while b < mCount do
                        if overlaps false lrA memberRanges.[b] then
                            DenseBitset.add adj.[a] b
                            DenseBitset.add adj.[b] a
                            baseDeg.[a] <- baseDeg.[a] + 1
                            baseDeg.[b] <- baseDeg.[b] + 1
                        b <- b + 1
                    a <- a + 1

                let memberCost = Array.zeroCreate<int64> mCount
                a <- 0
                while a < mCount do
                    let c0 = DenseMap.getOr spillCosts (VRegId.ofIndex members.[a]) 1L
                    memberCost.[a] <- if c0 < 1L then 1L else c0
                    a <- a + 1

                // Try each occupancy tier from tightest to widest
                let mutable bestTier = tiers.[tiers.Length - 1]
                let mutable bestSpillCount = 0
                let mutable bestSpillCost = 0L
                let mutable bestPeakRegs = 0
                let mutable bestAllocs = Array.zeroCreate<Allocation> mCount
                let mutable accepted = false
                let mutable ti = 0
                while not accepted && ti < tiers.Length do
                    let rawBudget = tiers.[ti]
                    let budget =
                        if rawBudget < 0 then 0
                        elif rawBudget > allRegs.Length then allRegs.Length
                        else rawBudget

                    let tierAllocs = Array.zeroCreate<Allocation> mCount
                    let hasAlloc = Array.zeroCreate<byte> mCount
                    let removed = Array.zeroCreate<byte> mCount
                    let curDeg = Array.copy baseDeg
                    let orderStack = Array.zeroCreate<int> mCount
                    let mutable stackTop = 0
                    let mutable remaining = 0

                    a <- 0
                    while a < mCount do
                        let vr = VRegId.ofIndex members.[a]
                        match DenseMap.tryGet precolored vr with
                        | ValueSome pr ->
                            tierAllocs.[a] <- Reg pr
                            hasAlloc.[a] <- 1uy
                            removed.[a] <- 1uy
                        | ValueNone ->
                            remaining <- remaining + 1
                        a <- a + 1

                    while remaining > 0 do
                        let mutable picked = -1
                        let mutable k = 0
                        while picked < 0 && k < mCount do
                            if removed.[k] = 0uy && curDeg.[k] < budget then
                                picked <- k
                            k <- k + 1
                        if picked < 0 then
                            // Spill candidate: minimize spillCost / max(1, curDeg)
                            // Cross-multiply to avoid floats: cost[k] * deg[best] < cost[best] * deg[k]
                            let mutable bestIdx = -1
                            let mutable bestCost = 0L
                            let mutable bestDeg = 1L
                            k <- 0
                            while k < mCount do
                                if removed.[k] = 0uy then
                                    let ck = memberCost.[k]
                                    let dk = int64 (if curDeg.[k] < 1 then 1 else curDeg.[k])
                                    if bestIdx < 0 then
                                        bestIdx <- k
                                        bestCost <- ck
                                        bestDeg <- dk
                                    else
                                        let lhs = ck * bestDeg
                                        let rhs = bestCost * dk
                                        if lhs < rhs || (lhs = rhs && dk > bestDeg) then
                                            bestIdx <- k
                                            bestCost <- ck
                                            bestDeg <- dk
                                k <- k + 1
                            picked <- bestIdx

                        removed.[picked] <- 1uy
                        orderStack.[stackTop] <- picked
                        stackTop <- stackTop + 1
                        remaining <- remaining - 1
                        let nb = adj.[picked]
                        k <- 0
                        while k < mCount do
                            if removed.[k] = 0uy && DenseBitset.contains nb k then
                                curDeg.[k] <- curDeg.[k] - 1
                            k <- k + 1

                    let mutable tierSpillCount = 0
                    let mutable tierSpillCost = 0L
                    let tierUsed = DenseBitset.createForPhysRegs (if maxPhys < 64 then 64 else maxPhys)
                    a <- 0
                    while a < mCount do
                        if hasAlloc.[a] <> 0uy then
                            match tierAllocs.[a] with
                            | Reg pr -> DenseBitset.add tierUsed pr
                            | Spill _ -> ()
                        a <- a + 1

                    let mutable s = stackTop - 1
                    while s >= 0 do
                        let u = orderStack.[s]
                        DenseBitset.clear forbiddenRegs
                        DenseBitset.clear forbiddenSpills
                        let nb = adj.[u]
                        let mutable k = 0
                        while k < mCount do
                            if hasAlloc.[k] <> 0uy && DenseBitset.contains nb k then
                                match tierAllocs.[k] with
                                | Reg pr -> DenseBitset.add forbiddenRegs pr
                                | Spill sp -> DenseBitset.add forbiddenSpills sp
                            k <- k + 1

                        let mutable chosenReg = PhysReg.invalid
                        let mutable rIdx = 0
                        while not (PhysReg.isValid chosenReg) && rIdx < budget do
                            if not (DenseBitset.contains forbiddenRegs allRegs.[rIdx]) then
                                chosenReg <- allRegs.[rIdx]
                            rIdx <- rIdx + 1

                        if PhysReg.isValid chosenReg then
                            tierAllocs.[u] <- Reg chosenReg
                            hasAlloc.[u] <- 1uy
                            DenseBitset.add tierUsed chosenReg
                        else
                            let mutable slot = 0
                            while DenseBitset.contains forbiddenSpills (SpillSlot.ofIndex slot) do
                                slot <- slot + 1
                            if slot + 1 > tierSpillCount then tierSpillCount <- slot + 1
                            tierSpillCost <- tierSpillCost + memberCost.[u]
                            tierAllocs.[u] <- Spill (SpillSlot.ofIndex slot)
                            hasAlloc.[u] <- 1uy
                        s <- s - 1

                    let tierPeak = DenseBitset.count tierUsed
                    bestTier <- budget
                    bestSpillCount <- tierSpillCount
                    bestSpillCost <- tierSpillCost
                    bestPeakRegs <- tierPeak
                    bestAllocs <- tierAllocs

                    if tierSpillCost <= spillThreshold || ti = tiers.Length - 1 then
                        accepted <- true
                    ti <- ti + 1

                // Commit winning tier allocations into global map (offsetting spill slots across classes)
                let spillBase = totalSpillCount
                a <- 0
                while a < mCount do
                    let vr = VRegId.ofIndex members.[a]
                    match bestAllocs.[a] with
                    | Reg pr ->
                        DenseMap.set allocs vr (Reg pr)
                        DenseBitset.add usedRegs pr
                    | Spill sp ->
                        DenseMap.set allocs vr (Spill (SpillSlot.ofIndex (spillBase + SpillSlot.index sp)))
                    a <- a + 1

                spillCountByClass.[cls] <- bestSpillCount
                peakRegsByClass.[cls] <- bestPeakRegs
                selectedTierByClass.[cls] <- bestTier
                totalSpillCount <- totalSpillCount + bestSpillCount
                totalSpillCost <- totalSpillCost + bestSpillCost
            else
                selectedTierByClass.[cls] <- if tiers.Length > 0 then tiers.[0] else 0

            cls <- cls + 1

        { Allocations = allocs
          SpillCount = totalSpillCount
          SpillCountByClass = spillCountByClass
          PeakRegsByClass = peakRegsByClass
          SelectedTierByClass = selectedTierByClass
          TotalSpillCost = totalSpillCost
          UsedRegs = usedRegs
          Pressure = pressure }

    /// Multi-class, occupancy-aware, loop-depth-weighted Chaitin-Briggs graph coloring with:
    ///   1. Conservative Briggs move coalescing on non-interfering `MoveHint` pairs (Copy / Phi).
    ///   2. Weighted biased coloring from `MoveHint`s and fixed `RegHint`s (call-arg / return targets).
    ///   3. Constant & frame-address rematerialization (`RematSpec`): lowers spill priority of cheap
    ///      rematerializable values and marks uncolored ones in `Rematerialized` with zero spill slots.
    let private multiIntervalsOverlap (a: struct (int * int)[]) (b: struct (int * int)[]) : bool =
        let mutable i = 0
        let mutable j = 0
        let mutable hit = false
        while not hit && i < a.Length && j < b.Length do
            let struct (a0, a1) = a.[i]
            let struct (b0, b1) = b.[j]
            if a0 <= b1 && b0 <= a1 then
                hit <- true
            elif a1 < b0 then
                i <- i + 1
            else
                j <- j + 1
        hit

    let private colorCoalescingImpl
        (vregCount: int)
        (ranges: DenseMap<VRegId, LiveRange>)
        (multiIntervals: struct (int * int)[][])
        (classConfigs: RegClassConfig[])
        (spillCosts: DenseMap<VRegId, int64>)
        (precolored: DenseMap<VRegId, PhysReg>)
        (moveHints: MoveHint[])
        (regHints: RegHint[])
        (rematSpecs: DenseMap<VRegId, RematSpec>) : CoalescedAllocResult =
        let mutable classCount = classConfigs.Length
        let mutable maxPhys = 0
        let mutable ci = 0
        while ci < classConfigs.Length do
            let cfg = classConfigs.[ci]
            if cfg.ClassId + 1 > classCount then classCount <- cfg.ClassId + 1
            let mutable r = 0
            while r < cfg.Regs.Length do
                let pi = PhysReg.index cfg.Regs.[r]
                if pi + 1 > maxPhys then maxPhys <- pi + 1
                r <- r + 1
            ci <- ci + 1
        // Also ensure maxPhys covers precolored & RegHint targets
        let mutable hi = 0
        while hi < regHints.Length do
            let pi = PhysReg.index regHints.[hi].Preferred
            if pi + 1 > maxPhys then maxPhys <- pi + 1
            hi <- hi + 1

        let safeClasses = if classCount < 1 then 1 else classCount
        let cfgByClass = Array.zeroCreate<RegClassConfig voption> safeClasses
        ci <- 0
        while ci < classConfigs.Length do
            let cfg = classConfigs.[ci]
            if cfg.ClassId >= 0 && cfg.ClassId < safeClasses then
                cfgByClass.[cfg.ClassId] <- ValueSome cfg
            ci <- ci + 1

        let pressure = analyzePressure vregCount safeClasses ranges false
        let allocs = DenseMap.createForVRegs vregCount
        let rematerialized = DenseBitset.createForVRegs (if vregCount < 64 then 64 else vregCount)
        let physCap = if maxPhys < 64 then 64 else maxPhys
        let usedRegs = DenseBitset.createForPhysRegs physCap
        let spillCountByClass = Array.zeroCreate<int> safeClasses
        let peakRegsByClass = Array.zeroCreate<int> safeClasses
        let selectedTierByClass = Array.zeroCreate<int> safeClasses
        let mutable totalSpillCount = 0
        let mutable totalSpillCost = 0L

        let forbiddenRegs = DenseBitset.createForPhysRegs physCap
        let forbiddenSpills = DenseBitset.createForSpillSlots (if vregCount < 64 then 64 else vregCount)
        let regScore = Array.zeroCreate<int64> physCap

        // Sort moveHints indices descending by weight (insertion sort, deterministic tie-break)
        let mhOrder = Array.init moveHints.Length id
        let mutable mi = 1
        while mi < mhOrder.Length do
            let cur = mhOrder.[mi]
            let wCur = moveHints.[cur].Weight
            let mutable j = mi - 1
            let mutable moving = true
            while moving && j >= 0 do
                let prev = mhOrder.[j]
                if moveHints.[prev].Weight < wCur then
                    mhOrder.[j + 1] <- prev
                    j <- j - 1
                else
                    moving <- false
            mhOrder.[j + 1] <- cur
            mi <- mi + 1

        let memberPos = Array.create vregCount -1

        let mutable cls = 0
        while cls < safeClasses do
            let members = Array.zeroCreate<int> vregCount
            let memberRanges = Array.zeroCreate<LiveRange> vregCount
            let mutable mCount = 0
            let mutable vi = 0
            while vi < vregCount do
                let vr = VRegId.ofIndex vi
                match DenseMap.tryGet ranges vr with
                | ValueSome lr when lr.RegClass = cls ->
                    memberPos.[vi] <- mCount
                    members.[mCount] <- vi
                    memberRanges.[mCount] <- lr
                    mCount <- mCount + 1
                | _ ->
                    memberPos.[vi] <- -1
                vi <- vi + 1

            let classCfgOpt = cfgByClass.[cls]
            let allRegs, rawTiers, spillThreshold =
                match classCfgOpt with
                | ValueSome cc -> cc.Regs, cc.OccupancyTiers, cc.OccupancySpillThreshold
                | ValueNone -> [||], [||], 0L

            let tiers =
                if rawTiers.Length > 0 then rawTiers
                else [| allRegs.Length |]

            if mCount > 0 then
                // Build local interference graph on 0 .. mCount-1
                let hasMulti = not (isNull multiIntervals)
                let baseAdj = Array.init mCount (fun _ -> DenseBitset.create mCount id)
                let baseDeg = Array.zeroCreate<int> mCount
                let mutable a = 0
                while a < mCount do
                    let lrA = memberRanges.[a]
                    let ivA = if hasMulti then multiIntervals.[members.[a]] else null
                    let mutable b = a + 1
                    while b < mCount do
                        let interf =
                            if hasMulti then multiIntervalsOverlap ivA multiIntervals.[members.[b]]
                            else overlaps false lrA memberRanges.[b]
                        if interf then
                            DenseBitset.add baseAdj.[a] b
                            DenseBitset.add baseAdj.[b] a
                            baseDeg.[a] <- baseDeg.[a] + 1
                            baseDeg.[b] <- baseDeg.[b] + 1
                        b <- b + 1
                    a <- a + 1

                let memberCost = Array.zeroCreate<int64> mCount
                let memberIsRemat = Array.zeroCreate<byte> mCount
                a <- 0
                while a < mCount do
                    let vr = VRegId.ofIndex members.[a]
                    let c0 = DenseMap.getOr spillCosts vr 1L
                    let baseC = if c0 < 1L then 1L else c0
                    match DenseMap.tryGet rematSpecs vr with
                    | ValueSome rs when rs.Kind <> RematKind.RematNone ->
                        let rc = if rs.Cost < 1L then 1L else rs.Cost
                        memberCost.[a] <- if rc < baseC then rc else baseC
                        memberIsRemat.[a] <- 1uy
                    | _ ->
                        memberCost.[a] <- baseC
                    a <- a + 1

                // Filter MoveHints & RegHints belonging to this class
                let clsMhSrc = Array.zeroCreate<int> moveHints.Length
                let clsMhDst = Array.zeroCreate<int> moveHints.Length
                let clsMhWt = Array.zeroCreate<int64> moveHints.Length
                let mutable clsMhCount = 0
                mi <- 0
                while mi < mhOrder.Length do
                    let h = moveHints.[mhOrder.[mi]]
                    let si = VRegId.index h.Src
                    let di = VRegId.index h.Dst
                    if si >= 0 && si < vregCount && di >= 0 && di < vregCount && si <> di then
                        let sp = memberPos.[si]
                        let dp = memberPos.[di]
                        if sp >= 0 && dp >= 0 && not (DenseBitset.contains baseAdj.[sp] dp) then
                            clsMhSrc.[clsMhCount] <- sp
                            clsMhDst.[clsMhCount] <- dp
                            clsMhWt.[clsMhCount] <- if h.Weight < 1L then 1L else h.Weight
                            clsMhCount <- clsMhCount + 1
                    mi <- mi + 1

                // Per-member CSR lists of RegHints and MoveHints for O(deg_hint) biased coloring
                let rhCount = Array.zeroCreate<int> mCount
                hi <- 0
                while hi < regHints.Length do
                    let h = regHints.[hi]
                    let vi2 = VRegId.index h.VReg
                    if vi2 >= 0 && vi2 < vregCount then
                        let p = memberPos.[vi2]
                        if p >= 0 then rhCount.[p] <- rhCount.[p] + 1
                    hi <- hi + 1
                let rhOff = Array.zeroCreate<int> (mCount + 1)
                a <- 0
                while a < mCount do
                    rhOff.[a + 1] <- rhOff.[a] + rhCount.[a]
                    a <- a + 1
                let rhTotal = rhOff.[mCount]
                let rhReg = Array.zeroCreate<int> rhTotal
                let rhWt = Array.zeroCreate<int64> rhTotal
                let rhCur = Array.copy rhOff
                hi <- 0
                while hi < regHints.Length do
                    let h = regHints.[hi]
                    let vi2 = VRegId.index h.VReg
                    if vi2 >= 0 && vi2 < vregCount then
                        let p = memberPos.[vi2]
                        if p >= 0 then
                            let idx = rhCur.[p]
                            rhCur.[p] <- idx + 1
                            rhReg.[idx] <- PhysReg.index h.Preferred
                            rhWt.[idx] <- if h.Weight < 1L then 1L else h.Weight
                    hi <- hi + 1

                let mhAdjCount = Array.zeroCreate<int> mCount
                mi <- 0
                while mi < clsMhCount do
                    mhAdjCount.[clsMhSrc.[mi]] <- mhAdjCount.[clsMhSrc.[mi]] + 1
                    mhAdjCount.[clsMhDst.[mi]] <- mhAdjCount.[clsMhDst.[mi]] + 1
                    mi <- mi + 1
                let mhOff = Array.zeroCreate<int> (mCount + 1)
                a <- 0
                while a < mCount do
                    mhOff.[a + 1] <- mhOff.[a] + mhAdjCount.[a]
                    a <- a + 1
                let mhTotal = mhOff.[mCount]
                let mhPeer = Array.zeroCreate<int> mhTotal
                let mhPeerWt = Array.zeroCreate<int64> mhTotal
                let mhCur = Array.copy mhOff
                mi <- 0
                while mi < clsMhCount do
                    let u = clsMhSrc.[mi]
                    let v = clsMhDst.[mi]
                    let w = clsMhWt.[mi]
                    let iu = mhCur.[u]
                    mhCur.[u] <- iu + 1
                    mhPeer.[iu] <- v
                    mhPeerWt.[iu] <- w
                    let iv = mhCur.[v]
                    mhCur.[v] <- iv + 1
                    mhPeer.[iv] <- u
                    mhPeerWt.[iv] <- w
                    mi <- mi + 1

                let mutable bestTier = tiers.[tiers.Length - 1]
                let mutable bestSpillCount = 0
                let mutable bestSpillCost = 0L
                let mutable bestPeakRegs = 0
                let mutable bestAllocs = Array.zeroCreate<Allocation> mCount
                let mutable bestRemat = Array.zeroCreate<byte> mCount
                let mutable accepted = false
                let mutable ti = 0

                while not accepted && ti < tiers.Length do
                    let rawBudget = tiers.[ti]
                    let budget =
                        if rawBudget < 0 then 0
                        elif rawBudget > allRegs.Length then allRegs.Length
                        else rawBudget

                    // Conservative Briggs coalescing via union-find on a working copy of adjacency
                    let parent = Array.init mCount id
                    let findRoot (x0: int) : int =
                        let mutable x = x0
                        while parent.[x] <> x do
                            parent.[x] <- parent.[parent.[x]]
                            x <- parent.[x]
                        x

                    let workAdj = Array.init mCount (fun i -> DenseBitset.clone baseAdj.[i])
                    let workDeg = Array.copy baseDeg
                    let workPre = Array.create mCount -1
                    let workCost = Array.copy memberCost
                    let workRemat = Array.copy memberIsRemat
                    a <- 0
                    while a < mCount do
                        match DenseMap.tryGet precolored (VRegId.ofIndex members.[a]) with
                        | ValueSome pr -> workPre.[a] <- PhysReg.index pr
                        | ValueNone -> ()
                        a <- a + 1

                    // Coalesce highest-weight non-interfering move pairs passing Briggs criterion
                    mi <- 0
                    while mi < clsMhCount do
                        let u = findRoot clsMhSrc.[mi]
                        let v = findRoot clsMhDst.[mi]
                        if u <> v && not (DenseBitset.contains workAdj.[u] v) then
                            let preOk =
                                workPre.[u] < 0 || workPre.[v] < 0 || workPre.[u] = workPre.[v]
                            // Never coalesce a rematerializable constant with a non-remat node that might spill
                            let rematOk = workRemat.[u] = workRemat.[v]
                            if preOk && rematOk then
                                // Briggs criterion: count combined neighbors with degree >= budget
                                let mutable highDeg = 0
                                let mutable nb = 0
                                while nb < mCount && highDeg < budget do
                                    if parent.[nb] = nb && nb <> u && nb <> v then
                                        let inU = DenseBitset.contains workAdj.[u] nb
                                        let inV = DenseBitset.contains workAdj.[v] nb
                                        if inU || inV then
                                            let effDeg = if inU && inV then workDeg.[nb] - 1 else workDeg.[nb]
                                            if effDeg >= budget || workPre.[nb] >= 0 then
                                                highDeg <- highDeg + 1
                                    nb <- nb + 1
                                if highDeg < budget then
                                    // Merge v into u
                                    parent.[v] <- u
                                    if workPre.[u] < 0 && workPre.[v] >= 0 then workPre.[u] <- workPre.[v]
                                    workCost.[u] <- workCost.[u] + workCost.[v]
                                    nb <- 0
                                    while nb < mCount do
                                        if parent.[nb] = nb && nb <> u && nb <> v && DenseBitset.contains workAdj.[v] nb then
                                            DenseBitset.remove workAdj.[nb] v
                                            if DenseBitset.contains workAdj.[u] nb then
                                                workDeg.[nb] <- workDeg.[nb] - 1
                                            else
                                                DenseBitset.add workAdj.[u] nb
                                                DenseBitset.add workAdj.[nb] u
                                                workDeg.[u] <- workDeg.[u] + 1
                                        nb <- nb + 1
                        mi <- mi + 1

                    // Simplify / Potential-Spill phase over coalesced representatives
                    let removed = Array.zeroCreate<byte> mCount
                    let curDeg = Array.copy workDeg
                    let orderStack = Array.zeroCreate<int> mCount
                    let mutable stackTop = 0
                    let mutable remaining = 0
                    let repAlloc = Array.zeroCreate<Allocation> mCount
                    let repHasAlloc = Array.zeroCreate<byte> mCount
                    let repIsRemat = Array.zeroCreate<byte> mCount

                    a <- 0
                    while a < mCount do
                        if parent.[a] <> a then
                            removed.[a] <- 1uy
                        elif workPre.[a] >= 0 then
                            repAlloc.[a] <- Reg (PhysReg.ofIndex workPre.[a])
                            repHasAlloc.[a] <- 1uy
                            removed.[a] <- 1uy
                        else
                            remaining <- remaining + 1
                        a <- a + 1

                    while remaining > 0 do
                        let mutable picked = -1
                        let mutable k = 0
                        while picked < 0 && k < mCount do
                            if removed.[k] = 0uy && curDeg.[k] < budget then
                                picked <- k
                            k <- k + 1
                        if picked < 0 then
                            let mutable bestIdx = -1
                            let mutable bestCost = 0L
                            let mutable bestDeg = 1L
                            k <- 0
                            while k < mCount do
                                if removed.[k] = 0uy then
                                    let ck = workCost.[k]
                                    let dk = int64 (if curDeg.[k] < 1 then 1 else curDeg.[k])
                                    if bestIdx < 0 then
                                        bestIdx <- k
                                        bestCost <- ck
                                        bestDeg <- dk
                                    else
                                        let lhs = ck * bestDeg
                                        let rhs = bestCost * dk
                                        if lhs < rhs || (lhs = rhs && dk > bestDeg) then
                                            bestIdx <- k
                                            bestCost <- ck
                                            bestDeg <- dk
                                k <- k + 1
                            picked <- bestIdx

                        removed.[picked] <- 1uy
                        orderStack.[stackTop] <- picked
                        stackTop <- stackTop + 1
                        remaining <- remaining - 1
                        let nbSet = workAdj.[picked]
                        k <- 0
                        while k < mCount do
                            if removed.[k] = 0uy && DenseBitset.contains nbSet k then
                                curDeg.[k] <- curDeg.[k] - 1
                            k <- k + 1

                    // Build coalesced group member lists for biased scoring
                    let grpCount = Array.zeroCreate<int> mCount
                    a <- 0
                    while a < mCount do
                        let r = findRoot a
                        grpCount.[r] <- grpCount.[r] + 1
                        a <- a + 1
                    let grpOff = Array.zeroCreate<int> (mCount + 1)
                    a <- 0
                    while a < mCount do
                        grpOff.[a + 1] <- grpOff.[a] + grpCount.[a]
                        a <- a + 1
                    let grpMembers = Array.zeroCreate<int> mCount
                    let grpCur = Array.copy grpOff
                    a <- 0
                    while a < mCount do
                        let r = findRoot a
                        let idx = grpCur.[r]
                        grpCur.[r] <- idx + 1
                        grpMembers.[idx] <- a
                        a <- a + 1

                    // Select phase with weighted biased coloring + rematerialization
                    let mutable tierSpillCount = 0
                    let mutable tierSpillCost = 0L
                    let tierUsed = DenseBitset.createForPhysRegs physCap
                    a <- 0
                    while a < mCount do
                        if parent.[a] = a && repHasAlloc.[a] <> 0uy then
                            match repAlloc.[a] with
                            | Reg pr -> DenseBitset.add tierUsed pr
                            | Spill _ -> ()
                        a <- a + 1

                    let mutable s = stackTop - 1
                    while s >= 0 do
                        let u = orderStack.[s]
                        DenseBitset.clear forbiddenRegs
                        DenseBitset.clear forbiddenSpills
                        let nbSet = workAdj.[u]
                        let mutable k = 0
                        while k < mCount do
                            if parent.[k] = k && repHasAlloc.[k] <> 0uy && DenseBitset.contains nbSet k then
                                match repAlloc.[k] with
                                | Reg pr -> DenseBitset.add forbiddenRegs pr
                                | Spill sp when repIsRemat.[k] = 0uy -> DenseBitset.add forbiddenSpills sp
                                | Spill _ -> ()
                            k <- k + 1

                        // Score every candidate register in this tier from RegHints and already-colored MoveHint peers
                        let mutable rIdx = 0
                        while rIdx < budget do
                            regScore.[PhysReg.index allRegs.[rIdx]] <- 0L
                            rIdx <- rIdx + 1

                        let gStart = grpOff.[u]
                        let gEnd = grpOff.[u + 1]
                        let mutable gi = gStart
                        while gi < gEnd do
                            let m = grpMembers.[gi]
                            let mutable rhi = rhOff.[m]
                            let rhiEnd = rhOff.[m + 1]
                            while rhi < rhiEnd do
                                let pr = rhReg.[rhi]
                                if pr >= 0 && pr < physCap then
                                    regScore.[pr] <- regScore.[pr] + rhWt.[rhi]
                                rhi <- rhi + 1
                            let mutable mhi = mhOff.[m]
                            let mhiEnd = mhOff.[m + 1]
                            while mhi < mhiEnd do
                                let peerRep = findRoot mhPeer.[mhi]
                                if peerRep <> u && repHasAlloc.[peerRep] <> 0uy then
                                    match repAlloc.[peerRep] with
                                    | Reg pr ->
                                        let pi = PhysReg.index pr
                                        if pi >= 0 && pi < physCap then
                                            regScore.[pi] <- regScore.[pi] + mhPeerWt.[mhi]
                                    | Spill _ -> ()
                                mhi <- mhi + 1
                            gi <- gi + 1

                        let mutable chosenReg = PhysReg.invalid
                        let mutable chosenScore = -1L
                        rIdx <- 0
                        while rIdx < budget do
                            let cand = allRegs.[rIdx]
                            if not (DenseBitset.contains forbiddenRegs cand) then
                                let sc = regScore.[PhysReg.index cand]
                                if not (PhysReg.isValid chosenReg) || sc > chosenScore then
                                    chosenReg <- cand
                                    chosenScore <- sc
                            rIdx <- rIdx + 1

                        if PhysReg.isValid chosenReg then
                            repAlloc.[u] <- Reg chosenReg
                            repHasAlloc.[u] <- 1uy
                            DenseBitset.add tierUsed chosenReg
                        elif workRemat.[u] <> 0uy then
                            // Rematerialize: zero stack spill slot consumed!
                            repAlloc.[u] <- Spill SpillSlot.invalid
                            repHasAlloc.[u] <- 1uy
                            repIsRemat.[u] <- 1uy
                            tierSpillCost <- tierSpillCost + workCost.[u]
                        else
                            let mutable slot = 0
                            while DenseBitset.contains forbiddenSpills (SpillSlot.ofIndex slot) do
                                slot <- slot + 1
                            if slot + 1 > tierSpillCount then tierSpillCount <- slot + 1
                            tierSpillCost <- tierSpillCost + workCost.[u]
                            repAlloc.[u] <- Spill (SpillSlot.ofIndex slot)
                            repHasAlloc.[u] <- 1uy
                        s <- s - 1

                    let tierAllocs = Array.zeroCreate<Allocation> mCount
                    let tierRemat = Array.zeroCreate<byte> mCount
                    a <- 0
                    while a < mCount do
                        let r = findRoot a
                        tierAllocs.[a] <- repAlloc.[r]
                        tierRemat.[a] <- repIsRemat.[r]
                        a <- a + 1

                    let tierPeak = DenseBitset.count tierUsed
                    bestTier <- budget
                    bestSpillCount <- tierSpillCount
                    bestSpillCost <- tierSpillCost
                    bestPeakRegs <- tierPeak
                    bestAllocs <- tierAllocs
                    bestRemat <- tierRemat

                    if tierSpillCost <= spillThreshold || ti = tiers.Length - 1 then
                        accepted <- true
                    ti <- ti + 1

                // Commit winning tier allocations into global map
                let spillBase = totalSpillCount
                a <- 0
                while a < mCount do
                    let vr = VRegId.ofIndex members.[a]
                    if bestRemat.[a] <> 0uy then
                        DenseBitset.add rematerialized vr
                    else
                        match bestAllocs.[a] with
                        | Reg pr ->
                            DenseMap.set allocs vr (Reg pr)
                            DenseBitset.add usedRegs pr
                        | Spill sp ->
                            DenseMap.set allocs vr (Spill (SpillSlot.ofIndex (spillBase + SpillSlot.index sp)))
                    a <- a + 1

                spillCountByClass.[cls] <- bestSpillCount
                peakRegsByClass.[cls] <- bestPeakRegs
                selectedTierByClass.[cls] <- bestTier
                totalSpillCount <- totalSpillCount + bestSpillCount
                totalSpillCost <- totalSpillCost + bestSpillCost
            else
                selectedTierByClass.[cls] <- if tiers.Length > 0 then tiers.[0] else 0

            cls <- cls + 1

        // Count satisfied MoveHints & RegHints
        let mutable totalHints = 0
        let mutable coalescedMoves = 0
        mi <- 0
        while mi < moveHints.Length do
            let h = moveHints.[mi]
            match DenseMap.tryGet allocs h.Src, DenseMap.tryGet allocs h.Dst with
            | ValueSome aSrc, ValueSome aDst ->
                totalHints <- totalHints + 1
                match aSrc, aDst with
                | Reg r1, Reg r2 when PhysReg.index r1 = PhysReg.index r2 ->
                    coalescedMoves <- coalescedMoves + 1
                | _ -> ()
            | _ -> ()
            mi <- mi + 1
        hi <- 0
        while hi < regHints.Length do
            let h = regHints.[hi]
            match DenseMap.tryGet allocs h.VReg with
            | ValueSome aVr ->
                totalHints <- totalHints + 1
                match aVr with
                | Reg r1 when PhysReg.index r1 = PhysReg.index h.Preferred ->
                    coalescedMoves <- coalescedMoves + 1
                | _ -> ()
            | ValueNone -> ()
            hi <- hi + 1

        { Allocations = allocs
          Rematerialized = rematerialized
          CoalescedMoves = coalescedMoves
          TotalHints = totalHints
          SpillCount = totalSpillCount
          SpillCountByClass = spillCountByClass
          PeakRegsByClass = peakRegsByClass
          SelectedTierByClass = selectedTierByClass
          TotalSpillCost = totalSpillCost
          UsedRegs = usedRegs
          Pressure = pressure }

    /// Multi-class, occupancy-aware, loop-depth-weighted Chaitin-Briggs graph coloring with:
    ///   1. Conservative Briggs move coalescing on non-interfering `MoveHint` pairs (Copy / Phi).
    ///   2. Weighted biased coloring from `MoveHint`s and fixed `RegHint`s (call-arg / return targets).
    ///   3. Constant & frame-address rematerialization (`RematSpec`): lowers spill priority of cheap
    ///      rematerializable values and marks uncolored ones in `Rematerialized` with zero spill slots.
    let colorCoalescing
        (vregCount: int)
        (ranges: DenseMap<VRegId, LiveRange>)
        (classConfigs: RegClassConfig[])
        (spillCosts: DenseMap<VRegId, int64>)
        (precolored: DenseMap<VRegId, PhysReg>)
        (moveHints: MoveHint[])
        (regHints: RegHint[])
        (rematSpecs: DenseMap<VRegId, RematSpec>) : CoalescedAllocResult =
        colorCoalescingImpl vregCount ranges null classConfigs spillCosts precolored moveHints regHints rematSpecs

    /// Exact multi-interval variant of `colorCoalescing`: uses per-VReg sorted disjoint inclusive
    /// interval lists (`multiIntervals.[v]`) for interference testing so holes between blocks or
    /// unordered program-point IDs never introduce false interference edges.
    let colorCoalescingMultiInterval
        (vregCount: int)
        (ranges: DenseMap<VRegId, LiveRange>)
        (multiIntervals: struct (int * int)[][])
        (classConfigs: RegClassConfig[])
        (spillCosts: DenseMap<VRegId, int64>)
        (precolored: DenseMap<VRegId, PhysReg>)
        (moveHints: MoveHint[])
        (regHints: RegHint[])
        (rematSpecs: DenseMap<VRegId, RematSpec>) : CoalescedAllocResult =
        colorCoalescingImpl vregCount ranges multiIntervals classConfigs spillCosts precolored moveHints regHints rematSpecs

    /// Plan loop-boundary / call-boundary live-range splits:
    /// finds VRegs whose live range spans BOTH a hot inner-loop interval (`hotIntervals`)
    /// AND at least one cold call point (`coldCallPoints`) outside that hot interval,
    /// returning split descriptors so the hot segment can stay pinned in a caller-saved register
    /// while cold call crossings are split out.
    let planLiveRangeSplits
        (vregCount: int)
        (ranges: DenseMap<VRegId, LiveRange>)
        (hotIntervals: struct (int * int)[])
        (coldCallPoints: int[]) : LiveRangeSplit[] =
        if hotIntervals.Length = 0 || coldCallPoints.Length = 0 then [||]
        else
            let buf = Array.zeroCreate<LiveRangeSplit> vregCount
            let mutable count = 0
            let mutable vi = 0
            while vi < vregCount do
                let vr = VRegId.ofIndex vi
                match DenseMap.tryGet ranges vr with
                | ValueSome lr ->
                    let sPos = InstrId.index lr.Start
                    let ePos = InstrId.index lr.End
                    // Find best hot interval overlapped by [sPos, ePos] that has NO cold call inside it
                    let mutable bestHotIdx = -1
                    let mutable bestSpan = -1
                    let mutable hi = 0
                    while hi < hotIntervals.Length do
                        let struct (hS, hE) = hotIntervals.[hi]
                        let oS = if sPos > hS then sPos else hS
                        let oE = if ePos < hE then ePos else hE
                        if oS < oE then
                            let mutable callInside = false
                            let mutable ci = 0
                            while not callInside && ci < coldCallPoints.Length do
                                let cp = coldCallPoints.[ci]
                                if cp >= oS && cp <= oE then callInside <- true
                                ci <- ci + 1
                            if not callInside && (oE - oS) > bestSpan then
                                bestSpan <- oE - oS
                                bestHotIdx <- hi
                        hi <- hi + 1
                    if bestHotIdx >= 0 then
                        let struct (hS, hE) = hotIntervals.[bestHotIdx]
                        let oS = if sPos > hS then sPos else hS
                        let oE = if ePos < hE then ePos else hE
                        let mutable hasColdCallBefore = false
                        let mutable hasColdCallAfter = false
                        let mutable ci = 0
                        while ci < coldCallPoints.Length do
                            let cp = coldCallPoints.[ci]
                            if cp >= sPos && cp < oS then hasColdCallBefore <- true
                            elif cp > oE && cp <= ePos then hasColdCallAfter <- true
                            ci <- ci + 1
                        if hasColdCallBefore || hasColdCallAfter then
                            let hotRange : LiveRange =
                                { VReg = vr; Start = InstrId.ofIndex oS; End = InstrId.ofIndex oE; RegClass = lr.RegClass }
                            let coldBefore =
                                if hasColdCallBefore && sPos < oS then
                                    ValueSome { VReg = vr; Start = InstrId.ofIndex sPos; End = InstrId.ofIndex oS; RegClass = lr.RegClass }
                                else ValueNone
                            let coldAfter =
                                if hasColdCallAfter && oE < ePos then
                                    ValueSome { VReg = vr; Start = InstrId.ofIndex oE; End = InstrId.ofIndex ePos; RegClass = lr.RegClass }
                                else ValueNone
                            buf.[count] <-
                                { OriginalVReg = vr
                                  HotRange = hotRange
                                  ColdBefore = coldBefore
                                  ColdAfter = coldAfter
                                  SplitPointBefore = if hasColdCallBefore then oS else -1
                                  SplitPointAfter = if hasColdCallAfter then oE else -1 }
                            count <- count + 1
                | ValueNone -> ()
                vi <- vi + 1
            if count = 0 then [||]
            else
                let out = Array.zeroCreate<LiveRangeSplit> count
                let mutable i = 0
                while i < count do
                    out.[i] <- buf.[i]
                    i <- i + 1
                out

// =============================================================================
// 9. Rbt.Compiler.Core.ConstTime — Taint Verifier, Branchless CT, Scrubbing
// =============================================================================

[<Struct>]
type SecLevel =
    | Public
    | Secret

[<Struct>]
type CtPrimitiveKind =
    | SelectCt
    | SwapCt
    | EqCt

type CtInstr =
    | CtPure of id: InstrId * dst: VRegId * srcs: VRegId[]
    | CtBranch of id: InstrId * cond: VRegId
    | CtMem of id: InstrId * addrRegs: VRegId[] * loadDst: VRegId voption * loadSec: SecLevel * storeVal: VRegId voption
    | CtVarLatency of id: InstrId * opTag: int * dst: VRegId * srcs: VRegId[] * sensitiveArgs: VRegId[]
    | CtSelect of id: InstrId * dst: VRegId * cond: VRegId * ifTrue: VRegId * ifFalse: VRegId
    | CtSwap of id: InstrId * a: VRegId * b: VRegId * cond: VRegId
    | CtEq of id: InstrId * dst: VRegId * a: VRegId * b: VRegId
    | CtDeclassify of id: InstrId * dst: VRegId * src: VRegId
    | CtPublicOut of id: InstrId * src: VRegId

[<Struct>]
type CtViolationKind =
    | SecretBranch
    | SecretMemAddress
    | SecretVarLatency
    | SecretLeakWithoutDeclassify
    | CtPrimitiveLoweredToBranch

[<Struct>]
type CtViolation =
    { Instr: InstrId
      Kind: CtViolationKind
      OffendingVReg: VRegId }

type CtVerifyResult =
    | CtOk of levels: DenseMap<VRegId, SecLevel>
    | CtRejected of violations: CtViolation[]

type ScrubPlan =
    { SecretRegs: PhysReg[]
      SecretSpillSlots: SpillSlot[] }

module ConstTime =
    let inline private joinSec (a: SecLevel) (b: SecLevel) : SecLevel =
        match a, b with
        | Secret, _ -> Secret
        | _, Secret -> Secret
        | Public, Public -> Public

    let private isSecret (levels: DenseMap<VRegId, SecLevel>) (v: VRegId) : bool =
        match DenseMap.getOr levels v Public with
        | Secret -> true
        | Public -> false

    let private joinArray (levels: DenseMap<VRegId, SecLevel>) (vs: VRegId[]) : SecLevel =
        let mutable s = Public
        let mutable i = 0
        while i < vs.Length do
            if isSecret levels vs.[i] then s <- Secret
            i <- i + 1
        s

    /// Statically propagate Secret taint to a fixed point and reject compile-time any
    /// secret branch, secret memory address/index, secret variable-latency op (div/shift),
    /// or secret->public flow without explicit CtDeclassify.
    let verify
        (vregCount: int)
        (initialLevels: DenseMap<VRegId, SecLevel>)
        (instrs: CtInstr[]) : CtVerifyResult =
        let levels = DenseMap.createForVRegs vregCount
        let mutable vi = 0
        while vi < vregCount do
            let vr = VRegId.ofIndex vi
            DenseMap.set levels vr (DenseMap.getOr initialLevels vr Public)
            vi <- vi + 1

        let mutable changed = true
        let mutable iters = 0
        let maxIters = vregCount + 2
        let updateLevel (vr: VRegId) (lvl: SecLevel) =
            if VRegId.isValid vr then
                let cur = DenseMap.getOr levels vr Public
                if cur <> lvl then
                    DenseMap.set levels vr lvl
                    changed <- true

        while changed && iters < maxIters do
            changed <- false
            let mutable i = 0
            while i < instrs.Length do
                match instrs.[i] with
                | CtPure(_, dst, srcs) ->
                    let joined = joinArray levels srcs
                    updateLevel dst (joinSec (DenseMap.getOr levels dst Public) joined)
                | CtMem(_, _, ValueSome dst, loadSec, _) ->
                    updateLevel dst (joinSec (DenseMap.getOr levels dst Public) loadSec)
                | CtMem(_, _, ValueNone, _, _) -> ()
                | CtVarLatency(_, _, dst, srcs, _) ->
                    let joined = joinArray levels srcs
                    updateLevel dst (joinSec (DenseMap.getOr levels dst Public) joined)
                | CtSelect(_, dst, c, t, f) ->
                    let s = joinSec (DenseMap.getOr levels c Public) (joinSec (DenseMap.getOr levels t Public) (DenseMap.getOr levels f Public))
                    updateLevel dst (joinSec (DenseMap.getOr levels dst Public) s)
                | CtSwap(_, a, b, c) ->
                    let s = joinSec (DenseMap.getOr levels c Public) (joinSec (DenseMap.getOr levels a Public) (DenseMap.getOr levels b Public))
                    updateLevel a s
                    updateLevel b s
                | CtEq(_, dst, a, b) ->
                    let s = joinSec (DenseMap.getOr levels a Public) (DenseMap.getOr levels b Public)
                    updateLevel dst (joinSec (DenseMap.getOr levels dst Public) s)
                | CtDeclassify(_, dst, _) ->
                    if not (DenseMap.contains levels dst) then
                        DenseMap.set levels dst Public
                | CtBranch _
                | CtPublicOut _ -> ()
                i <- i + 1
            iters <- iters + 1

        let vioBuf = Array.zeroCreate<CtViolation> (instrs.Length * 4 + 4)
        let mutable vioCount = 0
        let addVio (id: InstrId) (kind: CtViolationKind) (vr: VRegId) =
            if vioCount < vioBuf.Length then
                vioBuf.[vioCount] <- { Instr = id; Kind = kind; OffendingVReg = vr }
                vioCount <- vioCount + 1

        let mutable i = 0
        while i < instrs.Length do
            match instrs.[i] with
            | CtBranch(id, cond) ->
                if isSecret levels cond then addVio id SecretBranch cond
            | CtMem(id, addrs, _, _, _) ->
                let mutable j = 0
                while j < addrs.Length do
                    if isSecret levels addrs.[j] then addVio id SecretMemAddress addrs.[j]
                    j <- j + 1
            | CtVarLatency(id, _, _, _, sens) ->
                let mutable j = 0
                while j < sens.Length do
                    if isSecret levels sens.[j] then addVio id SecretVarLatency sens.[j]
                    j <- j + 1
            | CtPublicOut(id, src) ->
                if isSecret levels src then addVio id SecretLeakWithoutDeclassify src
            | CtPure _
            | CtSelect _
            | CtSwap _
            | CtEq _
            | CtDeclassify _ -> ()
            i <- i + 1

        if vioCount = 0 then CtOk levels
        else
            let out = Array.zeroCreate<CtViolation> vioCount
            let mutable k = 0
            while k < vioCount do
                out.[k] <- vioBuf.[k]
                k <- k + 1
            CtRejected out

    /// Verify that lowered code for non-rewritable CT primitives (SelectCt/SwapCt/EqCt)
    /// emitted ZERO branch instructions.
    let verifyNoBranchLowering (instr: InstrId) (emittedBranchCount: int) : CtViolation voption =
        if emittedBranchCount > 0 then
            ValueSome { Instr = instr; Kind = CtPrimitiveLoweredToBranch; OffendingVReg = VRegId.invalid }
        else
            ValueNone

    /// Compute exact secret register + stack-slot scrub plan for epilogue zeroing before `ret`.
    let computeScrubPlan
        (vregCount: int)
        (levels: DenseMap<VRegId, SecLevel>)
        (allocs: DenseMap<VRegId, Allocation>)
        (scrubbableRegs: DenseBitset<PhysReg>)
        (publicRetReg: PhysReg voption) : ScrubPlan =
        let regCap = DenseBitset.capacity scrubbableRegs
        let secRegSet = DenseBitset.createForPhysRegs (if regCap < 64 then 64 else regCap)
        let secSpillSet = DenseBitset.createForSpillSlots (if vregCount < 64 then 64 else vregCount)

        let mutable vi = 0
        while vi < vregCount do
            let vr = VRegId.ofIndex vi
            if isSecret levels vr then
                match DenseMap.tryGet allocs vr with
                | ValueSome (Reg pr) ->
                    let skip =
                        match publicRetReg with
                        | ValueSome rr -> PhysReg.index rr = PhysReg.index pr
                        | ValueNone -> false
                    if not skip && DenseBitset.contains scrubbableRegs pr then
                        DenseBitset.add secRegSet pr
                | ValueSome (Spill sp) ->
                    DenseBitset.add secSpillSet sp
                | ValueNone -> ()
            vi <- vi + 1

        { SecretRegs = DenseBitset.toKeyArray PhysReg.ofIndex secRegSet
          SecretSpillSlots = DenseBitset.toKeyArray SpillSlot.ofIndex secSpillSet }
