namespace Rbt.Compiler.Core

// =============================================================================
// Rbt.Compiler.Core.Gvn — Dominator-Tree Global Value Numbering (GVN / CSE)
// =============================================================================
// Walks the dominator tree (via Rbt.Compiler.Core.Dominators) in iterative
// preorder with a freestanding O(1)-undo scoped hash-consing table.
// Normalizes commutative ops (a + b == b + a, FMA(a,b,c) == FMA(b,a,c),
// symmetric comparisons), eliminates redundant expressions across blocks &
// loops, deduplicates identical/trivial phis, and preserves side-effect &
// memory-ordering operations cleanly.
// =============================================================================

type GvnConfig =
    { CseConstants: bool
      CsePhis: bool
      /// Optional intra-block CSE of identical ReadMemory ops between WriteMemory/Barrier fences.
      /// Default false (strictly preserves all memory accesses).
      CseBlockReadsBetweenWrites: bool }

module Gvn =
    let defaultConfig : GvnConfig =
        { CseConstants = true
          CsePhis = true
          CseBlockReadsBetweenWrites = false }

    [<Struct>]
    type private ExprKey<'CustomOp> =
        { OpTag: int
          ConstKind: byte      // 0 = none, 1 = int, 2 = bool, 3 = float
          ConstInt: int64
          ConstFloat: float
          Arg0: int
          Arg1: int
          Arg2: int
          ExtraArgs: int[]
          CustomOp: 'CustomOp voption
          MemEpoch: int
          RegClass: int }

    let private emptyInts : int[] = [||]
    let private emptyBlocks : BlockId[] = [||]

    let private canonicalOpTag (traits: OpTraits<'CustomOp>) (op: CoreOp<'CustomOp>) : int =
        match op with
        | Const _ -> 1
        | Copy -> 2
        | Add -> 3
        | Sub -> 4
        | Mul -> 5
        | SDiv -> 6
        | SRem -> 7
        | UDiv -> 8
        | URem -> 9
        | FAdd -> 10
        | FSub -> 11
        | FMul -> 12
        | FDiv -> 13
        | FNeg -> 14
        | Fma -> 15
        | Neg -> 16
        | BitNot -> 17
        | And -> 18
        | Or -> 19
        | Xor -> 20
        | Shl -> 21
        | LShr -> 22
        | AShr -> 23
        | CmpEq -> 24
        | CmpNe -> 25
        | CmpLt -> 26
        | CmpLe -> 27
        | CmpGt -> 28
        | CmpGe -> 29
        | FCmpEq -> 30
        | FCmpNe -> 31
        | FCmpLt -> 32
        | FCmpLe -> 33
        | FCmpGt -> 34
        | FCmpGe -> 35
        | Select -> 36
        | Load -> 37
        | Store -> 38
        | Fence -> 39
        | Min -> 40
        | Max -> 41
        | FMin -> 42
        | FMax -> 43
        | FClamp -> 44
        | UCmpLt -> 45
        | UCmpLe -> 46
        | UCmpGt -> 47
        | UCmpGe -> 48
        | Trunc bits -> 2000 + bits
        | SExt bits -> 2500 + bits
        | ZExt bits -> 2750 + bits
        | Cast tag -> 3000 + tag
        | BitCast tag -> 4000 + tag
        | IntBin(w, bop) -> 5000 + IntWidth.tag w * 64 + IntWidth.binOpTag bop
        | IntUn(w, uop) -> 6000 + IntWidth.tag w * 16 + IntWidth.unOpTag uop
        | Call tag -> 1000 + tag
        | Custom c -> 100000 + traits.OpTag c

    let private makeExprKey
        (traits: OpTraits<'CustomOp>)
        (op: CoreOp<'CustomOp>)
        (args: VRegId[])
        (memEpoch: int)
        (regClass: int) : ExprKey<'CustomOp> =
        // Canonicalize relational mirrors and commutative operand order
        let effOp, a0, a1, a2, extra =
            if args.Length = 0 then
                op, -1, -1, -1, emptyInts
            elif args.Length = 1 then
                op, VRegId.index args.[0], -1, -1, emptyInts
            elif args.Length = 2 then
                let x = VRegId.index args.[0]
                let y = VRegId.index args.[1]
                match op with
                | CmpGt -> CmpLt, y, x, -1, emptyInts
                | CmpGe -> CmpLe, y, x, -1, emptyInts
                | UCmpGt -> UCmpLt, y, x, -1, emptyInts
                | UCmpGe -> UCmpLe, y, x, -1, emptyInts
                | FCmpGt -> FCmpLt, y, x, -1, emptyInts
                | FCmpGe -> FCmpLe, y, x, -1, emptyInts
                | IntBin(w, IntBinOp.CmpGt) -> IntBin(w, IntBinOp.CmpLt), y, x, -1, emptyInts
                | IntBin(w, IntBinOp.CmpGe) -> IntBin(w, IntBinOp.CmpLe), y, x, -1, emptyInts
                | IntBin(w, IntBinOp.UCmpGt) -> IntBin(w, IntBinOp.UCmpLt), y, x, -1, emptyInts
                | IntBin(w, IntBinOp.UCmpGe) -> IntBin(w, IntBinOp.UCmpLe), y, x, -1, emptyInts
                | _ when SsaGraph.isCommutative traits op && x > y ->
                    op, y, x, -1, emptyInts
                | _ ->
                    op, x, y, -1, emptyInts
            elif args.Length = 3 then
                let x = VRegId.index args.[0]
                let y = VRegId.index args.[1]
                let z = VRegId.index args.[2]
                match op with
                | Fma when x > y -> op, y, x, z, emptyInts
                | _ -> op, x, y, z, emptyInts
            else
                let ex = Array.zeroCreate<int> (args.Length - 3)
                let mutable i = 3
                while i < args.Length do
                    ex.[i - 3] <- VRegId.index args.[i]
                    i <- i + 1
                op, VRegId.index args.[0], VRegId.index args.[1], VRegId.index args.[2], ex

        let cKind, cInt, cFlt =
            match effOp with
            | Const (ConstVal.CInt v) -> 1uy, v, 0.0
            | Const (ConstVal.CBool b) -> 2uy, (if b then 1L else 0L), 0.0
            | Const (ConstVal.CFloat f) -> 3uy, 0L, f
            | _ -> 0uy, 0L, 0.0

        let customOpt =
            match effOp with
            | Custom c -> ValueSome c
            | _ -> ValueNone

        { OpTag = canonicalOpTag traits effOp
          ConstKind = cKind
          ConstInt = cInt
          ConstFloat = cFlt
          Arg0 = a0
          Arg1 = a1
          Arg2 = a2
          ExtraArgs = extra
          CustomOp = customOpt
          MemEpoch = memEpoch
          RegClass = regClass }

    let private hashKey (k: ExprKey<'CustomOp>) : uint64 =
        let mutable h = 14695981039346656037UL
        let inline mix (v: uint64) = h <- (h ^^^ v) * 1099511628211UL
        mix (uint64 k.OpTag)
        mix (uint64 k.ConstKind)
        mix (uint64 k.ConstInt)
        if k.ConstKind = 3uy then
            mix (SsaGraph.floatBits k.ConstFloat)
        mix (uint64 k.Arg0)
        mix (uint64 k.Arg1)
        mix (uint64 k.Arg2)
        mix (uint64 k.MemEpoch)
        mix (uint64 k.RegClass)
        let mutable i = 0
        while i < k.ExtraArgs.Length do
            mix (uint64 k.ExtraArgs.[i])
            i <- i + 1
        h

    let private keyEquals (traits: OpTraits<'CustomOp>) (a: ExprKey<'CustomOp>) (b: ExprKey<'CustomOp>) : bool =
        if a.OpTag <> b.OpTag || a.ConstKind <> b.ConstKind || a.ConstInt <> b.ConstInt
           || a.Arg0 <> b.Arg0 || a.Arg1 <> b.Arg1 || a.Arg2 <> b.Arg2
           || a.MemEpoch <> b.MemEpoch || a.RegClass <> b.RegClass || a.ExtraArgs.Length <> b.ExtraArgs.Length then
            false
        else
            let floatOk =
                if a.ConstKind = 3uy then
                    SsaGraph.constEquals (ConstVal.CFloat a.ConstFloat) (ConstVal.CFloat b.ConstFloat)
                else true
            if not floatOk then false
            else
                let customOk =
                    match a.CustomOp, b.CustomOp with
                    | ValueNone, ValueNone -> true
                    | ValueSome ca, ValueSome cb -> traits.CustomEquals ca cb
                    | _ -> false
                if not customOk then false
                else
                    let mutable eq = true
                    let mutable i = 0
                    while eq && i < a.ExtraArgs.Length do
                        if a.ExtraArgs.[i] <> b.ExtraArgs.[i] then eq <- false
                        i <- i + 1
                    eq

    let private nextPow2 (x: int) : int =
        let mutable p = 16
        while p < x do
            p <- p <<< 1
        p

    /// Run Dominator-Tree Global Value Numbering (GVN / CSE).
    let runWithConfig (traits: OpTraits<'CustomOp>) (config: GvnConfig) (fn: SsaFunc<'CustomOp>) : SsaFunc<'CustomOp> =
        let cfg = SsaGraph.toCfgView fn
        let dom = Dominators.compute cfg
        let n = fn.BlockCount
        if dom.RpoOrder.Length = 0 then fn
        else
            // Count total instructions to size the scoped hash table once (zero resizing)
            let mutable totalInstrs = 0
            let mutable oi = 0
            while oi < dom.RpoOrder.Length do
                match DenseMap.tryGet fn.Blocks dom.RpoOrder.[oi] with
                | ValueSome blk -> totalInstrs <- totalInstrs + blk.Instrs.Length
                | ValueNone -> ()
                oi <- oi + 1

            let maxEntries = totalInstrs + 16
            let bucketCount = nextPow2 (maxEntries * 2)
            let bucketMask = bucketCount - 1
            let bucketHead = Array.create bucketCount -1
            let entryKey = Array.zeroCreate<ExprKey<'CustomOp>> maxEntries
            let entryVal = Array.create maxEntries VRegId.invalid
            let entryBucket = Array.zeroCreate<int> maxEntries
            let entryNext = Array.create maxEntries -1
            let mutable entryCount = 0

            let lookup (key: ExprKey<'CustomOp>) : VRegId voption =
                let h = int (hashKey key) &&& bucketMask
                let mutable idx = bucketHead.[h]
                let mutable found = ValueNone
                while idx >= 0 && (match found with ValueNone -> true | ValueSome _ -> false) do
                    if keyEquals traits entryKey.[idx] key then
                        found <- ValueSome entryVal.[idx]
                    else
                        idx <- entryNext.[idx]
                found

            let insert (key: ExprKey<'CustomOp>) (vreg: VRegId) : unit =
                if entryCount < maxEntries then
                    let h = int (hashKey key) &&& bucketMask
                    let idx = entryCount
                    entryCount <- entryCount + 1
                    entryKey.[idx] <- key
                    entryVal.[idx] <- vreg
                    entryBucket.[idx] <- h
                    entryNext.[idx] <- bucketHead.[h]
                    bucketHead.[h] <- idx

            let undoTo (mark: int) : unit =
                while entryCount > mark do
                    entryCount <- entryCount - 1
                    let h = entryBucket.[entryCount]
                    bucketHead.[h] <- entryNext.[entryCount]

            let leader = DenseMap.createForVRegs fn.VRegCount
            let outBlocks = DenseMap.createForBlocks n

            let resolve (v: VRegId) : VRegId = SsaGraph.resolveAlias leader v

            let mutable globalMemEpoch = 1

            let processBlock (bid: BlockId) : unit =
                match DenseMap.tryGet fn.Blocks bid with
                | ValueNone -> ()
                | ValueSome blk ->
                    // 1. Simplify trivial & duplicate phis in this block
                    let keptPhis = Array.zeroCreate<SsaPhi> blk.Phis.Length
                    let mutable keptPhiCount = 0
                    let mutable pi = 0
                    while pi < blk.Phis.Length do
                        let phi = blk.Phis.[pi]
                        let resolvedInc = Array.zeroCreate<PhiIncoming> phi.Incoming.Length
                        let mutable sameVal = VRegId.invalid
                        let mutable allSame = true
                        let mutable k = 0
                        while k < phi.Incoming.Length do
                            let inc = phi.Incoming.[k]
                            let rv = resolve inc.Value
                            resolvedInc.[k] <- { Pred = inc.Pred; Value = rv }
                            if VRegId.index rv <> VRegId.index phi.Result then
                                if not (VRegId.isValid sameVal) then
                                    sameVal <- rv
                                elif VRegId.index sameVal <> VRegId.index rv then
                                    allSame <- false
                            k <- k + 1

                        if allSame && VRegId.isValid sameVal && VRegId.isValid phi.Result then
                            DenseMap.set leader phi.Result sameVal
                        else
                            // Check duplicate phi in same block (identical resolved incoming pairs)
                            let mutable dupOf = VRegId.invalid
                            if config.CsePhis && VRegId.isValid phi.Result then
                                let mutable prev = 0
                                while not (VRegId.isValid dupOf) && prev < keptPhiCount do
                                    let other = keptPhis.[prev]
                                    if other.Incoming.Length = resolvedInc.Length then
                                        let mutable eq = true
                                        let mutable m = 0
                                        while eq && m < resolvedInc.Length do
                                            // Match each (Pred, Value) regardless of order
                                            let pTarget = BlockId.index resolvedInc.[m].Pred
                                            let vTarget = VRegId.index resolvedInc.[m].Value
                                            let mutable matched = false
                                            let mutable q = 0
                                            while not matched && q < other.Incoming.Length do
                                                if BlockId.index other.Incoming.[q].Pred = pTarget
                                                   && VRegId.index other.Incoming.[q].Value = vTarget then
                                                    matched <- true
                                                q <- q + 1
                                            if not matched then eq <- false
                                            m <- m + 1
                                        if eq then dupOf <- other.Result
                                    prev <- prev + 1
                            if VRegId.isValid dupOf then
                                DenseMap.set leader phi.Result dupOf
                            else
                                keptPhis.[keptPhiCount] <- { phi with Incoming = resolvedInc }
                                keptPhiCount <- keptPhiCount + 1
                        pi <- pi + 1

                    let finalPhis = Array.zeroCreate<SsaPhi> keptPhiCount
                    let mutable pm = 0
                    while pm < keptPhiCount do
                        finalPhis.[pm] <- keptPhis.[pm]
                        pm <- pm + 1

                    // 2. Value-number instructions in block
                    // Each block starts a fresh local memory epoch so optional read CSE never crosses blocks.
                    globalMemEpoch <- globalMemEpoch + 1
                    let mutable localMemEpoch = globalMemEpoch

                    let keptInstrs = Array.zeroCreate<SsaInstr<'CustomOp>> blk.Instrs.Length
                    let mutable keptLen = 0
                    let mutable ii = 0
                    while ii < blk.Instrs.Length do
                        let ins = blk.Instrs.[ii]
                        let newArgs = Array.zeroCreate<VRegId> ins.Args.Length
                        let mutable j = 0
                        while j < ins.Args.Length do
                            newArgs.[j] <- resolve ins.Args.[j]
                            j <- j + 1
                        let resolvedIns = { ins with Args = newArgs }

                        match resolvedIns.Op with
                        | Copy when resolvedIns.Effect = Pure && resolvedIns.Args.Length = 1 && VRegId.isValid resolvedIns.Dst ->
                            DenseMap.set leader resolvedIns.Dst resolvedIns.Args.[0]
                        | _ ->
                            match resolvedIns.Effect with
                            | WriteMemory | Barrier ->
                                globalMemEpoch <- globalMemEpoch + 1
                                localMemEpoch <- globalMemEpoch
                                keptInstrs.[keptLen] <- resolvedIns
                                keptLen <- keptLen + 1
                            | MayTrap ->
                                keptInstrs.[keptLen] <- resolvedIns
                                keptLen <- keptLen + 1
                            | ReadMemory ->
                                if config.CseBlockReadsBetweenWrites && VRegId.isValid resolvedIns.Dst then
                                    let key = makeExprKey traits resolvedIns.Op resolvedIns.Args localMemEpoch resolvedIns.RegClass
                                    match lookup key with
                                    | ValueSome existing ->
                                        DenseMap.set leader resolvedIns.Dst existing
                                    | ValueNone ->
                                        insert key resolvedIns.Dst
                                        keptInstrs.[keptLen] <- resolvedIns
                                        keptLen <- keptLen + 1
                                else
                                    keptInstrs.[keptLen] <- resolvedIns
                                    keptLen <- keptLen + 1
                            | Pure ->
                                let isConst =
                                    match resolvedIns.Op with
                                    | Const _ -> true
                                    | _ -> false
                                let canNumber =
                                    VRegId.isValid resolvedIns.Dst
                                    && (not isConst || config.CseConstants)
                                if canNumber then
                                    let key = makeExprKey traits resolvedIns.Op resolvedIns.Args 0 resolvedIns.RegClass
                                    match lookup key with
                                    | ValueSome existing ->
                                        DenseMap.set leader resolvedIns.Dst existing
                                    | ValueNone ->
                                        insert key resolvedIns.Dst
                                        keptInstrs.[keptLen] <- resolvedIns
                                        keptLen <- keptLen + 1
                                else
                                    keptInstrs.[keptLen] <- resolvedIns
                                    keptLen <- keptLen + 1
                        ii <- ii + 1

                    let finalInstrs = Array.zeroCreate<SsaInstr<'CustomOp>> keptLen
                    let mutable im = 0
                    while im < keptLen do
                        finalInstrs.[im] <- keptInstrs.[im]
                        im <- im + 1

                    DenseMap.set outBlocks bid
                        { Id = blk.Id
                          Phis = finalPhis
                          Instrs = finalInstrs
                          Term = blk.Term }

            // Iterative dominator-tree preorder DFS with O(1) scoped undo
            let frameBlk = Array.zeroCreate<int> (n + 2)
            let frameChild = Array.zeroCreate<int> (n + 2)
            let frameMark = Array.zeroCreate<int> (n + 2)
            let mutable sp = 0

            let pushNode (bid: BlockId) =
                let mark = entryCount
                processBlock bid
                frameBlk.[sp] <- BlockId.index bid
                frameChild.[sp] <- 0
                frameMark.[sp] <- mark
                sp <- sp + 1

            pushNode dom.Entry
            while sp > 0 do
                let top = sp - 1
                let bid = BlockId.ofIndex frameBlk.[top]
                let children = DenseMap.getOr dom.DomChildren bid emptyBlocks
                let ci = frameChild.[top]
                if ci < children.Length then
                    frameChild.[top] <- ci + 1
                    pushNode children.[ci]
                else
                    undoTo frameMark.[top]
                    sp <- sp - 1

            // Apply all leader substitutions across phi back-edges and terminators
            let updated = { fn with Blocks = outBlocks }
            SsaGraph.substituteVRegs leader updated

    /// Run GVN with default configuration.
    let run (traits: OpTraits<'CustomOp>) (fn: SsaFunc<'CustomOp>) : SsaFunc<'CustomOp> =
        runWithConfig traits defaultConfig fn
