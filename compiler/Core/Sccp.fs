namespace Rbt.Compiler.Core

// =============================================================================
// Rbt.Compiler.Core.Sccp — Sparse Conditional Constant Propagation + Algebraic
//                          Strength Reduction & FMA Folding
// =============================================================================
// Wegman-Zadeck SSA lattice (Top | Const | Bottom), dual CFG/SSA worklists,
// phi merging over executable edges only, conditional branch folding,
// unreachable block pruning, algebraic/shift/mask identities, and FMA fusion.
// 100% pure freestanding F# (zero BCL/GC collection deps).
// =============================================================================

[<Struct; RequireQualifiedAccess>]
type LatticeVal =
    | Top
    | Const of value: ConstVal
    | Bottom

type SccpConfig =
    { EnableAlgebraic: bool
      EnableStrengthReduction: bool
      EnableFmaFusion: bool }

type SccpAnalysis =
    { Lattice: DenseMap<VRegId, LatticeVal>
      ReachableBlocks: DenseBitset<BlockId> }

module Sccp =
    let defaultConfig : SccpConfig =
        { EnableAlgebraic = true
          EnableStrengthReduction = true
          EnableFmaFusion = false }

    let private meet (a: LatticeVal) (b: LatticeVal) : LatticeVal =
        match a, b with
        | LatticeVal.Top, x -> x
        | x, LatticeVal.Top -> x
        | LatticeVal.Bottom, _ -> LatticeVal.Bottom
        | _, LatticeVal.Bottom -> LatticeVal.Bottom
        | LatticeVal.Const c1, LatticeVal.Const c2 ->
            if SsaGraph.constEquals c1 c2 then LatticeVal.Const c1 else LatticeVal.Bottom

    let private latticeEquals (a: LatticeVal) (b: LatticeVal) : bool =
        match a, b with
        | LatticeVal.Top, LatticeVal.Top -> true
        | LatticeVal.Bottom, LatticeVal.Bottom -> true
        | LatticeVal.Const c1, LatticeVal.Const c2 -> SsaGraph.constEquals c1 c2
        | _ -> false

    let private pow2Shift (v: int64) : int voption =
        if v <= 1L || (v &&& (v - 1L)) <> 0L then ValueNone
        else
            let mutable x = v
            let mutable sh = 0
            while x > 1L do
                x <- x >>> 1
                sh <- sh + 1
            ValueSome sh

    /// Run Wegman-Zadeck SCCP lattice analysis without mutating the IR.
    /// Returns final lattice values per VRegId and the bitset of reachable blocks.
    let analyze (traits: OpTraits<'CustomOp>) (fn: SsaFunc<'CustomOp>) : SccpAnalysis * byte[] * BlockId[][] * int[] =
        let n = fn.BlockCount
        let vCount = fn.VRegCount
        let cfg = SsaGraph.toCfgView fn
        let predsMap = Cfg.computePreds cfg
        let emptyBlocks : BlockId[] = [||]

        // Map each block to its predecessor array and compact edge indices
        let predArrs = Array.init n (fun b -> DenseMap.getOr predsMap (BlockId.ofIndex b) emptyBlocks)
        let edgeOffset = Array.zeroCreate<int> (n + 1)
        let mutable totalEdges = 0
        let mutable b = 0
        while b < n do
            edgeOffset.[b] <- totalEdges
            totalEdges <- totalEdges + predArrs.[b].Length
            b <- b + 1
        edgeOffset.[n] <- totalEdges

        let edgeExec = Array.zeroCreate<byte> totalEdges
        let blockExec = Array.zeroCreate<byte> n

        let findEdgeIdx (fromBlk: int) (toBlk: int) : int =
            if toBlk < 0 || toBlk >= n then -1
            else
                let ps = predArrs.[toBlk]
                let mutable i = 0
                let mutable found = -1
                while found < 0 && i < ps.Length do
                    if BlockId.index ps.[i] = fromBlk then found <- edgeOffset.[toBlk] + i
                    i <- i + 1
                found

        // Build flat CSR SSA use-lists: vreg -> (useBlock, useKind, useIdx)
        // useKind: 0 = phi, 1 = instr, 2 = term
        let useCounts = Array.zeroCreate<int> vCount
        b <- 0
        while b < n do
            match DenseMap.tryGet fn.Blocks (BlockId.ofIndex b) with
            | ValueSome blk ->
                let mutable pi = 0
                while pi < blk.Phis.Length do
                    let inc = blk.Phis.[pi].Incoming
                    let mutable k = 0
                    while k < inc.Length do
                        let vi = VRegId.index inc.[k].Value
                        if vi >= 0 && vi < vCount then useCounts.[vi] <- useCounts.[vi] + 1
                        k <- k + 1
                    pi <- pi + 1
                let mutable ii = 0
                while ii < blk.Instrs.Length do
                    let args = blk.Instrs.[ii].Args
                    let mutable j = 0
                    while j < args.Length do
                        let vi = VRegId.index args.[j]
                        if vi >= 0 && vi < vCount then useCounts.[vi] <- useCounts.[vi] + 1
                        j <- j + 1
                    ii <- ii + 1
                match blk.Term with
                | Branch(c, _, _) ->
                    let vi = VRegId.index c
                    if vi >= 0 && vi < vCount then useCounts.[vi] <- useCounts.[vi] + 1
                | _ -> ()
            | ValueNone -> ()
            b <- b + 1

        let useOff = Array.zeroCreate<int> (vCount + 1)
        let mutable totalUses = 0
        let mutable vi = 0
        while vi < vCount do
            useOff.[vi] <- totalUses
            totalUses <- totalUses + useCounts.[vi]
            vi <- vi + 1
        useOff.[vCount] <- totalUses

        let useBlk = Array.zeroCreate<int> totalUses
        let useKind = Array.zeroCreate<byte> totalUses
        let useIdx = Array.zeroCreate<int> totalUses
        let useCur = Array.copy useOff

        b <- 0
        while b < n do
            match DenseMap.tryGet fn.Blocks (BlockId.ofIndex b) with
            | ValueSome blk ->
                let mutable pi = 0
                while pi < blk.Phis.Length do
                    let inc = blk.Phis.[pi].Incoming
                    let mutable k = 0
                    while k < inc.Length do
                        let v = VRegId.index inc.[k].Value
                        if v >= 0 && v < vCount then
                            let p = useCur.[v]
                            useCur.[v] <- p + 1
                            useBlk.[p] <- b
                            useKind.[p] <- 0uy
                            useIdx.[p] <- pi
                        k <- k + 1
                    pi <- pi + 1
                let mutable ii = 0
                while ii < blk.Instrs.Length do
                    let args = blk.Instrs.[ii].Args
                    let mutable j = 0
                    while j < args.Length do
                        let v = VRegId.index args.[j]
                        if v >= 0 && v < vCount then
                            let p = useCur.[v]
                            useCur.[v] <- p + 1
                            useBlk.[p] <- b
                            useKind.[p] <- 1uy
                            useIdx.[p] <- ii
                        j <- j + 1
                    ii <- ii + 1
                match blk.Term with
                | Branch(c, _, _) ->
                    let v = VRegId.index c
                    if v >= 0 && v < vCount then
                        let p = useCur.[v]
                        useCur.[v] <- p + 1
                        useBlk.[p] <- b
                        useKind.[p] <- 2uy
                        useIdx.[p] <- 0
                | _ -> ()
            | ValueNone -> ()
            b <- b + 1

        // Precompute structurally known-boolean VRegs so Xor(x, x) on bool folds to CBool false (never CInt 0L).
        let isBoolVReg = Array.zeroCreate<byte> vCount
        let mutable boolChanged = true
        let mutable boolIters = 0
        let boolLimit = if n > 8 then n else 8
        while boolChanged && boolIters < boolLimit do
            boolChanged <- false
            boolIters <- boolIters + 1
            b <- 0
            while b < n do
                match DenseMap.tryGet fn.Blocks (BlockId.ofIndex b) with
                | ValueSome blk ->
                    let mutable pi = 0
                    while pi < blk.Phis.Length do
                        let phi = blk.Phis.[pi]
                        let ri = VRegId.index phi.Result
                        if ri >= 0 && ri < vCount && isBoolVReg.[ri] = 0uy && phi.Incoming.Length > 0 then
                            let mutable allBool = true
                            let mutable k = 0
                            while allBool && k < phi.Incoming.Length do
                                let iv = VRegId.index phi.Incoming.[k].Value
                                if iv < 0 || iv >= vCount || isBoolVReg.[iv] = 0uy then allBool <- false
                                k <- k + 1
                            if allBool then
                                isBoolVReg.[ri] <- 1uy
                                boolChanged <- true
                        pi <- pi + 1
                    let mutable ii = 0
                    while ii < blk.Instrs.Length do
                        let ins = blk.Instrs.[ii]
                        if VRegId.isValid ins.Dst then
                            let di = VRegId.index ins.Dst
                            if di >= 0 && di < vCount && isBoolVReg.[di] = 0uy then
                                let argBool (idx: int) =
                                    idx < ins.Args.Length
                                    && let av = VRegId.index ins.Args.[idx] in av >= 0 && av < vCount && isBoolVReg.[av] <> 0uy
                                let producesBool =
                                    match ins.Op with
                                    | Const (ConstVal.CBool _)
                                    | CmpEq | CmpNe | CmpLt | CmpLe | CmpGt | CmpGe
                                    | UCmpLt | UCmpLe | UCmpGt | UCmpGe
                                    | FCmpEq | FCmpNe | FCmpLt | FCmpLe | FCmpGt | FCmpGe -> true
                                    | IntBin(_, (IntBinOp.CmpEq | IntBinOp.CmpNe | IntBinOp.CmpLt | IntBinOp.CmpLe | IntBinOp.CmpGt | IntBinOp.CmpGe | IntBinOp.UCmpLt | IntBinOp.UCmpLe | IntBinOp.UCmpGt | IntBinOp.UCmpGe)) -> true
                                    | Copy | BitNot -> argBool 0
                                    | IntUn(_, IntUnOp.BitNot) -> argBool 0
                                    | And | Or | Xor -> argBool 0 || argBool 1
                                    | IntBin(_, (IntBinOp.And | IntBinOp.Or | IntBinOp.Xor)) -> argBool 0 || argBool 1
                                    | Select -> argBool 1 && argBool 2
                                    | _ -> false
                                if producesBool then
                                    isBoolVReg.[di] <- 1uy
                                    boolChanged <- true
                        ii <- ii + 1
                | ValueNone -> ()
                b <- b + 1

        // Lattice state: initialize all VRegs to Top, params to Bottom
        let lat = Array.create vCount LatticeVal.Top
        let inSsaWl = Array.zeroCreate<byte> vCount
        let ssaWl = Array.zeroCreate<int> (vCount + 4)
        let mutable ssaHead = 0
        let mutable ssaTail = 0

        let pushSsa (v: int) =
            if v >= 0 && v < vCount && inSsaWl.[v] = 0uy then
                inSsaWl.[v] <- 1uy
                ssaWl.[ssaTail] <- v
                ssaTail <- (ssaTail + 1) % ssaWl.Length

        let updateLat (vr: VRegId) (nextVal: LatticeVal) =
            let v = VRegId.index vr
            if v >= 0 && v < vCount then
                let merged = meet lat.[v] nextVal
                if not (latticeEquals lat.[v] merged) then
                    lat.[v] <- merged
                    pushSsa v

        let mutable pi0 = 0
        while pi0 < fn.Params.Length do
            let pv = VRegId.index fn.Params.[pi0]
            if pv >= 0 && pv < vCount then lat.[pv] <- LatticeVal.Bottom
            pi0 <- pi0 + 1

        // CFG edge worklist (fromBlk, toBlk), -1 = entry sentinel
        let cfgCap = totalEdges + n + 8
        let cfgFrom = Array.zeroCreate<int> cfgCap
        let cfgTo = Array.zeroCreate<int> cfgCap
        let mutable cfgHead = 0
        let mutable cfgTail = 0

        let enqueueEdge (f: int) (t: int) =
            if t >= 0 && t < n then
                if f < 0 then
                    cfgFrom.[cfgTail] <- f
                    cfgTo.[cfgTail] <- t
                    cfgTail <- cfgTail + 1
                else
                    let ei = findEdgeIdx f t
                    if ei >= 0 && edgeExec.[ei] = 0uy then
                        edgeExec.[ei] <- 1uy
                        cfgFrom.[cfgTail] <- f
                        cfgTo.[cfgTail] <- t
                        cfgTail <- cfgTail + 1

        let evalPhi (blkIdx: int) (phi: SsaPhi) =
            let mutable acc = LatticeVal.Top
            let mutable k = 0
            while k < phi.Incoming.Length do
                let inc = phi.Incoming.[k]
                let ei = findEdgeIdx (BlockId.index inc.Pred) blkIdx
                if ei >= 0 && edgeExec.[ei] <> 0uy then
                    let v = VRegId.index inc.Value
                    if v >= 0 && v < vCount then
                        acc <- meet acc lat.[v]
                    else
                        acc <- LatticeVal.Bottom
                k <- k + 1
            updateLat phi.Result acc

        let evalInstr (ins: SsaInstr<'CustomOp>) =
            if VRegId.isValid ins.Dst then
                let argVal (idx: int) : LatticeVal =
                    if idx < ins.Args.Length then
                        let v = VRegId.index ins.Args.[idx]
                        if v >= 0 && v < vCount then lat.[v] else LatticeVal.Bottom
                    else LatticeVal.Bottom

                let res =
                    match ins.Op with
                    | Const c -> LatticeVal.Const c
                    | Copy when ins.Args.Length = 1 -> argVal 0
                    | Select when ins.Args.Length = 3 ->
                        match argVal 0 with
                        | LatticeVal.Top -> LatticeVal.Top
                        | LatticeVal.Const (ConstVal.CBool true) -> argVal 1
                        | LatticeVal.Const (ConstVal.CBool false) -> argVal 2
                        | LatticeVal.Const (ConstVal.CInt c) -> if c <> 0L then argVal 1 else argVal 2
                        | _ -> meet (argVal 1) (argVal 2)
                    | _ when ins.Effect <> Pure && ins.Effect <> MayTrap -> LatticeVal.Bottom
                    | _ ->
                        // Check absorbing/same-operand rules before falling back to Bottom
                        let sameBin =
                            ins.Args.Length = 2
                            && VRegId.index ins.Args.[0] = VRegId.index ins.Args.[1]
                        let isArg0Bool () =
                            match argVal 0 with
                            | LatticeVal.Const (ConstVal.CBool _) -> true
                            | _ ->
                                let v0 = VRegId.index ins.Args.[0]
                                v0 >= 0 && v0 < vCount && isBoolVReg.[v0] <> 0uy
                        let absorbed =
                            if sameBin then
                                match ins.Op with
                                | Sub | IntBin(_, IntBinOp.Sub) -> ValueSome (LatticeVal.Const (ConstVal.CInt 0L))
                                | Xor | IntBin(_, IntBinOp.Xor) ->
                                    if isArg0Bool () then ValueSome (LatticeVal.Const (ConstVal.CBool false))
                                    else ValueSome (LatticeVal.Const (ConstVal.CInt 0L))
                                | CmpEq | CmpLe | CmpGe | UCmpLe | UCmpGe
                                | IntBin(_, (IntBinOp.CmpEq | IntBinOp.CmpLe | IntBinOp.CmpGe | IntBinOp.UCmpLe | IntBinOp.UCmpGe)) ->
                                    ValueSome (LatticeVal.Const (ConstVal.CBool true))
                                | CmpNe | CmpLt | CmpGt | UCmpLt | UCmpGt
                                | IntBin(_, (IntBinOp.CmpNe | IntBinOp.CmpLt | IntBinOp.CmpGt | IntBinOp.UCmpLt | IntBinOp.UCmpGt)) ->
                                    ValueSome (LatticeVal.Const (ConstVal.CBool false))
                                | _ -> ValueNone
                            elif ins.Args.Length = 2 then
                                match ins.Op, argVal 0, argVal 1 with
                                | Mul, LatticeVal.Const (ConstVal.CInt 0L), _ | Mul, _, LatticeVal.Const (ConstVal.CInt 0L) -> ValueSome (LatticeVal.Const (ConstVal.CInt 0L))
                                | IntBin(_, IntBinOp.Mul), LatticeVal.Const (ConstVal.CInt 0L), _ | IntBin(_, IntBinOp.Mul), _, LatticeVal.Const (ConstVal.CInt 0L) -> ValueSome (LatticeVal.Const (ConstVal.CInt 0L))
                                | And, LatticeVal.Const (ConstVal.CInt 0L), _ | And, _, LatticeVal.Const (ConstVal.CInt 0L) -> ValueSome (LatticeVal.Const (ConstVal.CInt 0L))
                                | IntBin(_, IntBinOp.And), LatticeVal.Const (ConstVal.CInt 0L), _ | IntBin(_, IntBinOp.And), _, LatticeVal.Const (ConstVal.CInt 0L) -> ValueSome (LatticeVal.Const (ConstVal.CInt 0L))
                                | And, LatticeVal.Const (ConstVal.CBool false), _ | And, _, LatticeVal.Const (ConstVal.CBool false) -> ValueSome (LatticeVal.Const (ConstVal.CBool false))
                                | Or, LatticeVal.Const (ConstVal.CInt -1L), _ | Or, _, LatticeVal.Const (ConstVal.CInt -1L) -> ValueSome (LatticeVal.Const (ConstVal.CInt -1L))
                                | Or, LatticeVal.Const (ConstVal.CBool true), _ | Or, _, LatticeVal.Const (ConstVal.CBool true) -> ValueSome (LatticeVal.Const (ConstVal.CBool true))
                                | Shl, LatticeVal.Const (ConstVal.CInt 0L), _ | LShr, LatticeVal.Const (ConstVal.CInt 0L), _ | AShr, LatticeVal.Const (ConstVal.CInt 0L), _ -> ValueSome (LatticeVal.Const (ConstVal.CInt 0L))
                                | IntBin(_, (IntBinOp.Shl | IntBinOp.LShr | IntBinOp.AShr)), LatticeVal.Const (ConstVal.CInt 0L), _ -> ValueSome (LatticeVal.Const (ConstVal.CInt 0L))
                                | _ -> ValueNone
                            else ValueNone

                        match absorbed with
                        | ValueSome lv -> lv
                        | ValueNone ->
                            let mutable hasTop = false
                            let mutable hasBottom = false
                            let cArgs = Array.zeroCreate<ConstVal> ins.Args.Length
                            let mutable j = 0
                            while j < ins.Args.Length do
                                match argVal j with
                                | LatticeVal.Top -> hasTop <- true
                                | LatticeVal.Bottom -> hasBottom <- true
                                | LatticeVal.Const cv -> cArgs.[j] <- cv
                                j <- j + 1
                            if hasBottom then LatticeVal.Bottom
                            elif hasTop then LatticeVal.Top
                            else
                                match SsaGraph.evalConstOp traits ins.Op cArgs with
                                | ValueSome cv -> LatticeVal.Const cv
                                | ValueNone -> LatticeVal.Bottom

                updateLat ins.Dst res

        let evalTerm (blkIdx: int) (term: SsaTerm) =
            match term with
            | Jump t -> enqueueEdge blkIdx (BlockId.index t)
            | Branch(c, t, f) ->
                let ti = BlockId.index t
                let fi = BlockId.index f
                if ti = fi then
                    enqueueEdge blkIdx ti
                else
                    let cv =
                        let vi = VRegId.index c
                        if vi >= 0 && vi < vCount then lat.[vi] else LatticeVal.Bottom
                    match cv with
                    | LatticeVal.Top -> ()
                    | LatticeVal.Const (ConstVal.CBool true) -> enqueueEdge blkIdx ti
                    | LatticeVal.Const (ConstVal.CBool false) -> enqueueEdge blkIdx fi
                    | LatticeVal.Const (ConstVal.CInt v) -> if v <> 0L then enqueueEdge blkIdx ti else enqueueEdge blkIdx fi
                    | _ ->
                        enqueueEdge blkIdx ti
                        enqueueEdge blkIdx fi
            | Return _ | Unreachable -> ()

        // Seed entry block
        if BlockId.isValid fn.Entry then
            enqueueEdge -1 (BlockId.index fn.Entry)

        // Main Wegman-Zadeck dual-worklist fixpoint loop
        while cfgHead < cfgTail || ssaHead <> ssaTail do
            while cfgHead < cfgTail do
                let toB = cfgTo.[cfgHead]
                cfgHead <- cfgHead + 1
                match DenseMap.tryGet fn.Blocks (BlockId.ofIndex toB) with
                | ValueSome blk ->
                    let firstVisit = blockExec.[toB] = 0uy
                    blockExec.[toB] <- 1uy
                    // Always re-evaluate phis when a new incoming edge becomes executable
                    let mutable pi = 0
                    while pi < blk.Phis.Length do
                        evalPhi toB blk.Phis.[pi]
                        pi <- pi + 1
                    if firstVisit then
                        let mutable ii = 0
                        while ii < blk.Instrs.Length do
                            evalInstr blk.Instrs.[ii]
                            ii <- ii + 1
                        evalTerm toB blk.Term
                | ValueNone -> ()

            while ssaHead <> ssaTail do
                let v = ssaWl.[ssaHead]
                ssaHead <- (ssaHead + 1) % ssaWl.Length
                inSsaWl.[v] <- 0uy
                let mutable u = useOff.[v]
                let uEnd = useOff.[v + 1]
                while u < uEnd do
                    let ub = useBlk.[u]
                    if blockExec.[ub] <> 0uy then
                        match DenseMap.tryGet fn.Blocks (BlockId.ofIndex ub) with
                        | ValueSome blk ->
                            let k = useKind.[u]
                            if k = 0uy then evalPhi ub blk.Phis.[useIdx.[u]]
                            elif k = 1uy then evalInstr blk.Instrs.[useIdx.[u]]
                            else evalTerm ub blk.Term
                        | ValueNone -> ()
                    u <- u + 1

        let latMap = DenseMap.createForVRegs vCount
        vi <- 0
        while vi < vCount do
            DenseMap.set latMap (VRegId.ofIndex vi) lat.[vi]
            vi <- vi + 1

        let reachSet = DenseBitset.createForBlocks n
        b <- 0
        while b < n do
            if blockExec.[b] <> 0uy then DenseBitset.add reachSet (BlockId.ofIndex b)
            b <- b + 1

        ({ Lattice = latMap; ReachableBlocks = reachSet }, edgeExec, predArrs, edgeOffset)

    /// Execute full SCCP + Conditional Branch Folding + Unreachable Block Pruning +
    /// Algebraic Simplification / Strength Reduction / FMA Fusion.
    let runWithConfig (traits: OpTraits<'CustomOp>) (config: SccpConfig) (fn: SsaFunc<'CustomOp>) : SsaFunc<'CustomOp> =
        let analysis, edgeExec, predArrs, edgeOffset = analyze traits fn
        let n = fn.BlockCount
        let mutable nextVReg = fn.VRegCount
        let mutable nextInstrId = fn.NextInstrId

        let findEdgeExec (fromBlk: int) (toBlk: int) : bool =
            if toBlk < 0 || toBlk >= n then false
            else
                let ps = predArrs.[toBlk]
                let mutable i = 0
                let mutable found = false
                while not found && i < ps.Length do
                    if BlockId.index ps.[i] = fromBlk && edgeExec.[edgeOffset.[toBlk] + i] <> 0uy then
                        found <- true
                    i <- i + 1
                found

        // Estimate extra vreg capacity for strength-reduced constants
        let extraCap = fn.VRegCount * 2 + 256
        let origRegClasses = SsaGraph.collectRegClasses fn
        let defOf = DenseMap.createForVRegs extraCap
        let constOf = DenseMap.createForVRegs extraCap
        let repl = DenseMap.createForVRegs extraCap

        let mutable vi = 0
        while vi < fn.VRegCount do
            let vr = VRegId.ofIndex vi
            match DenseMap.tryGet analysis.Lattice vr with
            | ValueSome (LatticeVal.Const cv) -> DenseMap.set constOf vr cv
            | _ -> ()
            vi <- vi + 1

        let lookupDef (v: VRegId) : SsaInstr<'CustomOp> voption =
            DenseMap.tryGet defOf (SsaGraph.resolveAlias repl v)

        let tryGetIntConst (v: VRegId) : int64 voption =
            match DenseMap.tryGet constOf (SsaGraph.resolveAlias repl v) with
            | ValueSome (ConstVal.CInt c) -> ValueSome c
            | _ -> ValueNone

        let tryGetBoolConst (v: VRegId) : bool voption =
            match DenseMap.tryGet constOf (SsaGraph.resolveAlias repl v) with
            | ValueSome (ConstVal.CBool b) -> ValueSome b
            | _ -> ValueNone

        let rec isKnownBoolDepth (depth: int) (v: VRegId) : bool =
            if depth > 8 then false
            else
                match tryGetBoolConst v with
                | ValueSome _ -> true
                | ValueNone ->
                    match lookupDef v with
                    | ValueSome d ->
                        match d.Op with
                        | Const (ConstVal.CBool _)
                        | CmpEq | CmpNe | CmpLt | CmpLe | CmpGt | CmpGe
                        | UCmpLt | UCmpLe | UCmpGt | UCmpGe
                        | FCmpEq | FCmpNe | FCmpLt | FCmpLe | FCmpGt | FCmpGe -> true
                        | IntBin(_, (IntBinOp.CmpEq | IntBinOp.CmpNe | IntBinOp.CmpLt | IntBinOp.CmpLe | IntBinOp.CmpGt | IntBinOp.CmpGe | IntBinOp.UCmpLt | IntBinOp.UCmpLe | IntBinOp.UCmpGt | IntBinOp.UCmpGe)) -> true
                        | Copy | BitNot | IntUn(_, IntUnOp.BitNot) when d.Args.Length = 1 ->
                            isKnownBoolDepth (depth + 1) d.Args.[0]
                        | And | Or | Xor
                        | IntBin(_, (IntBinOp.And | IntBinOp.Or | IntBinOp.Xor)) when d.Args.Length = 2 ->
                            isKnownBoolDepth (depth + 1) d.Args.[0] || isKnownBoolDepth (depth + 1) d.Args.[1]
                        | Select when d.Args.Length = 3 ->
                            isKnownBoolDepth (depth + 1) d.Args.[1] && isKnownBoolDepth (depth + 1) d.Args.[2]
                        | _ -> false
                    | ValueNone -> false

        let isKnownBool (v: VRegId) : bool = isKnownBoolDepth 0 v

        let cfg = SsaGraph.toCfgView fn
        let order = Cfg.rpo cfg
        let newBlocks = DenseMap.createForBlocks n

        let mutable oi = 0
        while oi < order.Length do
            let bid = order.[oi]
            let bi = BlockId.index bid
            if DenseBitset.contains analysis.ReachableBlocks bid then
                match DenseMap.tryGet fn.Blocks bid with
                | ValueSome blk ->
                    // 1. Rewrite phis: keep only executable incoming edges; fold constant or single-edge phis
                    let keptPhis = Array.zeroCreate<SsaPhi> blk.Phis.Length
                    let mutable keptPhiCount = 0
                    let extraPrefix = Array.zeroCreate<SsaInstr<'CustomOp>> (blk.Phis.Length + 4)
                    let mutable extraPrefixCount = 0

                    let mutable pi = 0
                    while pi < blk.Phis.Length do
                        let phi = blk.Phis.[pi]
                        match DenseMap.tryGet analysis.Lattice phi.Result with
                        | ValueSome (LatticeVal.Const cv) ->
                            let cid = InstrId.ofIndex nextInstrId
                            nextInstrId <- nextInstrId + 1
                            let cIns =
                                { Id = cid
                                  Op = Const cv
                                  Dst = phi.Result
                                  Args = [||]
                                  Effect = Pure
                                  RegClass = DenseMap.getOr origRegClasses phi.Result 0 }
                            extraPrefix.[extraPrefixCount] <- cIns
                            extraPrefixCount <- extraPrefixCount + 1
                            DenseMap.set defOf phi.Result cIns
                            DenseMap.set constOf phi.Result cv
                        | _ ->
                            let liveInc = Array.zeroCreate<PhiIncoming> phi.Incoming.Length
                            let mutable liveCount = 0
                            let mutable k = 0
                            while k < phi.Incoming.Length do
                                let inc = phi.Incoming.[k]
                                if findEdgeExec (BlockId.index inc.Pred) bi then
                                    liveInc.[liveCount] <- inc
                                    liveCount <- liveCount + 1
                                k <- k + 1
                            if liveCount = 1 then
                                let sole = SsaGraph.resolveAlias repl liveInc.[0].Value
                                if VRegId.index sole <> VRegId.index phi.Result then
                                    DenseMap.set repl phi.Result sole
                            elif liveCount > 1 then
                                let trimmed = Array.zeroCreate<PhiIncoming> liveCount
                                let mutable m = 0
                                while m < liveCount do
                                    trimmed.[m] <- liveInc.[m]
                                    m <- m + 1
                                keptPhis.[keptPhiCount] <- { phi with Incoming = trimmed }
                                keptPhiCount <- keptPhiCount + 1
                        pi <- pi + 1

                    let finalPhis = Array.zeroCreate<SsaPhi> keptPhiCount
                    let mutable m = 0
                    while m < keptPhiCount do
                        finalPhis.[m] <- keptPhis.[m]
                        m <- m + 1

                    // 2. Rewrite instructions: SCCP const replacement + algebraic + strength reduction + FMA
                    let instrCap = extraPrefixCount + blk.Instrs.Length * 2 + 8
                    let outInstrs = Array.zeroCreate<SsaInstr<'CustomOp>> instrCap
                    let mutable outLen = 0
                    m <- 0
                    while m < extraPrefixCount do
                        outInstrs.[outLen] <- extraPrefix.[m]
                        outLen <- outLen + 1
                        m <- m + 1

                    let emitConst (cv: ConstVal) (regClass: int) : VRegId =
                        let vr = VRegId.ofIndex nextVReg
                        nextVReg <- nextVReg + 1
                        let iid = InstrId.ofIndex nextInstrId
                        nextInstrId <- nextInstrId + 1
                        let cIns =
                            { Id = iid
                              Op = Const cv
                              Dst = vr
                              Args = [||]
                              Effect = Pure
                              RegClass = regClass }
                        outInstrs.[outLen] <- cIns
                        outLen <- outLen + 1
                        if VRegId.index vr < extraCap then
                            DenseMap.set defOf vr cIns
                            DenseMap.set constOf vr cv
                        vr

                    let mutable ii = 0
                    while ii < blk.Instrs.Length do
                        let rawIns = blk.Instrs.[ii]
                        // Resolve any already-known aliases on args
                        let args = Array.zeroCreate<VRegId> rawIns.Args.Length
                        let mutable j = 0
                        while j < rawIns.Args.Length do
                            args.[j] <- SsaGraph.resolveAlias repl rawIns.Args.[j]
                            j <- j + 1
                        let ins = { rawIns with Args = args }

                        // If SCCP proved Dst is a constant and op is Pure, replace directly with Const
                        let sccpConst =
                            if VRegId.isValid ins.Dst && ins.Effect = Pure then
                                match DenseMap.tryGet analysis.Lattice ins.Dst with
                                | ValueSome (LatticeVal.Const cv) -> ValueSome cv
                                | _ -> ValueNone
                            else ValueNone

                        match sccpConst with
                        | ValueSome cv ->
                            let cIns = { ins with Op = Const cv; Args = [||]; Effect = Pure }
                            outInstrs.[outLen] <- cIns
                            outLen <- outLen + 1
                            DenseMap.set defOf cIns.Dst cIns
                            DenseMap.set constOf cIns.Dst cv
                        | ValueNone ->
                            // Apply algebraic, strength-reduction, FMA, and custom fusion rewrites
                            let mutable rewritten = ins
                            let mutable elidedToCopy : VRegId voption = ValueNone

                            if ins.Effect = Pure || ins.Effect = MayTrap then
                                // First check custom fusion hook
                                match traits.TryFuse rewritten.Op rewritten.Args lookupDef with
                                | ValueSome (newOp, newArgs) ->
                                    rewritten <- { rewritten with Op = newOp; Args = newArgs }
                                | ValueNone -> ()

                                // FMA fusion: FAdd(FMul(a, b), c) or FAdd(c, FMul(a, b)) -> Fma(a, b, c)
                                if config.EnableFmaFusion && rewritten.Op = FAdd && rewritten.Args.Length = 2 then
                                    let a0 = rewritten.Args.[0]
                                    let a1 = rewritten.Args.[1]
                                    match lookupDef a0 with
                                    | ValueSome d0 when d0.Op = FMul && d0.Effect = Pure && d0.Args.Length = 2 ->
                                        rewritten <- { rewritten with Op = Fma; Args = [| d0.Args.[0]; d0.Args.[1]; a1 |] }
                                    | _ ->
                                        match lookupDef a1 with
                                        | ValueSome d1 when d1.Op = FMul && d1.Effect = Pure && d1.Args.Length = 2 ->
                                            rewritten <- { rewritten with Op = Fma; Args = [| d1.Args.[0]; d1.Args.[1]; a0 |] }
                                        | _ -> ()

                                if config.EnableAlgebraic then
                                    match rewritten.Op with
                                    | Copy when rewritten.Args.Length = 1 ->
                                        elidedToCopy <- ValueSome rewritten.Args.[0]
                                    | Neg when rewritten.Args.Length = 1 ->
                                        match lookupDef rewritten.Args.[0] with
                                        | ValueSome d when d.Op = Neg && d.Args.Length = 1 ->
                                            elidedToCopy <- ValueSome d.Args.[0]
                                        | _ -> ()
                                    | BitNot when rewritten.Args.Length = 1 ->
                                        match lookupDef rewritten.Args.[0] with
                                        | ValueSome d when d.Op = BitNot && d.Args.Length = 1 ->
                                            elidedToCopy <- ValueSome d.Args.[0]
                                        | _ -> ()
                                    | FNeg when rewritten.Args.Length = 1 ->
                                        match lookupDef rewritten.Args.[0] with
                                        | ValueSome d when d.Op = FNeg && d.Args.Length = 1 ->
                                            elidedToCopy <- ValueSome d.Args.[0]
                                        | _ -> ()
                                    | Add when rewritten.Args.Length = 2 ->
                                        match tryGetIntConst rewritten.Args.[0], tryGetIntConst rewritten.Args.[1] with
                                        | _, ValueSome 0L -> elidedToCopy <- ValueSome rewritten.Args.[0]
                                        | ValueSome 0L, _ -> elidedToCopy <- ValueSome rewritten.Args.[1]
                                        | _ -> ()
                                    | Sub when rewritten.Args.Length = 2 ->
                                        if VRegId.index rewritten.Args.[0] = VRegId.index rewritten.Args.[1] then
                                            rewritten <- { rewritten with Op = Const (ConstVal.CInt 0L); Args = [||]; Effect = Pure }
                                        else
                                            match tryGetIntConst rewritten.Args.[1] with
                                            | ValueSome 0L -> elidedToCopy <- ValueSome rewritten.Args.[0]
                                            | _ -> ()
                                    | Mul when rewritten.Args.Length = 2 ->
                                        match tryGetIntConst rewritten.Args.[0], tryGetIntConst rewritten.Args.[1] with
                                        | ValueSome 0L, _ | _, ValueSome 0L ->
                                            rewritten <- { rewritten with Op = Const (ConstVal.CInt 0L); Args = [||]; Effect = Pure }
                                        | _, ValueSome 1L -> elidedToCopy <- ValueSome rewritten.Args.[0]
                                        | ValueSome 1L, _ -> elidedToCopy <- ValueSome rewritten.Args.[1]
                                        | _, ValueSome -1L ->
                                            rewritten <- { rewritten with Op = Neg; Args = [| rewritten.Args.[0] |]; Effect = Pure }
                                        | ValueSome -1L, _ ->
                                            rewritten <- { rewritten with Op = Neg; Args = [| rewritten.Args.[1] |]; Effect = Pure }
                                        | _, ValueSome c when config.EnableStrengthReduction ->
                                            match pow2Shift c with
                                            | ValueSome sh ->
                                                let shReg = emitConst (ConstVal.CInt (int64 sh)) rewritten.RegClass
                                                rewritten <- { rewritten with Op = Shl; Args = [| rewritten.Args.[0]; shReg |]; Effect = Pure }
                                            | ValueNone -> ()
                                        | ValueSome c, _ when config.EnableStrengthReduction ->
                                            match pow2Shift c with
                                            | ValueSome sh ->
                                                let shReg = emitConst (ConstVal.CInt (int64 sh)) rewritten.RegClass
                                                rewritten <- { rewritten with Op = Shl; Args = [| rewritten.Args.[1]; shReg |]; Effect = Pure }
                                            | ValueNone -> ()
                                        | _ -> ()
                                    | SDiv | UDiv when rewritten.Args.Length = 2 ->
                                        match tryGetIntConst rewritten.Args.[1] with
                                        | ValueSome 1L -> elidedToCopy <- ValueSome rewritten.Args.[0]
                                        | _ -> ()
                                    | SRem | URem when rewritten.Args.Length = 2 ->
                                        match tryGetIntConst rewritten.Args.[1] with
                                        | ValueSome 1L ->
                                            rewritten <- { rewritten with Op = Const (ConstVal.CInt 0L); Args = [||]; Effect = Pure }
                                        | _ -> ()
                                    | And when rewritten.Args.Length = 2 ->
                                        if VRegId.index rewritten.Args.[0] = VRegId.index rewritten.Args.[1] then
                                            elidedToCopy <- ValueSome rewritten.Args.[0]
                                        else
                                            match tryGetIntConst rewritten.Args.[0], tryGetIntConst rewritten.Args.[1] with
                                            | ValueSome 0L, _ | _, ValueSome 0L ->
                                                rewritten <- { rewritten with Op = Const (ConstVal.CInt 0L); Args = [||]; Effect = Pure }
                                            | _, ValueSome -1L -> elidedToCopy <- ValueSome rewritten.Args.[0]
                                            | ValueSome -1L, _ -> elidedToCopy <- ValueSome rewritten.Args.[1]
                                            | _, ValueSome m2 ->
                                                // Mask folding: And(And(x, m1), m2) -> And(x, m1 &&& m2)
                                                match lookupDef rewritten.Args.[0] with
                                                | ValueSome d when d.Op = And && d.Args.Length = 2 ->
                                                    match tryGetIntConst d.Args.[1] with
                                                    | ValueSome m1 ->
                                                        let folded = m1 &&& m2
                                                        if folded = 0L then
                                                            rewritten <- { rewritten with Op = Const (ConstVal.CInt 0L); Args = [||]; Effect = Pure }
                                                        else
                                                            let mReg = emitConst (ConstVal.CInt folded) rewritten.RegClass
                                                            rewritten <- { rewritten with Op = And; Args = [| d.Args.[0]; mReg |]; Effect = Pure }
                                                    | ValueNone -> ()
                                                | _ -> ()
                                            | _ -> ()
                                    | Or when rewritten.Args.Length = 2 ->
                                        if VRegId.index rewritten.Args.[0] = VRegId.index rewritten.Args.[1] then
                                            elidedToCopy <- ValueSome rewritten.Args.[0]
                                        else
                                            match tryGetIntConst rewritten.Args.[0], tryGetIntConst rewritten.Args.[1] with
                                            | ValueSome -1L, _ | _, ValueSome -1L ->
                                                rewritten <- { rewritten with Op = Const (ConstVal.CInt -1L); Args = [||]; Effect = Pure }
                                            | _, ValueSome 0L -> elidedToCopy <- ValueSome rewritten.Args.[0]
                                            | ValueSome 0L, _ -> elidedToCopy <- ValueSome rewritten.Args.[1]
                                            | _, ValueSome m2 ->
                                                match lookupDef rewritten.Args.[0] with
                                                | ValueSome d when d.Op = Or && d.Args.Length = 2 ->
                                                    match tryGetIntConst d.Args.[1] with
                                                    | ValueSome m1 ->
                                                        let folded = m1 ||| m2
                                                        let mReg = emitConst (ConstVal.CInt folded) rewritten.RegClass
                                                        rewritten <- { rewritten with Op = Or; Args = [| d.Args.[0]; mReg |]; Effect = Pure }
                                                    | ValueNone -> ()
                                                | _ -> ()
                                            | _ -> ()
                                    | Xor when rewritten.Args.Length = 2 ->
                                        if VRegId.index rewritten.Args.[0] = VRegId.index rewritten.Args.[1] then
                                            let zeroConst =
                                                if isKnownBool rewritten.Args.[0] then ConstVal.CBool false
                                                else ConstVal.CInt 0L
                                            rewritten <- { rewritten with Op = Const zeroConst; Args = [||]; Effect = Pure }
                                        else
                                            match tryGetIntConst rewritten.Args.[0], tryGetIntConst rewritten.Args.[1] with
                                            | _, ValueSome 0L -> elidedToCopy <- ValueSome rewritten.Args.[0]
                                            | ValueSome 0L, _ -> elidedToCopy <- ValueSome rewritten.Args.[1]
                                            | _ ->
                                                match tryGetBoolConst rewritten.Args.[0], tryGetBoolConst rewritten.Args.[1] with
                                                | _, ValueSome false -> elidedToCopy <- ValueSome rewritten.Args.[0]
                                                | ValueSome false, _ -> elidedToCopy <- ValueSome rewritten.Args.[1]
                                                | _, ValueSome true ->
                                                    rewritten <- { rewritten with Op = BitNot; Args = [| rewritten.Args.[0] |]; Effect = Pure }
                                                | ValueSome true, _ ->
                                                    rewritten <- { rewritten with Op = BitNot; Args = [| rewritten.Args.[1] |]; Effect = Pure }
                                                | _ -> ()
                                    | IntBin(w, IntBinOp.Xor) when rewritten.Args.Length = 2 ->
                                        if VRegId.index rewritten.Args.[0] = VRegId.index rewritten.Args.[1] then
                                            let zeroConst =
                                                if isKnownBool rewritten.Args.[0] then ConstVal.CBool false
                                                else ConstVal.CInt 0L
                                            rewritten <- { rewritten with Op = Const zeroConst; Args = [||]; Effect = Pure }
                                    | IntBin(w, ((IntBinOp.Shl | IntBinOp.LShr) as shiftOp)) when rewritten.Args.Length = 2 ->
                                        let bw = int64 (IntWidth.bits w)
                                        match tryGetIntConst rewritten.Args.[1] with
                                        | ValueSome 0L -> elidedToCopy <- ValueSome rewritten.Args.[0]
                                        | ValueSome k2 when k2 > 0L && k2 < bw ->
                                            match lookupDef rewritten.Args.[0] with
                                            | ValueSome d when d.Op = IntBin(w, shiftOp) && d.Args.Length = 2 ->
                                                match tryGetIntConst d.Args.[1] with
                                                | ValueSome k1 when k1 >= 0L && k1 + k2 < bw ->
                                                    let sReg = emitConst (ConstVal.CInt (k1 + k2)) rewritten.RegClass
                                                    rewritten <- { rewritten with Op = IntBin(w, shiftOp); Args = [| d.Args.[0]; sReg |]; Effect = Pure }
                                                | _ -> ()
                                            | _ -> ()
                                        | _ -> ()
                                    | (Shl | LShr | AShr) as shiftOp when rewritten.Args.Length = 2 ->
                                        match tryGetIntConst rewritten.Args.[1] with
                                        | ValueSome 0L -> elidedToCopy <- ValueSome rewritten.Args.[0]
                                        | ValueSome k2 when k2 > 0L && k2 < 64L && (shiftOp = Shl || shiftOp = LShr) ->
                                            // Shift folding: Shl(Shl(x, k1), k2) -> Shl(x, k1 + k2) when k1 + k2 < 64
                                            match lookupDef rewritten.Args.[0] with
                                            | ValueSome d when d.Op = shiftOp && d.Args.Length = 2 ->
                                                match tryGetIntConst d.Args.[1] with
                                                | ValueSome k1 when k1 >= 0L && k1 + k2 < 64L ->
                                                    let sReg = emitConst (ConstVal.CInt (k1 + k2)) rewritten.RegClass
                                                    rewritten <- { rewritten with Op = shiftOp; Args = [| d.Args.[0]; sReg |]; Effect = Pure }
                                                | _ -> ()
                                            | _ -> ()
                                        | _ -> ()
                                    | Select when rewritten.Args.Length = 3 ->
                                        if VRegId.index rewritten.Args.[1] = VRegId.index rewritten.Args.[2] then
                                            elidedToCopy <- ValueSome rewritten.Args.[1]
                                        else
                                            match tryGetBoolConst rewritten.Args.[0] with
                                            | ValueSome true -> elidedToCopy <- ValueSome rewritten.Args.[1]
                                            | ValueSome false -> elidedToCopy <- ValueSome rewritten.Args.[2]
                                            | ValueNone -> ()
                                    | _ -> ()

                            match elidedToCopy with
                            | ValueSome src when VRegId.isValid rewritten.Dst ->
                                DenseMap.set repl rewritten.Dst src
                            | _ ->
                                outInstrs.[outLen] <- rewritten
                                outLen <- outLen + 1
                                if VRegId.isValid rewritten.Dst then
                                    DenseMap.set defOf rewritten.Dst rewritten
                                    match rewritten.Op with
                                    | Const cv -> DenseMap.set constOf rewritten.Dst cv
                                    | _ -> ()
                        ii <- ii + 1

                    let finalInstrs = Array.zeroCreate<SsaInstr<'CustomOp>> outLen
                    m <- 0
                    while m < outLen do
                        finalInstrs.[m] <- outInstrs.[m]
                        m <- m + 1

                    // 3. Rewrite terminator: fold constant branches to unconditional Jump
                    let finalTerm =
                        match blk.Term with
                        | Jump t -> Jump t
                        | Branch(c, t, f) ->
                            let rc = SsaGraph.resolveAlias repl c
                            if BlockId.index t = BlockId.index f then Jump t
                            else
                                let tExec = findEdgeExec bi (BlockId.index t)
                                let fExec = findEdgeExec bi (BlockId.index f)
                                if tExec && not fExec then Jump t
                                elif fExec && not tExec then Jump f
                                else Branch(rc, t, f)
                        | Return (ValueSome v) -> Return (ValueSome (SsaGraph.resolveAlias repl v))
                        | Return ValueNone -> Return ValueNone
                        | Unreachable -> Unreachable

                    DenseMap.set newBlocks bid
                        { Id = blk.Id
                          Phis = finalPhis
                          Instrs = finalInstrs
                          Term = finalTerm }
                | ValueNone -> ()
            oi <- oi + 1

        let updated =
            { fn with
                VRegCount = nextVReg
                NextInstrId = nextInstrId
                Blocks = newBlocks }
        SsaGraph.substituteVRegs repl updated

    /// Run SCCP with default configuration (algebraic + strength reduction enabled; strict IEEE-754 FMA fusion off by default).
    let run (traits: OpTraits<'CustomOp>) (fn: SsaFunc<'CustomOp>) : SsaFunc<'CustomOp> =
        runWithConfig traits defaultConfig fn
