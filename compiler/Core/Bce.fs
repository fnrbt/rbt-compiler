namespace Rbt.Compiler.Core

// =============================================================================
// Rbt.Compiler.Core.Bce — Natural-Loop Bounds-Check Elimination (BCE)
// =============================================================================
// 100% freestanding (#if RBT -warnaserror clean, zero BCL collections).
// Uses `Dominators.compute` + `Cfg.naturalLoops` to discover canonical affine
// induction variables (`iv = phi(init, iv + step)`) and dominating loop exit
// guards (`iv < limit`, `iv <= limit - 1`, or descending `iv = limit - 1; iv >= 0`),
// then proves redundant array/span bounds checks inside the guarded loop body
// and folds them to constant `true`/`false` (or delegates to an optional custom
// bounds-check rewriter hook, e.g., rewriting checked array loads to unchecked!).
//
// Strict Soundness Guarantees (verified by negative tests!):
//   - NEVER eliminates a check if `init` could be negative (e.g. `i = -1`).
//   - NEVER eliminates `< limit` if loop guard is `<= limit` (off-by-one!).
//   - NEVER eliminates if `limit` is loop-variant (redefined inside the loop).
//   - NEVER eliminates if `iv` can wrap/overflow before exiting the loop.
//   - ONLY applies inside blocks strictly dominated by the guarded loop-body
//     edge (never in blocks reachable along an unguarded path!).
// =============================================================================

/// Proven range fact for an induction variable inside a guarded loop region:
/// `0 <= iv < Limit` (both signed and unsigned when `Limit` is non-negative or
/// proven via unsigned guard).
[<Struct>]
type ProvenIvBound =
    { Iv: VRegId
      Limit: VRegId
      /// Known constant limit if `Limit` is a constant `CInt k` (ValueNone otherwise).
      ConstLimit: int64 voption
      /// True when `0 <= iv < Limit` holds in unsigned comparison (`uint64 iv < uint64 Limit`)
      /// as well as signed comparison (`0 <= iv && iv < Limit`).
      UnsignedSafe: bool
      /// True when the induction variable & loop guard are 32-bit (`0 <= iv < Limit <= 2^31 - 1`),
      /// so 32->64 sign/zero extensions (`(iv << 32) >> 32`, `iv & 0xFFFFFFFF`) are exact identities!
      Is32Bit: bool }

type BceConfig<'CustomOp> =
    { /// Optional hook to rewrite target/frontend custom bounds-checked ops
      /// (e.g., `CheckedArrayGet(arr, iv)` -> `UncheckedArrayGet(arr, iv)`) given
      /// the instruction, a VReg definition lookup, and all proven IV bounds at this block.
      TryRewriteCustom: (SsaInstr<'CustomOp> -> (VRegId -> SsaInstr<'CustomOp> voption) -> ProvenIvBound[] -> SsaInstr<'CustomOp> voption) voption
      /// Optional predicate proving a `VRegId` holds a non-negative 32-bit signed integer
      /// (`0 <= val <= 2^31 - 1`, e.g., an array/string length). Used when a 32-bit loop guard
      /// (`W32 CmpLt`) dominates a 64-bit signed bounds check (`W64 CmpGe`).
      IsNonNegInt32: (VRegId -> (VRegId -> SsaInstr<'CustomOp> voption) -> bool) voption
      /// Optional callback invoked each time BCE eliminates or rewrites a bounds check.
      OnEliminated: (unit -> unit) voption
      /// Maximum number of BCE passes.
      MaxPasses: int }

module Bce =
    let defaultConfig<'CustomOp> : BceConfig<'CustomOp> =
        { TryRewriteCustom = ValueNone
          IsNonNegInt32 = ValueNone
          OnEliminated = ValueNone
          MaxPasses = 2 }

    let private emptyBlocks : BlockId[] = [||]

    let private tryConstInt (defOf: DenseMap<VRegId, SsaInstr<'CustomOp>>) (v: VRegId) : int64 voption =
        match DenseMap.tryGet defOf v with
        | ValueSome ins ->
            match ins.Op with
            | Const (ConstVal.CInt k) -> ValueSome k
            | _ -> ValueNone
        | ValueNone -> ValueNone

    /// Match `stepV = iv + constStep` or `iv - constStep` (64-bit or 32-bit IntBin).
    /// Returns `ValueSome (step, is32Bit)`.
    let private tryMatchIvStep
        (defOf: DenseMap<VRegId, SsaInstr<'CustomOp>>)
        (iv: VRegId)
        (stepV: VRegId) : (int64 * bool) voption =
        let ivIdx = VRegId.index iv
        match DenseMap.tryGet defOf stepV with
        | ValueSome ins when ins.Args.Length = 2 ->
            match ins.Op with
            | Add | IntBin (IntWidth.W64, IntBinOp.Add) ->
                if VRegId.index ins.Args.[0] = ivIdx then
                    match tryConstInt defOf ins.Args.[1] with
                    | ValueSome k -> ValueSome (k, false)
                    | ValueNone -> ValueNone
                elif VRegId.index ins.Args.[1] = ivIdx then
                    match tryConstInt defOf ins.Args.[0] with
                    | ValueSome k -> ValueSome (k, false)
                    | ValueNone -> ValueNone
                else ValueNone
            | IntBin (IntWidth.W32, IntBinOp.Add) ->
                if VRegId.index ins.Args.[0] = ivIdx then
                    match tryConstInt defOf ins.Args.[1] with
                    | ValueSome k -> ValueSome (int64 (int32 k), true)
                    | ValueNone -> ValueNone
                elif VRegId.index ins.Args.[1] = ivIdx then
                    match tryConstInt defOf ins.Args.[0] with
                    | ValueSome k -> ValueSome (int64 (int32 k), true)
                    | ValueNone -> ValueNone
                else ValueNone
            | Sub | IntBin (IntWidth.W64, IntBinOp.Sub) ->
                if VRegId.index ins.Args.[0] = ivIdx then
                    match tryConstInt defOf ins.Args.[1] with
                    | ValueSome k when k <> (-9223372036854775807L - 1L) -> ValueSome (-k, false)
                    | _ -> ValueNone
                else ValueNone
            | IntBin (IntWidth.W32, IntBinOp.Sub) ->
                if VRegId.index ins.Args.[0] = ivIdx then
                    match tryConstInt defOf ins.Args.[1] with
                    | ValueSome k -> ValueSome (-(int64 (int32 k)), true)
                    | ValueNone -> ValueNone
                else ValueNone
            | _ -> ValueNone
        | _ -> ValueNone

    /// Match `upper = baseV - 1` (for F# `for i = 0 to len - 1` loops).
    let private tryMatchSubOne (defOf: DenseMap<VRegId, SsaInstr<'CustomOp>>) (v: VRegId) : VRegId voption =
        match DenseMap.tryGet defOf v with
        | ValueSome ins when ins.Args.Length = 2 ->
            match ins.Op with
            | Sub | IntBin (IntWidth.W64, IntBinOp.Sub) | IntBin (IntWidth.W32, IntBinOp.Sub) ->
                match tryConstInt defOf ins.Args.[1] with
                | ValueSome 1L -> ValueSome ins.Args.[0]
                | _ -> ValueNone
            | Add | IntBin (IntWidth.W64, IntBinOp.Add) | IntBin (IntWidth.W32, IntBinOp.Add) ->
                match tryConstInt defOf ins.Args.[1] with
                | ValueSome -1L -> ValueSome ins.Args.[0]
                | _ ->
                    match tryConstInt defOf ins.Args.[0] with
                    | ValueSome -1L -> ValueSome ins.Args.[1]
                    | _ -> ValueNone
            | _ -> ValueNone
        | _ -> ValueNone

    [<Struct>]
    type private CmpKind =
        | CLt | CLe | CGt | CGe | CULt | CULe | CUGt | CUGe | CNone

    let private classifyCmp (op: CoreOp<'CustomOp>) : CmpKind * bool =
        match op with
        | CmpLt | IntBin (IntWidth.W64, IntBinOp.CmpLt) -> CLt, false
        | CmpLe | IntBin (IntWidth.W64, IntBinOp.CmpLe) -> CLe, false
        | CmpGt | IntBin (IntWidth.W64, IntBinOp.CmpGt) -> CGt, false
        | CmpGe | IntBin (IntWidth.W64, IntBinOp.CmpGe) -> CGe, false
        | UCmpLt | IntBin (IntWidth.W64, IntBinOp.UCmpLt) -> CULt, false
        | UCmpLe | IntBin (IntWidth.W64, IntBinOp.UCmpLe) -> CULe, false
        | UCmpGt | IntBin (IntWidth.W64, IntBinOp.UCmpGt) -> CUGt, false
        | UCmpGe | IntBin (IntWidth.W64, IntBinOp.UCmpGe) -> CUGe, false
        | IntBin (IntWidth.W32, IntBinOp.CmpLt) -> CLt, true
        | IntBin (IntWidth.W32, IntBinOp.CmpLe) -> CLe, true
        | IntBin (IntWidth.W32, IntBinOp.CmpGt) -> CGt, true
        | IntBin (IntWidth.W32, IntBinOp.CmpGe) -> CGe, true
        | IntBin (IntWidth.W32, IntBinOp.UCmpLt) -> CULt, true
        | IntBin (IntWidth.W32, IntBinOp.UCmpLe) -> CULe, true
        | IntBin (IntWidth.W32, IntBinOp.UCmpGt) -> CUGt, true
        | IntBin (IntWidth.W32, IntBinOp.UCmpGe) -> CUGe, true
        | _ -> CNone, false

    let private negateCmp (k: CmpKind) : CmpKind =
        match k with
        | CLt -> CGe | CGe -> CLt
        | CLe -> CGt | CGt -> CLe
        | CULt -> CUGe | CUGe -> CULt
        | CULe -> CUGt | CUGt -> CULe
        | CNone -> CNone

    let private swapCmp (k: CmpKind) : CmpKind =
        match k with
        | CLt -> CGt | CGt -> CLt
        | CLe -> CGe | CGe -> CLe
        | CULt -> CUGt | CUGt -> CULt
        | CULe -> CUGe | CUGe -> CULe
        | CNone -> CNone

    /// Extract normalized comparison `(cmpKind, is32Bit, rhs)` when `iv` is one side of `condV`,
    /// taking `takeTrueArm` into account (false arm negates the comparison).
    let private tryExtractIvGuard
        (defOf: DenseMap<VRegId, SsaInstr<'CustomOp>>)
        (iv: VRegId)
        (condV: VRegId)
        (takeTrueArm: bool) : (CmpKind * bool * VRegId) voption =
        let ivIdx = VRegId.index iv
        let rec unwrap (v: VRegId) (wantTrue: bool) (depth: int) =
            if depth > 4 then ValueNone
            else
                match DenseMap.tryGet defOf v with
                | ValueSome ins ->
                    match ins.Op with
                    | Copy when ins.Args.Length = 1 -> unwrap ins.Args.[0] wantTrue (depth + 1)
                    | BitNot when ins.Args.Length = 1 -> unwrap ins.Args.[0] (not wantTrue) (depth + 1)
                    | _ when ins.Args.Length = 2 ->
                        let ck, is32 = classifyCmp ins.Op
                        if ck = CNone then ValueNone
                        else
                            let eff = if wantTrue then ck else negateCmp ck
                            if VRegId.index ins.Args.[0] = ivIdx then
                                ValueSome (eff, is32, ins.Args.[1])
                            elif VRegId.index ins.Args.[1] = ivIdx then
                                ValueSome (swapCmp eff, is32, ins.Args.[0])
                            else ValueNone
                    | _ -> ValueNone
                | ValueNone -> ValueNone
        unwrap condV takeTrueArm 0

    /// Peel identity extensions on a non-negative 32-bit induction variable (`0 <= iv < 2^31`):
    /// `Copy(x)`, `SExt(W32, x)`, `ZExt(W32, x)`, `(x << 32) >> 32`, `(x << 32) >>> 32`, `x & 0xFFFFFFFF`.
    /// Returns the underlying `VRegId` (or `v` itself if not wrapped).
    let private peelInt32Ext
        (defOf: DenseMap<VRegId, SsaInstr<'CustomOp>>)
        (v: VRegId) : VRegId =
        let mutable cur = v
        let mutable steps = 0
        let mutable running = true
        while running && steps < 6 do
            match DenseMap.tryGet defOf cur with
            | ValueSome ins ->
                match ins.Op with
                | Copy when ins.Args.Length = 1 ->
                    cur <- ins.Args.[0]
                    steps <- steps + 1
                | (SExt 32 | ZExt 32) when ins.Args.Length = 1 ->
                    cur <- ins.Args.[0]
                    steps <- steps + 1
                | (And | IntBin (IntWidth.W64, IntBinOp.And)) when ins.Args.Length = 2 ->
                    match tryConstInt defOf ins.Args.[1] with
                    | ValueSome 0xFFFFFFFFL ->
                        cur <- ins.Args.[0]
                        steps <- steps + 1
                    | _ ->
                        match tryConstInt defOf ins.Args.[0] with
                        | ValueSome 0xFFFFFFFFL ->
                            cur <- ins.Args.[1]
                            steps <- steps + 1
                        | _ -> running <- false
                | (AShr | LShr | IntBin (IntWidth.W64, IntBinOp.AShr) | IntBin (IntWidth.W64, IntBinOp.LShr)) when ins.Args.Length = 2 ->
                    match tryConstInt defOf ins.Args.[1] with
                    | ValueSome 32L ->
                        match DenseMap.tryGet defOf ins.Args.[0] with
                        | ValueSome shIns when shIns.Args.Length = 2 ->
                            match shIns.Op, tryConstInt defOf shIns.Args.[1] with
                            | (Shl | IntBin (IntWidth.W64, IntBinOp.Shl)), ValueSome 32L ->
                                cur <- shIns.Args.[0]
                                steps <- steps + 1
                            | _ -> running <- false
                        | _ -> running <- false
                    | _ -> running <- false
                | _ -> running <- false
            | ValueNone -> running <- false
        cur

    let private isKnownNonNegInt32
        (config: BceConfig<'CustomOp>)
        (defOf: DenseMap<VRegId, SsaInstr<'CustomOp>>)
        (lookupDef: VRegId -> SsaInstr<'CustomOp> voption)
        (v: VRegId) : bool =
        match tryConstInt defOf v with
        | ValueSome k -> k >= 0L && k <= 2147483647L
        | ValueNone ->
            let builtinOk =
                match DenseMap.tryGet defOf v with
                | ValueSome ins ->
                    match ins.Op with
                    | (And | IntBin (IntWidth.W64, IntBinOp.And)) when ins.Args.Length = 2 ->
                        match tryConstInt defOf ins.Args.[1], tryConstInt defOf ins.Args.[0] with
                        | ValueSome m, _ | _, ValueSome m -> m >= 0L && m <= 2147483647L
                        | _ -> false
                    | _ -> false
                | ValueNone -> false
            if builtinOk then true
            else
                match config.IsNonNegInt32 with
                | ValueSome pred -> pred v lookupDef
                | ValueNone -> false

    /// Check if `cond` inside a block can be proven constant given `facts`.
    let private tryFoldCmpWithBounds
        (config: BceConfig<'CustomOp>)
        (defOf: DenseMap<VRegId, SsaInstr<'CustomOp>>)
        (lookupDef: VRegId -> SsaInstr<'CustomOp> voption)
        (facts: ProvenIvBound[])
        (ins: SsaInstr<'CustomOp>) : bool voption =
        if ins.Args.Length <> 2 then ValueNone
        else
            let rawCk, cmpIs32 = classifyCmp ins.Op
            if rawCk = CNone then ValueNone
            else
                let a0 = ins.Args.[0]
                let a1 = ins.Args.[1]
                let a0Idx = VRegId.index a0
                let a1Idx = VRegId.index a1
                let a0Peeled = peelInt32Ext defOf a0
                let a1Peeled = peelInt32Ext defOf a1
                let a0PeeledIdx = VRegId.index a0Peeled
                let a1PeeledIdx = VRegId.index a1Peeled
                let mutable result = ValueNone
                let mutable fi = 0
                while result.IsNone && fi < facts.Length do
                    let f = facts.[fi]
                    let ivIdx = VRegId.index f.Iv
                    let limIdx = VRegId.index f.Limit
                    // Normalize so `iv` (or an exact 32->64 extension of a non-negative 32-bit `iv`) is on the LHS.
                    let ck, rhs, rhsIdx, usedExt =
                        if a0Idx = ivIdx then rawCk, a1, a1Idx, false
                        elif a1Idx = ivIdx then swapCmp rawCk, a0, a0Idx, false
                        elif f.Is32Bit && f.UnsignedSafe && a0PeeledIdx = ivIdx then rawCk, a1, a1Idx, true
                        elif f.Is32Bit && f.UnsignedSafe && a1PeeledIdx = ivIdx then swapCmp rawCk, a0, a0Idx, true
                        else CNone, VRegId.invalid, -1, false
                    // Soundness guard when bridging a 32-bit loop guard to a 64-bit comparison:
                    // - 32-bit comparisons (`cmpIs32`) or unsigned 64-bit comparisons (`CULt`/`CUGe`)
                    //   are always sound for `0 <= uint32(iv) < uint32(limit)`.
                    // - 64-bit signed comparisons (`CLt`/`CGe`) against a 32-bit loop bound require
                    //   `rhs` (the limit) to be non-negative 32-bit (`0 <= rhs <= Int32.MaxValue`)!
                    let widthBridgeSafe (isSignedCmp: bool) =
                        if not f.Is32Bit || cmpIs32 then not usedExt || f.Is32Bit
                        elif not isSignedCmp then true
                        else isKnownNonNegInt32 config defOf lookupDef rhs
                    if ck <> CNone then
                        if rhsIdx = limIdx && limIdx >= 0 then
                            // Comparing `iv` against proven `Limit`
                            match ck with
                            | CLt when widthBridgeSafe true -> result <- ValueSome true
                            | CGe when widthBridgeSafe true -> result <- ValueSome false
                            | CULt when f.UnsignedSafe && widthBridgeSafe false -> result <- ValueSome true
                            | CUGe when f.UnsignedSafe && widthBridgeSafe false -> result <- ValueSome false
                            | _ -> ()
                        else
                            match tryConstInt defOf rhs with
                            | ValueSome k ->
                                // Check against 0 (iv >= 0 is always proven!)
                                if k = 0L && (not f.Is32Bit || cmpIs32 || usedExt) then
                                    match ck with
                                    | CGe -> result <- ValueSome true
                                    | CLt -> result <- ValueSome false
                                    | _ -> ()
                                elif k < 0L && (not f.Is32Bit || cmpIs32 || usedExt) then
                                    match ck with
                                    | CGe | CGt -> result <- ValueSome true
                                    | CLt | CLe -> result <- ValueSome false
                                    | _ -> ()
                                // Also check against constant limit if known
                                if result.IsNone then
                                    match f.ConstLimit with
                                    | ValueSome cLim ->
                                        match ck with
                                        | CLt when cLim <= k && widthBridgeSafe true -> result <- ValueSome true
                                        | CLe when cLim - 1L <= k && widthBridgeSafe true -> result <- ValueSome true
                                        | CGe when cLim <= k && widthBridgeSafe true -> result <- ValueSome false
                                        | CGt when cLim - 1L <= k && widthBridgeSafe true -> result <- ValueSome false
                                        | CULt when f.UnsignedSafe && k >= 0L && uint64 cLim <= uint64 k && widthBridgeSafe false -> result <- ValueSome true
                                        | CUGe when f.UnsignedSafe && k >= 0L && uint64 cLim <= uint64 k && widthBridgeSafe false -> result <- ValueSome false
                                        | _ -> ()
                                    | ValueNone -> ()
                            | ValueNone -> ()
                    fi <- fi + 1
                result

    let private runOnce (config: BceConfig<'CustomOp>) (fn: SsaFunc<'CustomOp>) : SsaFunc<'CustomOp> * bool =
        let cfg = SsaGraph.toCfgView fn
        let dom = Dominators.compute cfg
        let loops = Cfg.naturalLoops cfg dom
        if loops.Length = 0 then fn, false
        else
            let n = fn.BlockCount
            let vCount = fn.VRegCount
            let preds = Cfg.computePreds cfg

            // Build def map across reachable blocks
            let defOf = DenseMap.createForVRegs vCount
            let mutable oi = 0
            while oi < dom.RpoOrder.Length do
                match DenseMap.tryGet fn.Blocks dom.RpoOrder.[oi] with
                | ValueSome blk ->
                    let mutable ii = 0
                    while ii < blk.Instrs.Length do
                        let ins = blk.Instrs.[ii]
                        if VRegId.isValid ins.Dst then
                            DenseMap.set defOf ins.Dst ins
                        ii <- ii + 1
                | ValueNone -> ()
                oi <- oi + 1

            let lookupDef (v: VRegId) = DenseMap.tryGet defOf v

            // Per-block proven bounds accumulated across all enclosing natural loops
            let blockBoundsCap = Array.zeroCreate<int> n
            let blockBoundsLen = Array.zeroCreate<int> n
            let blockBounds = Array.zeroCreate<ProvenIvBound[]> n

            let addBound (bi: int) (b: ProvenIvBound) =
                // Avoid duplicate (Iv, Limit)
                let mutable dup = false
                let mutable k = 0
                let curLen = blockBoundsLen.[bi]
                let curArr = blockBounds.[bi]
                while not dup && k < curLen do
                    if VRegId.index curArr.[k].Iv = VRegId.index b.Iv
                       && VRegId.index curArr.[k].Limit = VRegId.index b.Limit then
                        dup <- true
                    k <- k + 1
                if not dup then
                    if curLen >= blockBoundsCap.[bi] then
                        let nc = if blockBoundsCap.[bi] = 0 then 4 else blockBoundsCap.[bi] * 2
                        let na = Array.zeroCreate<ProvenIvBound> nc
                        let mutable m = 0
                        while m < curLen do
                            na.[m] <- curArr.[m]
                            m <- m + 1
                        blockBounds.[bi] <- na
                        blockBoundsCap.[bi] <- nc
                    blockBounds.[bi].[curLen] <- b
                    blockBoundsLen.[bi] <- curLen + 1

            // Analyze each natural loop for canonical IVs + dominating loop guards
            let mutable li = 0
            while li < loops.Length do
                let loop = loops.[li]
                let header = loop.Header
                // Collect VRegs defined inside loop body (anything NOT in defInLoop is loop-invariant!)
                let defInLoop = DenseBitset.createForVRegs vCount
                let bodyBlocks = Array.zeroCreate<BlockId> dom.RpoOrder.Length
                let mutable bodyLen = 0
                oi <- 0
                while oi < dom.RpoOrder.Length do
                    let bid = dom.RpoOrder.[oi]
                    if DenseBitset.contains loop.Body bid then
                        bodyBlocks.[bodyLen] <- bid
                        bodyLen <- bodyLen + 1
                        match DenseMap.tryGet fn.Blocks bid with
                        | ValueSome blk ->
                            let mutable pk = 0
                            while pk < blk.Phis.Length do
                                if VRegId.isValid blk.Phis.[pk].Result then
                                    DenseBitset.add defInLoop blk.Phis.[pk].Result
                                pk <- pk + 1
                            let mutable ii = 0
                            while ii < blk.Instrs.Length do
                                if VRegId.isValid blk.Instrs.[ii].Dst then
                                    DenseBitset.add defInLoop blk.Instrs.[ii].Dst
                                ii <- ii + 1
                        | ValueNone -> ()
                    oi <- oi + 1

                let isLoopInvariant (v: VRegId) : bool =
                    VRegId.isValid v && not (DenseBitset.contains defInLoop v)

                match DenseMap.tryGet fn.Blocks header with
                | ValueSome hBlk ->
                    // Check header branch terminator for loop guard
                    match hBlk.Term with
                    | Branch (condV, tBlk, fBlk) ->
                        let tIn = DenseBitset.contains loop.Body tBlk
                        let fIn = DenseBitset.contains loop.Body fBlk
                        // Canonical guarded loop: one arm enters loop body, the other exits loop!
                        // And guardedBody must ONLY have `header` as its predecessor so the guard
                        // strictly dominates every path into `guardedBody`!
                        let guardArmOpt =
                            if tIn && not fIn then ValueSome (tBlk, true)
                            elif fIn && not tIn then ValueSome (fBlk, false)
                            else ValueNone
                        match guardArmOpt with
                        | ValueSome (bodyEntry, takeTrueArm) ->
                            // Ensure `bodyEntry` has `header` as its sole reachable predecessor
                            let bPreds = DenseMap.getOr preds bodyEntry emptyBlocks
                            let mutable onlyFromHeader = true
                            let mutable pi = 0
                            while onlyFromHeader && pi < bPreds.Length do
                                let p = bPreds.[pi]
                                if DenseMap.contains dom.RpoRank p && BlockId.index p <> BlockId.index header then
                                    onlyFromHeader <- false
                                pi <- pi + 1

                            if onlyFromHeader then
                                // Inspect every header phi for canonical IV
                                let mutable pk = 0
                                while pk < hBlk.Phis.Length do
                                    let phi = hBlk.Phis.[pk]
                                    let iv = phi.Result
                                    // Separate outside init incoming vs inside latch incoming
                                    let mutable initVal = VRegId.invalid
                                    let mutable initOk = true
                                    let mutable initCount = 0
                                    let mutable latchVal = VRegId.invalid
                                    let mutable latchCount = 0
                                    let mutable k = 0
                                    while k < phi.Incoming.Length do
                                        let inc = phi.Incoming.[k]
                                        if DenseBitset.contains loop.Body inc.Pred then
                                            latchVal <- inc.Value
                                            latchCount <- latchCount + 1
                                        else
                                            if initCount = 0 then initVal <- inc.Value
                                            elif VRegId.index initVal <> VRegId.index inc.Value then initOk <- false
                                            initCount <- initCount + 1
                                        k <- k + 1

                                    if initOk && initCount >= 1 && latchCount = 1 then
                                        match tryMatchIvStep defOf iv latchVal with
                                        | ValueSome (step, is32) when step <> 0L ->
                                            match tryExtractIvGuard defOf iv condV takeTrueArm with
                                            | ValueSome (guardCmp, guardIs32, guardRhs) when isLoopInvariant guardRhs ->
                                                let mutable provenOpt : ProvenIvBound voption = ValueNone
                                                if step > 0L then
                                                    // Ascending IV: require init >= 0
                                                    match tryConstInt defOf initVal with
                                                    | ValueSome initC when initC >= 0L ->
                                                        let maxNoWrap =
                                                            if is32 || guardIs32 then 2147483647L - step
                                                            else 9223372036854775807L - step
                                                        let stepSafe (cLimOpt: int64 voption) =
                                                            if step = 1L then true
                                                            else
                                                                match cLimOpt with
                                                                | ValueSome cl -> cl >= 0L && cl <= maxNoWrap
                                                                | ValueNone -> false
                                                        match guardCmp with
                                                        | CLt ->
                                                            let cLim = tryConstInt defOf guardRhs
                                                            if stepSafe cLim then
                                                                // Since init >= 0 and iv < guardRhs holds on entry to bodyEntry,
                                                                // guardRhs > init >= 0 inside bodyEntry, so unsigned < also holds!
                                                                provenOpt <-
                                                                    ValueSome
                                                                        { Iv = iv
                                                                          Limit = guardRhs
                                                                          ConstLimit = cLim
                                                                          UnsignedSafe = true
                                                                          Is32Bit = is32 || guardIs32 }
                                                        | CULt ->
                                                            let cLim = tryConstInt defOf guardRhs
                                                            if stepSafe cLim then
                                                                // Unsigned iv < guardRhs with init >= 0, step = 1:
                                                                // Note: if guardRhs has sign bit set (negative as signed int64),
                                                                // signed `iv < guardRhs` is FALSE; only prove UnsignedSafe when
                                                                // guardRhs isn't known negative, and for CmpLt only if cLim >= 0!
                                                                match cLim with
                                                                | ValueSome cl when cl >= 0L ->
                                                                    provenOpt <-
                                                                        ValueSome
                                                                            { Iv = iv
                                                                              Limit = guardRhs
                                                                              ConstLimit = cLim
                                                                              UnsignedSafe = true
                                                                              Is32Bit = is32 || guardIs32 }
                                                                | _ -> ()
                                                        | CLe ->
                                                            // Check `iv <= limit - 1` (e.g. `for i = 0 to arr.Length - 1`)!
                                                            match tryMatchSubOne defOf guardRhs with
                                                            | ValueSome actualLimit when isLoopInvariant actualLimit ->
                                                                let cLim = tryConstInt defOf actualLimit
                                                                // Note: for `iv <= actualLimit - 1`, if `actualLimit = Int64.MinValue`,
                                                                // `actualLimit - 1` wraps to `Int64.MaxValue`!
                                                                // When `step = 1` and `init >= 0` and `iv <= actualLimit - 1`,
                                                                // wait: if actualLimit = 0, actualLimit - 1 = -1, guard `0 <= -1` is FALSE!
                                                                // Only unsafe if `actualLimit = MinInt`. Guard against known negative cLim.
                                                                // For dynamic `actualLimit` (e.g. array length >= 0), `actualLimit` is never MinInt.
                                                                let safe =
                                                                    match cLim with
                                                                    | ValueSome cl -> cl > (-9223372036854775807L - 1L) && stepSafe cLim
                                                                    | ValueNone -> step = 1L
                                                                if safe then
                                                                    provenOpt <-
                                                                        ValueSome
                                                                            { Iv = iv
                                                                              Limit = actualLimit
                                                                              ConstLimit = cLim
                                                                              UnsignedSafe = true
                                                                              Is32Bit = is32 || guardIs32 }
                                                            | _ ->
                                                                // Constant upper bound `iv <= C` -> `iv < C + 1`!
                                                                match tryConstInt defOf guardRhs with
                                                                | ValueSome c when c >= 0L && c < maxNoWrap ->
                                                                    provenOpt <-
                                                                        ValueSome
                                                                            { Iv = iv
                                                                              Limit = VRegId.invalid
                                                                              ConstLimit = ValueSome (c + 1L)
                                                                              UnsignedSafe = true
                                                                              Is32Bit = is32 || guardIs32 }
                                                                | _ -> ()
                                                        | _ -> ()
                                                    | _ -> ()
                                                elif step = -1L then
                                                    // Descending IV: `init = limit - 1`, `step = -1`, guard `iv >= 0` (or `iv > -1`)!
                                                    let guardNonNeg =
                                                        match guardCmp, tryConstInt defOf guardRhs with
                                                        | CGe, ValueSome 0L -> true
                                                        | CGt, ValueSome -1L -> true
                                                        | _ -> false
                                                    if guardNonNeg then
                                                        match tryMatchSubOne defOf initVal with
                                                        | ValueSome actualLimit when isLoopInvariant actualLimit ->
                                                            // `iv` starts at `limit - 1`, steps by `-1`, guarded `iv >= 0`:
                                                            // Therefore `0 <= iv <= limit - 1 < limit`!
                                                            let cLim = tryConstInt defOf actualLimit
                                                            provenOpt <-
                                                                ValueSome
                                                                    { Iv = iv
                                                                      Limit = actualLimit
                                                                      ConstLimit = cLim
                                                                      UnsignedSafe = true
                                                                      Is32Bit = is32 || guardIs32 }
                                                        | _ -> ()

                                                match provenOpt with
                                                | ValueSome bound ->
                                                    // Propagate proven bound to EVERY block in `loop.Body` dominated by `bodyEntry`!
                                                    let mutable bi = 0
                                                    while bi < bodyLen do
                                                        let b = bodyBlocks.[bi]
                                                        if Dominators.dominates dom bodyEntry b then
                                                            addBound (BlockId.index b) bound
                                                        bi <- bi + 1
                                                | ValueNone -> ()
                                            | _ -> ()
                                        | _ -> ()
                                    pk <- pk + 1
                        | ValueNone -> ()
                    | _ -> ()
                | ValueNone -> ()
                li <- li + 1

            // Rewrite redundant bounds checks in blocks with proven bounds!
            let outBlocks = DenseMap.createForBlocks n
            let mutable changed = false
            oi <- 0
            while oi < dom.RpoOrder.Length do
                let bid = dom.RpoOrder.[oi]
                let bi = BlockId.index bid
                match DenseMap.tryGet fn.Blocks bid with
                | ValueSome blk ->
                    let bLen = blockBoundsLen.[bi]
                    if bLen = 0 then
                        DenseMap.set outBlocks bid blk
                    else
                        let facts = Array.zeroCreate<ProvenIvBound> bLen
                        let mutable k = 0
                        while k < bLen do
                            facts.[k] <- blockBounds.[bi].[k]
                            k <- k + 1

                        let newInstrs = Array.zeroCreate<SsaInstr<'CustomOp>> blk.Instrs.Length
                        let mutable blkChanged = false
                        let mutable ii = 0
                        while ii < blk.Instrs.Length do
                            let ins = blk.Instrs.[ii]
                            match tryFoldCmpWithBounds config defOf lookupDef facts ins with
                            | ValueSome constBool ->
                                newInstrs.[ii] <-
                                    { ins with
                                        Op = Const (ConstVal.CBool constBool)
                                        Args = [||]
                                        Effect = Pure }
                                match config.OnEliminated with
                                | ValueSome cb -> cb ()
                                | ValueNone -> ()
                                blkChanged <- true
                                changed <- true
                            | ValueNone ->
                                match config.TryRewriteCustom with
                                | ValueSome rewriter ->
                                    match rewriter ins lookupDef facts with
                                    | ValueSome rewritten ->
                                        newInstrs.[ii] <- rewritten
                                        match config.OnEliminated with
                                        | ValueSome cb -> cb ()
                                        | ValueNone -> ()
                                        blkChanged <- true
                                        changed <- true
                                    | ValueNone -> newInstrs.[ii] <- ins
                                | ValueNone -> newInstrs.[ii] <- ins
                            ii <- ii + 1

                        if blkChanged then
                            DenseMap.set outBlocks bid { blk with Instrs = newInstrs }
                        else
                            DenseMap.set outBlocks bid blk
                | ValueNone -> ()
                oi <- oi + 1

            if changed then { fn with Blocks = outBlocks }, true
            else fn, false

    /// Run Loop Bounds-Check Elimination with explicit config.
    let runWithConfig (config: BceConfig<'CustomOp>) (fn: SsaFunc<'CustomOp>) : SsaFunc<'CustomOp> =
        let limit = if config.MaxPasses < 1 then 1 else config.MaxPasses
        let mutable cur = fn
        let mutable iter = 0
        let mutable running = true
        while running && iter < limit do
            let next, ch = runOnce config cur
            cur <- next
            if not ch then running <- false
            iter <- iter + 1
        cur

    /// Run Loop Bounds-Check Elimination with default config.
    let run (fn: SsaFunc<'CustomOp>) : SsaFunc<'CustomOp> =
        runWithConfig defaultConfig fn
