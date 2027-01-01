namespace Rbt.Compiler.Llvm

// =============================================================================
// Rbt.Compiler.Llvm.LlvmCodeGen — Native Code Generation via Rbt.Compiler.Core
//                                 (Liveness + RegAlloc) & Js.Asm.Masm / AotObject
// =============================================================================
// 100% pure freestanding F# (#if RBT clean, zero BCL-only deps).
// Compiles LoweredModule (optimized SsaFunc<LlvmCoreOp>) straight into a
// relocatable Js.Asm.AotObject.AotModule (x86_64, ARM64, PPC64-BE, PPC32-BE).
// =============================================================================

open System
open System.Collections.Generic
open Rbt.Compiler.Core
open Js.Asm
open Js.Asm.Machine
open Js.Asm.BackendInterface
open Js.Asm.Masm
open Js.Asm.AotObject
open Rbt.Compiler.Llvm.LlvmCompat
open Rbt.Compiler.Llvm.LlvmOpcodes

module LlvmCodeGen =

    // =========================================================================
    // 1. Register Pools & Home Locations (Target-Neutral Abstract Registers)
    // =========================================================================
    // Reserved GP scratch (never allocated): R0 (RAX), R10, R11.
    // Reserved FP scratch (never allocated): F13, F14, F15.
    // Disjoint RegAlloc classes (for RegAlloc.colorBitset):
    //   Class 0: GP non-call-crossing (caller-saved) = [R8; R9; R6; R7; R1; R2]
    //   Class 1: GP call-crossing (callee-saved)     = [R3; R12; R13; R14; R15]
    //   Class 2: FP non-call-crossing (caller-saved) = [F0..F12] (PhysReg 16..28)
    //   Class 3: FP call-crossing                    = [] (spilled to stack)

    let private gpScratch0 = Reg.R0
    let private gpScratch1 = Reg.R10
    let private gpScratch2 = Reg.R11

    let private fpScratch0 = FReg.F13
    let private fpScratch1 = FReg.F14
    let private fpScratch2 = FReg.F15

    let private gpCallerPool : Reg[] = [| Reg.R8; Reg.R9; Reg.R6; Reg.R7; Reg.R1; Reg.R2 |]
    let private gpCalleePool : Reg[] = [| Reg.R3; Reg.R12; Reg.R13; Reg.R14; Reg.R15 |]
    let private fpCallerPool : FReg[] =
        [| FReg.F0; FReg.F1; FReg.F2; FReg.F3; FReg.F4; FReg.F5; FReg.F6
           FReg.F7; FReg.F8; FReg.F9; FReg.F10; FReg.F11; FReg.F12 |]

    let private regClassPools : PhysReg[][] =
        [| gpCallerPool |> Array.map (fun r -> PhysReg.ofIndex (int r))
           gpCalleePool |> Array.map (fun r -> PhysReg.ofIndex (int r))
           fpCallerPool |> Array.map (fun f -> PhysReg.ofIndex (16 + int f))
           [||] |]

    [<Struct>]
    type private Home =
        | HGp of reg: Reg
        | HFp of freg: FReg * isF64: bool
        | HSpill of fpDisp: int * isFloat: bool * isF64: bool

    // =========================================================================
    // 2. Critical-Edge Splitting (Ensures All Phi Predecessors End in Jump)
    // =========================================================================

    let private splitCriticalEdges (fn: SsaFunc<LlvmCoreOp>) : SsaFunc<LlvmCoreOp> =
        let cfg = SsaGraph.toCfgView fn
        let rpo = Cfg.rpo cfg
        let n0 = fn.BlockCount
        let blocks = ResizeArray<SsaBlock<LlvmCoreOp>>(n0 + 8)
        for b = 0 to n0 - 1 do
            match DenseMap.tryGet fn.Blocks (BlockId.ofIndex b) with
            | ValueSome blk -> blocks.Add blk
            | ValueNone ->
                blocks.Add { Id = BlockId.ofIndex b; Phis = [||]; Instrs = [||]; Term = Unreachable }

        // Rewrite map for phi incoming preds: (oldPred, succ) -> newPred
        let predRewrite = Dictionary<struct (int * int), int>()
        for oi = 0 to rpo.Length - 1 do
            let bi = BlockId.index rpo.[oi]
            let blk = blocks.[bi]
            match blk.Term with
            | Branch(cond, tBid, fBid) ->
                let ti = BlockId.index tBid
                let fi = BlockId.index fBid
                let splitTarget (targetIdx: int) : BlockId =
                    if targetIdx >= 0 && targetIdx < blocks.Count && blocks.[targetIdx].Phis.Length > 0 then
                        let newId = blocks.Count
                        blocks.Add
                            { Id = BlockId.ofIndex newId
                              Phis = [||]
                              Instrs = [||]
                              Term = Jump (BlockId.ofIndex targetIdx) }
                        predRewrite.[struct (bi, targetIdx)] <- newId
                        BlockId.ofIndex newId
                    else
                        BlockId.ofIndex targetIdx
                if ti = fi then
                    blocks.[bi] <- { blk with Term = Jump tBid }
                else
                    let nt = splitTarget ti
                    let nf = splitTarget fi
                    if BlockId.index nt <> ti || BlockId.index nf <> fi then
                        blocks.[bi] <- { blk with Term = Branch(cond, nt, nf) }
            | _ -> ()

        if predRewrite.Count > 0 then
            for bi = 0 to n0 - 1 do
                let blk = blocks.[bi]
                if blk.Phis.Length > 0 then
                    let newPhis = Array.zeroCreate<SsaPhi> blk.Phis.Length
                    for pi = 0 to blk.Phis.Length - 1 do
                        let phi = blk.Phis.[pi]
                        let newInc = Array.zeroCreate<PhiIncoming> phi.Incoming.Length
                        for k = 0 to phi.Incoming.Length - 1 do
                            let inc = phi.Incoming.[k]
                            match predRewrite.TryGetValue(struct (BlockId.index inc.Pred, bi)) with
                            | true, np -> newInc.[k] <- { Pred = BlockId.ofIndex np; Value = inc.Value }
                            | _ -> newInc.[k] <- inc
                        newPhis.[pi] <- { phi with Incoming = newInc }
                    blocks.[bi] <- { blk with Phis = newPhis }

        let newMap = DenseMap.createForBlocks blocks.Count
        for i = 0 to blocks.Count - 1 do
            DenseMap.set newMap (BlockId.ofIndex i) blocks.[i]
        { fn with BlockCount = blocks.Count; Blocks = newMap }

    // =========================================================================
    // 3. Liveness, Call-Crossing Detection & Core RegAlloc
    // =========================================================================

    let private clobbersCallerSaved (op: CoreOp<LlvmCoreOp>) : bool =
        match op with
        | Call _ -> true
        | Custom (DirectCall _ | IndirectCall _) -> true
        | Custom (Intrinsic (IntrinMemcpy | IntrinMemset | IntrinMemmove)) -> true
        | _ -> false

    let private allocateFunction (fn: SsaFunc<LlvmCoreOp>) (stackSlots: StackSlotInfo[]) =
        let cfg = SsaGraph.toCfgView fn
        let rpo = Cfg.rpo cfg
        let n = fn.BlockCount
        let vCount = fn.VRegCount
        let regClasses = SsaGraph.collectRegClasses fn
        let liveOut = SsaGraph.computeSsaLiveOut fn
        let emptyV = DenseBitset.createForVRegs vCount

        // Assign linear program points across RPO blocks
        let blkStart = Array.create n -1
        let blkEnd = Array.create n -1
        let callPoints = ResizeArray<int>()
        let mutable curPos = 0

        // Point 0 is function entry (params defined at 0)
        curPos <- 1
        for oi = 0 to rpo.Length - 1 do
            let bi = BlockId.index rpo.[oi]
            blkStart.[bi] <- curPos
            curPos <- curPos + 1 // phi defs sit at blkStart.[bi]
            match DenseMap.tryGet fn.Blocks (BlockId.ofIndex bi) with
            | ValueSome blk ->
                for ii = 0 to blk.Instrs.Length - 1 do
                    let ins = blk.Instrs.[ii]
                    if clobbersCallerSaved ins.Op then
                        callPoints.Add curPos
                    curPos <- curPos + 1
                curPos <- curPos + 1 // terminator / edge copies sit at blkEnd.[bi] - 1
            | ValueNone -> ()
            blkEnd.[bi] <- curPos

        // Track [startPos, endPos) for every VReg
        let vStart = Array.create vCount Int32.MaxValue
        let vEnd = Array.create vCount -1
        let extend (vr: VRegId) (p0: int) (p1: int) =
            let vi = VRegId.index vr
            if vi >= 0 && vi < vCount then
                if p0 < vStart.[vi] then vStart.[vi] <- p0
                if p1 > vEnd.[vi] then vEnd.[vi] <- p1

        // Params live from entry point 0
        for p in fn.Params do extend p 0 1

        // Walk blocks to extend intervals from defs, uses, and LiveOut
        for oi = 0 to rpo.Length - 1 do
            let bid = rpo.[oi]
            let bi = BlockId.index bid
            let bs = blkStart.[bi]
            let be = blkEnd.[bi]
            match DenseMap.tryGet fn.Blocks bid with
            | ValueSome blk ->
                for phi in blk.Phis do
                    if VRegId.isValid phi.Result then
                        extend phi.Result bs (bs + 1)
                let mutable pos = bs + 1
                for ii = 0 to blk.Instrs.Length - 1 do
                    let ins = blk.Instrs.[ii]
                    for a in ins.Args do
                        if VRegId.isValid a then extend a pos (pos + 1)
                    if VRegId.isValid ins.Dst then
                        extend ins.Dst pos (pos + 1)
                    pos <- pos + 1
                match blk.Term with
                | Branch(c, _, _) when VRegId.isValid c -> extend c pos (pos + 1)
                | Return(ValueSome v) when VRegId.isValid v -> extend v pos (pos + 1)
                | _ -> ()

                // Every VReg in LiveOut[bid] is live through the entire block end `be`
                let lOut = DenseMap.getOr liveOut bid emptyV
                for vi = 0 to vCount - 1 do
                    let vr = VRegId.ofIndex vi
                    if DenseBitset.contains lOut vr then
                        extend vr bs be

                // Every VReg live-out of a predecessor of `bid` is live-in at `bs`
                match blk.Term with
                | Jump succBid ->
                    let sIdx = BlockId.index succBid
                    if sIdx >= 0 && sIdx < n && blkStart.[sIdx] >= 0 then
                        match DenseMap.tryGet fn.Blocks succBid with
                        | ValueSome sBlk ->
                            for phi in sBlk.Phis do
                                for inc in phi.Incoming do
                                    if BlockId.index inc.Pred = bi && VRegId.isValid inc.Value then
                                        extend inc.Value bs be
                        | ValueNone -> ()
                | _ -> ()
            | ValueNone -> ()

        // Determine call-crossing VRegs (strictly live across a call point: start < callPos && callPos < end)
        let crossesCall = Array.zeroCreate<bool> vCount
        for cp in callPoints do
            for vi = 0 to vCount - 1 do
                if vStart.[vi] < cp && cp < vEnd.[vi] then
                    crossesCall.[vi] <- true

        // Build DenseMap<VRegId, LiveRange> for Rbt.Compiler.Core.RegAlloc.colorBitset
        let ranges = DenseMap.createForVRegs vCount
        for vi = 0 to vCount - 1 do
            if vEnd.[vi] > vStart.[vi] then
                let vr = VRegId.ofIndex vi
                let baseRc = DenseMap.getOr regClasses vr LlvmRegClass.Int
                let allocCls =
                    if baseRc = LlvmRegClass.Int then
                        if crossesCall.[vi] then 1 else 0
                    else
                        if crossesCall.[vi] then 3 else 2
                DenseMap.set ranges vr
                    { VReg = vr
                      Start = InstrId.ofIndex vStart.[vi]
                      End = InstrId.ofIndex vEnd.[vi]
                      RegClass = allocCls }

        let precolored = DenseMap.createForVRegs vCount
        let colorRes = RegAlloc.colorBitset vCount ranges regClassPools precolored

        // Collect used callee-saved GP registers
        let usedCallee = ResizeArray<Reg>()
        for r in gpCalleePool do
            if DenseBitset.contains colorRes.UsedRegs (PhysReg.ofIndex (int r)) then
                usedCallee.Add r
        let usedCalleeList = List.ofSeq usedCallee
        let savedBytes = Abi.pushSize usedCalleeList.Length

        // Lay out spill slots and alloca stack slots below [FP - savedBytes]
        let mutable curOff = savedBytes
        let spillCount = colorRes.SpillCount
        let spillBase = curOff
        curOff <- curOff + spillCount * 8

        let allocaDisps = Array.zeroCreate<int> stackSlots.Length
        for i = 0 to stackSlots.Length - 1 do
            let s = stackSlots.[i]
            let al = max 8 s.Align
            let sz = max 8 s.ByteSize
            curOff <- curOff + sz
            let rem = curOff % al
            if rem <> 0 then curOff <- curOff + (al - rem)
            allocaDisps.[i] <- -curOff

        // Round total frame (savedBytes + localFrameBytes) up to 16-byte stack alignment
        let totalAligned =
            let r = curOff % 16
            if r = 0 then curOff else curOff + (16 - r)
        let localFrameBytes = totalAligned - savedBytes

        // Build Home[] table per VReg
        let homes = Array.zeroCreate<Home> vCount
        for vi = 0 to vCount - 1 do
            let vr = VRegId.ofIndex vi
            let baseRc = DenseMap.getOr regClasses vr LlvmRegClass.Int
            let isF = baseRc <> LlvmRegClass.Int
            let isF64 = baseRc = LlvmRegClass.F64
            match DenseMap.tryGet colorRes.Allocations vr with
            | ValueSome (Allocation.Reg pr) ->
                let pi = PhysReg.index pr
                if pi >= 16 then
                    homes.[vi] <- HFp(enum<FReg> (pi - 16), isF64)
                else
                    homes.[vi] <- HGp(enum<Reg> pi)
            | ValueSome (Allocation.Spill ss) ->
                let si = SpillSlot.index ss
                homes.[vi] <- HSpill(-(spillBase + (si + 1) * 8), isF, isF64)
            | ValueNone ->
                homes.[vi] <- HGp gpScratch0

        let hasDynAlloca =
            let mutable found = false
            for oi = 0 to rpo.Length - 1 do
                match DenseMap.tryGet fn.Blocks rpo.[oi] with
                | ValueSome blk ->
                    for ins in blk.Instrs do
                        match ins.Op with
                        | Custom (DynAlloca _) -> found <- true
                        | _ -> ()
                | ValueNone -> ()
            found

        rpo, homes, regClasses, usedCalleeList, savedBytes, localFrameBytes, allocaDisps, hasDynAlloca

    // =========================================================================
    // 4. Parallel-Copy Emitter (Cycle-Safe for Prologue, Calls & Phis!)
    // =========================================================================

    [<Struct>]
    type private CopyLoc =
        | LocGpReg of r: Reg
        | LocFpReg of f: FReg * isF64: bool
        | LocMem of baseReg: Reg * disp: int * isFloat: bool * isF64: bool

    let private sameLoc (a: CopyLoc) (b: CopyLoc) : bool =
        match a, b with
        | LocGpReg x, LocGpReg y -> x = y
        | LocFpReg(x, _), LocFpReg(y, _) -> x = y
        | LocMem(bx, dx, _, _), LocMem(by, dy, _, _) -> bx = by && dx = dy
        | _ -> false

    let private emitMoveLoc (a: Asm) (dst: CopyLoc) (src: CopyLoc) =
        if not (sameLoc dst src) then
            match dst, src with
            | LocGpReg dr, LocGpReg sr -> a.Mov(W64, dr, sr)
            | LocGpReg dr, LocMem(br, d, _, _) -> a.Load(W64, false, dr, Mem.at br d)
            | LocMem(br, d, _, _), LocGpReg sr -> a.Store(W64, Mem.at br d, sr)
            | LocMem(dbr, dd, false, _), LocMem(sbr, sd, false, _) ->
                a.Load(W64, false, gpScratch0, Mem.at sbr sd)
                a.Store(W64, Mem.at dbr dd, gpScratch0)
            | LocFpReg(df, d64), LocFpReg(sf, _) ->
                a.Emit(Masm.fMov (if d64 then Double else Single) df sf)
            | LocFpReg(df, d64), LocMem(br, d, _, _) ->
                a.Emit(Masm.fLoad (if d64 then Double else Single) df (Mem.at br d))
            | LocMem(br, d, _, d64), LocFpReg(sf, _) ->
                a.Emit(Masm.fStore (if d64 then Double else Single) (Mem.at br d) sf)
            | LocMem(dbr, dd, true, d64), LocMem(sbr, sd, true, _) ->
                let prec = if d64 then Double else Single
                a.Emit(Masm.fLoad prec fpScratch0 (Mem.at sbr sd))
                a.Emit(Masm.fStore prec (Mem.at dbr dd) fpScratch0)
            | LocGpReg dr, LocFpReg(sf, s64) ->
                a.Emit(Masm.fBitsToReg (if s64 then Double else Single) dr sf)
            | LocFpReg(df, d64), LocGpReg sr ->
                a.Emit(Masm.regToFBits (if d64 then Double else Single) df sr)
            | LocMem(dbr, dd, false, _), LocMem(sbr, sd, true, _)
            | LocMem(dbr, dd, true, _), LocMem(sbr, sd, false, _) ->
                a.Load(W64, false, gpScratch0, Mem.at sbr sd)
                a.Store(W64, Mem.at dbr dd, gpScratch0)

    /// Execute `[(dst_0, src_0); ...]` simultaneously without clobbering any source
    /// before it is read (handles swaps, arbitrary cycles, reg<->mem, mem<->mem).
    let private emitParallelCopy (a: Asm) (pairs: ResizeArray<CopyLoc * CopyLoc>) =
        let pending = ResizeArray<CopyLoc * CopyLoc>(pairs.Count)
        for i = 0 to pairs.Count - 1 do
            let d, s = pairs.[i]
            if not (sameLoc d s) then pending.Add(d, s)

        while pending.Count > 0 do
            // Find an entry whose dst is not used as src by any remaining entry
            let mutable readyIdx = -1
            let mutable i = 0
            while readyIdx < 0 && i < pending.Count do
                let dst, _ = pending.[i]
                let mutable blocked = false
                let mutable j = 0
                while not blocked && j < pending.Count do
                    if sameLoc dst (snd pending.[j]) then blocked <- true
                    j <- j + 1
                if not blocked then readyIdx <- i
                i <- i + 1

            if readyIdx >= 0 then
                let dst, src = pending.[readyIdx]
                emitMoveLoc a dst src
                pending.RemoveAt readyIdx
            else
                // Cycle! Break it by saving pending.[0]'s src into a dedicated scratch reg
                let _, src0 = pending.[0]
                let tmp =
                    match src0 with
                    | LocFpReg(_, is64) | LocMem(_, _, true, is64) -> LocFpReg(fpScratch2, is64)
                    | _ -> LocGpReg gpScratch2
                emitMoveLoc a tmp src0
                for k = 0 to pending.Count - 1 do
                    let d, s = pending.[k]
                    if sameLoc s src0 then pending.[k] <- (d, tmp)

    // =========================================================================
    // 5. Per-Function Native Code Emission
    // =========================================================================

    let private homeToCopyLoc (h: Home) : CopyLoc =
        match h with
        | HGp r -> LocGpReg r
        | HFp(f, is64) -> LocFpReg(f, is64)
        | HSpill(disp, isF, is64) -> LocMem(Reg.FP, disp, isF, is64)

    let private widthForBytes (bytes: int) : Width =
        match bytes with
        | 1 -> W8
        | 2 -> W16
        | 4 -> W32
        | _ -> W64

    let private icmpToMasmCmp (pred: int) : Cmp =
        match pred with
        | ICmpEQ -> Eq
        | ICmpNE -> Ne
        | ICmpUGT -> GtU
        | ICmpUGE -> GeU
        | ICmpULT -> LtU
        | ICmpULE -> LeU
        | ICmpSGT -> Gt
        | ICmpSGE -> Ge
        | ICmpSLT -> Lt
        | ICmpSLE -> Le
        | _ -> Eq

    let private isSignedICmp (pred: int) : bool =
        pred = ICmpSGT || pred = ICmpSGE || pred = ICmpSLT || pred = ICmpSLE

    let private emitMaskToBits (a: Asm) (bits: int) (reg: Reg) =
        if bits = 1 then
            a.Alu(And, W32, reg, reg, Imm 1L)
        elif bits = 8 then
            a.Emit(Masm.extend false W8 reg reg)
        elif bits = 16 then
            a.Emit(Masm.extend false W16 reg reg)
        elif bits = 32 then
            a.Mov(W32, reg, reg)
        elif bits > 0 && bits < 32 then
            a.Alu(And, W32, reg, reg, Imm ((1L <<< bits) - 1L))
        elif bits > 32 && bits < 64 then
            a.Alu(And, W64, reg, reg, Imm ((1L <<< bits) - 1L))

    let private emitSignExtendFromBits (a: Asm) (bits: int) (dst: Reg) (src: Reg) =
        if bits = 8 then
            a.Emit(Masm.extend true W8 dst src)
        elif bits = 16 then
            a.Emit(Masm.extend true W16 dst src)
        elif bits = 32 then
            a.Emit(Masm.extend true W32 dst src)
        elif bits >= 64 then
            if dst <> src then a.Mov(W64, dst, src)
        else
            let sh = int64 (64 - bits)
            a.Alu(Shl, W64, dst, src, Imm sh)
            a.Alu(Sar, W64, dst, dst, Imm sh)

    let private emitFunction
        (lm: LoweredModule)
        (lf: LoweredFunc)
        (a: Asm)
        (definedFuncLabels: Dictionary<int, Label>)
        (relocs: ResizeArray<SymbolReloc>) =
        let ssa = splitCriticalEdges lf.Ssa
        if ssa.BlockCount = 0 then ()
        else
            let rpo, homes, regClasses, usedCallee, savedBytes, localFrameBytes, allocaDisps, hasDynAlloca =
                allocateFunction ssa lf.StackSlots

            let homeOf (v: VRegId) : Home =
                let vi = VRegId.index v
                if vi >= 0 && vi < homes.Length then homes.[vi]
                else HGp gpScratch0

            let loadGp (v: VRegId) (scratch: Reg) : Reg =
                match homeOf v with
                | HGp r -> r
                | HSpill(disp, _, _) ->
                    a.Load(W64, false, scratch, Mem.at Reg.FP disp)
                    scratch
                | HFp(f, is64) ->
                    a.Emit(Masm.fBitsToReg (if is64 then Double else Single) scratch f)
                    scratch

            let loadGpInto (v: VRegId) (dst: Reg) =
                match homeOf v with
                | HGp r -> if r <> dst then a.Mov(W64, dst, r)
                | HSpill(disp, _, _) -> a.Load(W64, false, dst, Mem.at Reg.FP disp)
                | HFp(f, is64) -> a.Emit(Masm.fBitsToReg (if is64 then Double else Single) dst f)

            let storeGp (dstV: VRegId) (srcReg: Reg) =
                if VRegId.isValid dstV then
                    match homeOf dstV with
                    | HGp r -> if r <> srcReg then a.Mov(W64, r, srcReg)
                    | HSpill(disp, _, _) -> a.Store(W64, Mem.at Reg.FP disp, srcReg)
                    | HFp(f, is64) -> a.Emit(Masm.regToFBits (if is64 then Double else Single) f srcReg)

            let gpDstReg (dstV: VRegId) : Reg =
                match homeOf dstV with
                | HGp r -> r
                | _ -> gpScratch0

            let finishGp (dstV: VRegId) (r: Reg) =
                match homeOf dstV with
                | HGp hr when hr = r -> ()
                | _ -> storeGp dstV r

            let loadFp (v: VRegId) (isF64: bool) (scratch: FReg) : FReg =
                let prec = if isF64 then Double else Single
                match homeOf v with
                | HFp(f, _) -> f
                | HSpill(disp, _, _) ->
                    a.Emit(Masm.fLoad prec scratch (Mem.at Reg.FP disp))
                    scratch
                | HGp r ->
                    a.Emit(Masm.regToFBits prec scratch r)
                    scratch

            let storeFp (dstV: VRegId) (isF64: bool) (srcF: FReg) =
                if VRegId.isValid dstV then
                    let prec = if isF64 then Double else Single
                    match homeOf dstV with
                    | HFp(f, _) -> if f <> srcF then a.Emit(Masm.fMov prec f srcF)
                    | HSpill(disp, _, _) -> a.Emit(Masm.fStore prec (Mem.at Reg.FP disp) srcF)
                    | HGp r -> a.Emit(Masm.fBitsToReg prec r srcF)

            let fpDstReg (dstV: VRegId) : FReg =
                match homeOf dstV with
                | HFp(f, _) -> f
                | _ -> fpScratch0

            let finishFp (dstV: VRegId) (isF64: bool) (f: FReg) =
                match homeOf dstV with
                | HFp(hf, _) when hf = f -> ()
                | _ -> storeFp dstV isF64 f

            let emitAbs64Reloc (dst: Reg) (symName: string) (addend: int64) =
                let startOff = a.Position
                let bytes, site = (Masm.current ()).MovImm64Fixed(dst, 0UL)
                a.Emit bytes
                relocs.Add
                    { Offset = startOff
                      Site = { site with Pos = startOff + site.Pos }
                      Kind = Abs64
                      Symbol = symName
                      Addend = addend }

            let emitCallRelReloc (symName: string) =
                let startOff = a.Position
                let bytes, site = (Masm.current ()).CallRel()
                a.Emit bytes
                relocs.Add
                    { Offset = startOff
                      Site = { site with Pos = startOff + site.Pos }
                      Kind = CallRel
                      Symbol = symName
                      Addend = 0L }

            // ---- Prologue ----
            a.Emit(Masm.enterFrame ())
            if not usedCallee.IsEmpty then
                a.Emit(Masm.push usedCallee)
            if localFrameBytes > 0 then
                a.Emit(Masm.adjustSp (-localFrameBytes))

            // Move incoming SysV ABI parameters to their allocated homes (parallel-copy safe!)
            let abi = Abi.current ()
            let gpParamMoves = ResizeArray<CopyLoc * CopyLoc>()
            let fpParamMoves = ResizeArray<CopyLoc * CopyLoc>()
            let stackParamLoads = ResizeArray<int * VRegId * LlvmValKind>()
            let mutable gpIdx = 0
            let mutable fpIdx = 0
            let mutable stIdx = 0
            for i = 0 to ssa.Params.Length - 1 do
                let pvr = ssa.Params.[i]
                let pk = if i < lf.ParamKinds.Length then lf.ParamKinds.[i] else VKInt 64
                let dstLoc = homeToCopyLoc (homeOf pvr)
                match pk with
                | VKF32 | VKF64 ->
                    if fpIdx < abi.FArgs.Length then
                        fpParamMoves.Add(dstLoc, LocFpReg(abi.FArgs.[fpIdx], pk = VKF64))
                        fpIdx <- fpIdx + 1
                    else
                        stackParamLoads.Add(stIdx, pvr, pk)
                        stIdx <- stIdx + 1
                | _ ->
                    if gpIdx < abi.Args.Length then
                        gpParamMoves.Add(dstLoc, LocGpReg abi.Args.[gpIdx])
                        gpIdx <- gpIdx + 1
                    else
                        stackParamLoads.Add(stIdx, pvr, pk)
                        stIdx <- stIdx + 1

            emitParallelCopy a gpParamMoves
            emitParallelCopy a fpParamMoves
            for (si, pvr, pk) in stackParamLoads do
                let disp = 16 + si * 8
                match pk with
                | VKF32 ->
                    let d = fpDstReg pvr
                    a.Emit(Masm.fLoad Single d (Mem.at Reg.FP disp))
                    finishFp pvr false d
                | VKF64 ->
                    let d = fpDstReg pvr
                    a.Emit(Masm.fLoad Double d (Mem.at Reg.FP disp))
                    finishFp pvr true d
                | _ ->
                    let d = gpDstReg pvr
                    a.Load(W64, false, d, Mem.at Reg.FP disp)
                    finishGp pvr d

            // Allocate labels for every block
            let blockLabels = Array.init ssa.BlockCount (fun _ -> a.NewLabel())

            let emitEpilogue () =
                if hasDynAlloca then
                    a.Mov(W64, Reg.SP, Reg.FP)
                    if savedBytes > 0 then
                        a.Emit(Masm.adjustSp (-savedBytes))
                elif localFrameBytes > 0 then
                    a.Emit(Masm.adjustSp localFrameBytes)
                if not usedCallee.IsEmpty then
                    a.Emit(Masm.pop usedCallee)
                a.Emit(Masm.leaveFrame ())
                a.Emit(Masm.ret ())

            let emitFCmp (isF64: bool) (pred: int) (dstV: VRegId) (lhsV: VRegId) (rhsV: VRegId) =
                let prec = if isF64 then Double else Single
                let lfReg = loadFp lhsV isF64 fpScratch0
                let rfReg = loadFp rhsV isF64 fpScratch1
                let d = gpDstReg dstV
                match pred with
                | FCmpFalse -> a.MovImm(W32, d, 0L)
                | FCmpTrue -> a.MovImm(W32, d, 1L)
                | FCmpORD -> a.Emit(Masm.setCond (CFloat(FOrdered, prec, lfReg, rfReg)) d)
                | FCmpUNO -> a.Emit(Masm.setCond (CFloat(FUnordered, prec, lfReg, rfReg)) d)
                | FCmpOEQ -> a.Emit(Masm.setCond (CFloat(FEq, prec, lfReg, rfReg)) d)
                | FCmpOLT -> a.Emit(Masm.setCond (CFloat(FLt, prec, lfReg, rfReg)) d)
                | FCmpOLE -> a.Emit(Masm.setCond (CFloat(FLe, prec, lfReg, rfReg)) d)
                | FCmpOGT -> a.Emit(Masm.setCond (CFloat(FGt, prec, lfReg, rfReg)) d)
                | FCmpOGE -> a.Emit(Masm.setCond (CFloat(FGe, prec, lfReg, rfReg)) d)
                | FCmpUNE -> a.Emit(Masm.setCond (CFloat(FNe, prec, lfReg, rfReg)) d)
                | FCmpONE ->
                    a.Emit(Masm.setCond (CFloat(FOrdered, prec, lfReg, rfReg)) gpScratch1)
                    a.Emit(Masm.setCond (CFloat(FNe, prec, lfReg, rfReg)) gpScratch2)
                    a.Alu(And, W32, d, gpScratch1, Rg gpScratch2)
                | FCmpUEQ ->
                    a.Emit(Masm.setCond (CFloat(FUnordered, prec, lfReg, rfReg)) gpScratch1)
                    a.Emit(Masm.setCond (CFloat(FEq, prec, lfReg, rfReg)) gpScratch2)
                    a.Alu(Or, W32, d, gpScratch1, Rg gpScratch2)
                | FCmpULT ->
                    a.Emit(Masm.setCond (CFloat(FUnordered, prec, lfReg, rfReg)) gpScratch1)
                    a.Emit(Masm.setCond (CFloat(FLt, prec, lfReg, rfReg)) gpScratch2)
                    a.Alu(Or, W32, d, gpScratch1, Rg gpScratch2)
                | FCmpULE ->
                    a.Emit(Masm.setCond (CFloat(FUnordered, prec, lfReg, rfReg)) gpScratch1)
                    a.Emit(Masm.setCond (CFloat(FLe, prec, lfReg, rfReg)) gpScratch2)
                    a.Alu(Or, W32, d, gpScratch1, Rg gpScratch2)
                | FCmpUGT ->
                    a.Emit(Masm.setCond (CFloat(FUnordered, prec, lfReg, rfReg)) gpScratch1)
                    a.Emit(Masm.setCond (CFloat(FGt, prec, lfReg, rfReg)) gpScratch2)
                    a.Alu(Or, W32, d, gpScratch1, Rg gpScratch2)
                | FCmpUGE ->
                    a.Emit(Masm.setCond (CFloat(FUnordered, prec, lfReg, rfReg)) gpScratch1)
                    a.Emit(Masm.setCond (CFloat(FGe, prec, lfReg, rfReg)) gpScratch2)
                    a.Alu(Or, W32, d, gpScratch1, Rg gpScratch2)
                | _ -> a.MovImm(W32, d, 0L)
                finishGp dstV d

            let emitCallSite
                (calleeOpt: VRegId option)
                (directFuncIdx: int option)
                (retKind: LlvmValKind)
                (argKinds: LlvmValKind[])
                (argVRegs: VRegId[])
                (dstV: VRegId) =
                // Partition arguments into register args and stack args per SysV ABI
                let gpRegMoves = ResizeArray<CopyLoc * CopyLoc>()
                let fpRegMoves = ResizeArray<CopyLoc * CopyLoc>()
                let stackArgs = ResizeArray<VRegId * LlvmValKind>()
                let mutable gi = 0
                let mutable fi = 0
                for i = 0 to argVRegs.Length - 1 do
                    let av = argVRegs.[i]
                    let ak = if i < argKinds.Length then argKinds.[i] else VKInt 64
                    match ak with
                    | VKF32 | VKF64 ->
                        if fi < abi.FArgs.Length then
                            fpRegMoves.Add(LocFpReg(abi.FArgs.[fi], ak = VKF64), homeToCopyLoc (homeOf av))
                            fi <- fi + 1
                        else
                            stackArgs.Add(av, ak)
                    | _ ->
                        if gi < abi.Args.Length then
                            gpRegMoves.Add(LocGpReg abi.Args.[gi], homeToCopyLoc (homeOf av))
                            gi <- gi + 1
                        else
                            stackArgs.Add(av, ak)

                // Allocate aligned stack area for overflow arguments (SP remains 16-byte aligned!)
                let rawStackBytes = stackArgs.Count * 8
                let alignedStackBytes =
                    let r = rawStackBytes % 16
                    if r = 0 then rawStackBytes else rawStackBytes + (16 - r)
                if alignedStackBytes > 0 then
                    a.Emit(Masm.adjustSp (-alignedStackBytes))
                    for k = 0 to stackArgs.Count - 1 do
                        let av, ak = stackArgs.[k]
                        match ak with
                        | VKF32 ->
                            let fr = loadFp av false fpScratch0
                            a.Emit(Masm.fStore Single (Mem.at Reg.SP (k * 8)) fr)
                        | VKF64 ->
                            let fr = loadFp av true fpScratch0
                            a.Emit(Masm.fStore Double (Mem.at Reg.SP (k * 8)) fr)
                        | _ ->
                            let gr = loadGp av gpScratch0
                            a.Store(W64, Mem.at Reg.SP (k * 8), gr)

                // Include indirect callee pointer in GP parallel copy into gpScratch1 (R10, not an arg reg)
                match calleeOpt with
                | Some cv -> gpRegMoves.Add(LocGpReg gpScratch1, homeToCopyLoc (homeOf cv))
                | None -> ()

                emitParallelCopy a gpRegMoves
                emitParallelCopy a fpRegMoves

                // SysV x64 vararg convention: AL = count of XMM args
                if Target.isX64 () then
                    a.MovImm(W32, Reg.R0, int64 fi)

                match directFuncIdx with
                | Some funcIdx ->
                    match definedFuncLabels.TryGetValue funcIdx with
                    | true, lbl -> a.Call lbl
                    | _ ->
                        let sym =
                            if funcIdx >= 0 && funcIdx < lm.FuncSymbolNames.Length then lm.FuncSymbolNames.[funcIdx]
                            else "__llvm_extern_" + string funcIdx
                        emitCallRelReloc sym
                | None ->
                    a.Emit(Masm.callReg gpScratch1)

                if alignedStackBytes > 0 then
                    a.Emit(Masm.adjustSp alignedStackBytes)

                // Capture return value
                if VRegId.isValid dstV then
                    match retKind with
                    | VKVoid -> ()
                    | VKF32 -> storeFp dstV false (Abi.fret ())
                    | VKF64 -> storeFp dstV true (Abi.fret ())
                    | _ -> storeGp dstV (Abi.ret ())

            // ---- Emit blocks in RPO order ----
            for oi = 0 to rpo.Length - 1 do
                let bid = rpo.[oi]
                let bi = BlockId.index bid
                a.Bind blockLabels.[bi]
                match DenseMap.tryGet ssa.Blocks bid with
                | ValueNone -> ()
                | ValueSome blk ->
                    let blkInstrStart = a.Position
                    let relocsBefore = relocs.Count
                    let mutable blkHasLocalCallOrLabel = false
                    for ii = 0 to blk.Instrs.Length - 1 do
                        let ins = blk.Instrs.[ii]
                        match ins.Op with
                        | Call _ | Custom (DirectCall _ | IndirectCall _ | GlobalAddr _)
                        | Custom (Intrinsic (IntrinMemcpy | IntrinMemset | IntrinMemmove)) ->
                            blkHasLocalCallOrLabel <- true
                        | _ -> ()
                        let dstV = ins.Dst
                        match ins.Op with
                        | Const (ConstVal.CInt v) ->
                            let d = gpDstReg dstV
                            a.MovImm(W64, d, v)
                            finishGp dstV d
                        | Const (ConstVal.CBool b) ->
                            let d = gpDstReg dstV
                            a.MovImm(W32, d, if b then 1L else 0L)
                            finishGp dstV d
                        | Const (ConstVal.CFloat f) ->
                            let bits = doubleToUInt64Bits f
                            a.MovImm(W64, gpScratch0, int64 bits)
                            let d = fpDstReg dstV
                            a.Emit(Masm.regToFBits Double d gpScratch0)
                            finishFp dstV true d
                        | Custom (F32Const bits) ->
                            a.MovImm(W32, gpScratch0, int64 bits)
                            let d = fpDstReg dstV
                            a.Emit(Masm.regToFBits Single d gpScratch0)
                            finishFp dstV false d
                        | Custom (F64ConstBits bits) ->
                            a.MovImm(W64, gpScratch0, int64 bits)
                            let d = fpDstReg dstV
                            a.Emit(Masm.regToFBits Double d gpScratch0)
                            finishFp dstV true d
                        | Copy ->
                            if ins.Args.Length >= 1 && VRegId.isValid dstV then
                                emitMoveLoc a (homeToCopyLoc (homeOf dstV)) (homeToCopyLoc (homeOf ins.Args.[0]))
                        | CoreOp.Add | CoreOp.Sub | CoreOp.Mul | CoreOp.And | CoreOp.Or | CoreOp.Xor | CoreOp.Shl | CoreOp.LShr | CoreOp.AShr ->
                            let lr = loadGp ins.Args.[0] gpScratch1
                            let rr = loadGp ins.Args.[1] gpScratch2
                            let d = gpDstReg dstV
                            let aop =
                                match ins.Op with
                                | CoreOp.Add -> AluOp.Add | CoreOp.Sub -> AluOp.Sub | CoreOp.Mul -> AluOp.Mul
                                | CoreOp.And -> AluOp.And | CoreOp.Or -> AluOp.Or | CoreOp.Xor -> AluOp.Xor
                                | CoreOp.Shl -> AluOp.Shl | CoreOp.LShr -> AluOp.Shr | CoreOp.AShr -> AluOp.Sar
                                | _ -> AluOp.Add
                            a.Alu(aop, W64, d, lr, Rg rr)
                            finishGp dstV d
                        | CoreOp.SDiv | CoreOp.SRem | CoreOp.UDiv | CoreOp.URem ->
                            let lr = loadGp ins.Args.[0] gpScratch1
                            let rr = loadGp ins.Args.[1] gpScratch2
                            let d = gpDstReg dstV
                            let isSigned = ins.Op = CoreOp.SDiv || ins.Op = CoreOp.SRem
                            let isQuot = ins.Op = CoreOp.SDiv || ins.Op = CoreOp.UDiv
                            let qOpt = if isQuot then ValueSome d else ValueNone
                            let rOpt = if isQuot then ValueNone else ValueSome d
                            a.Emit(Masm.divRem isSigned W64 qOpt rOpt lr rr)
                            finishGp dstV d
                        | CoreOp.Neg | CoreOp.BitNot ->
                            let sr = loadGp ins.Args.[0] gpScratch1
                            let d = gpDstReg dstV
                            let uop = if ins.Op = CoreOp.Neg then UnaryOp.Neg else UnaryOp.Not
                            a.Emit(Masm.unary uop W64 d sr)
                            finishGp dstV d
                        | CoreOp.CmpEq | CoreOp.CmpNe | CoreOp.CmpLt | CoreOp.CmpLe | CoreOp.CmpGt | CoreOp.CmpGe
                        | CoreOp.UCmpLt | CoreOp.UCmpLe | CoreOp.UCmpGt | CoreOp.UCmpGe ->
                            let lr = loadGp ins.Args.[0] gpScratch1
                            let rr = loadGp ins.Args.[1] gpScratch2
                            let d = gpDstReg dstV
                            let cmp =
                                match ins.Op with
                                | CoreOp.CmpEq -> Eq | CoreOp.CmpNe -> Ne | CoreOp.CmpLt -> Lt
                                | CoreOp.CmpLe -> Le | CoreOp.CmpGt -> Gt | CoreOp.CmpGe -> Ge
                                | CoreOp.UCmpLt -> LtU | CoreOp.UCmpLe -> LeU
                                | CoreOp.UCmpGt -> GtU | CoreOp.UCmpGe -> GeU
                                | _ -> Eq
                            a.Emit(Masm.setCond (CCmp(cmp, W64, lr, Rg rr)) d)
                            finishGp dstV d
                        | CoreOp.Min | CoreOp.Max ->
                            let lr = loadGp ins.Args.[0] gpScratch1
                            let rr = loadGp ins.Args.[1] gpScratch2
                            let d = gpDstReg dstV
                            let cmp = if ins.Op = CoreOp.Min then Lt else Gt
                            a.Emit(Masm.select (CCmp(cmp, W64, lr, Rg rr)) W64 d lr rr)
                            finishGp dstV d
                        | CoreOp.FAdd | CoreOp.FSub | CoreOp.FMul | CoreOp.FDiv | CoreOp.FMin | CoreOp.FMax ->
                            let lr = loadFp ins.Args.[0] true fpScratch1
                            let rr = loadFp ins.Args.[1] true fpScratch2
                            let d = fpDstReg dstV
                            let fb =
                                match ins.Op with
                                | CoreOp.FAdd -> FBinOp.FAdd | CoreOp.FSub -> FBinOp.FSub | CoreOp.FMul -> FBinOp.FMul
                                | CoreOp.FDiv -> FBinOp.FDiv | CoreOp.FMin -> FBinOp.FMin | CoreOp.FMax -> FBinOp.FMax
                                | _ -> FBinOp.FAdd
                            a.Emit(Masm.fBin fb Double d lr rr)
                            finishFp dstV true d
                        | CoreOp.FNeg ->
                            let sr = loadFp ins.Args.[0] true fpScratch1
                            let d = fpDstReg dstV
                            a.Emit(Masm.fUnary FUnaryOp.FNeg Double d sr)
                            finishFp dstV true d
                        | CoreOp.Fma ->
                            let ar = loadFp ins.Args.[0] true fpScratch0
                            let br = loadFp ins.Args.[1] true fpScratch1
                            let cr = loadFp ins.Args.[2] true fpScratch2
                            a.Emit(Masm.fBin FBinOp.FMul Double fpScratch0 ar br)
                            let d = fpDstReg dstV
                            a.Emit(Masm.fBin FBinOp.FAdd Double d fpScratch0 cr)
                            finishFp dstV true d
                        | FCmpEq -> emitFCmp true FCmpOEQ dstV ins.Args.[0] ins.Args.[1]
                        | FCmpNe -> emitFCmp true FCmpUNE dstV ins.Args.[0] ins.Args.[1]
                        | FCmpLt -> emitFCmp true FCmpOLT dstV ins.Args.[0] ins.Args.[1]
                        | FCmpLe -> emitFCmp true FCmpOLE dstV ins.Args.[0] ins.Args.[1]
                        | FCmpGt -> emitFCmp true FCmpOGT dstV ins.Args.[0] ins.Args.[1]
                        | FCmpGe -> emitFCmp true FCmpOGE dstV ins.Args.[0] ins.Args.[1]
                        | Select ->
                            let cr = loadGp ins.Args.[0] gpScratch0
                            if ins.RegClass = LlvmRegClass.Int then
                                let tr = loadGp ins.Args.[1] gpScratch1
                                let fr = loadGp ins.Args.[2] gpScratch2
                                let d = gpDstReg dstV
                                a.Emit(Masm.select (CTest(false, W64, cr, Imm 1L)) W64 d tr fr)
                                finishGp dstV d
                            else
                                let is64 = ins.RegClass = LlvmRegClass.F64
                                let prec = if is64 then Double else Single
                                let lFalse = a.NewLabel()
                                let lDone = a.NewLabel()
                                a.Branch(CTest(true, W64, cr, Imm 1L), lFalse)
                                let tr = loadFp ins.Args.[1] is64 fpScratch1
                                storeFp dstV is64 tr
                                a.Jump lDone
                                a.Bind lFalse
                                let fr = loadFp ins.Args.[2] is64 fpScratch2
                                storeFp dstV is64 fr
                                a.Bind lDone
                        | Trunc bits ->
                            let sr = loadGp ins.Args.[0] gpScratch1
                            let d = gpDstReg dstV
                            if d <> sr then a.Mov(W64, d, sr)
                            emitMaskToBits a bits d
                            finishGp dstV d
                        | SExt fromBits ->
                            let sr = loadGp ins.Args.[0] gpScratch1
                            let d = gpDstReg dstV
                            emitSignExtendFromBits a fromBits d sr
                            finishGp dstV d
                        | ZExt fromBits ->
                            let sr = loadGp ins.Args.[0] gpScratch1
                            let d = gpDstReg dstV
                            if d <> sr then a.Mov(W64, d, sr)
                            emitMaskToBits a fromBits d
                            finishGp dstV d
                        | BitCast tag ->
                            match tag with
                            | LlvmBitCastTag.F32ToI32 ->
                                let sr = loadFp ins.Args.[0] false fpScratch1
                                let d = gpDstReg dstV
                                a.Emit(Masm.fBitsToReg Single d sr)
                                finishGp dstV d
                            | LlvmBitCastTag.I32ToF32 ->
                                let sr = loadGp ins.Args.[0] gpScratch1
                                let d = fpDstReg dstV
                                a.Emit(Masm.regToFBits Single d sr)
                                finishFp dstV false d
                            | LlvmBitCastTag.F64ToI64 ->
                                let sr = loadFp ins.Args.[0] true fpScratch1
                                let d = gpDstReg dstV
                                a.Emit(Masm.fBitsToReg Double d sr)
                                finishGp dstV d
                            | LlvmBitCastTag.I64ToF64 ->
                                let sr = loadGp ins.Args.[0] gpScratch1
                                let d = fpDstReg dstV
                                a.Emit(Masm.regToFBits Double d sr)
                                finishFp dstV true d
                            | _ ->
                                emitMoveLoc a (homeToCopyLoc (homeOf dstV)) (homeToCopyLoc (homeOf ins.Args.[0]))
                        | IntUn(w, uop) ->
                            let bits = IntWidth.bits w
                            loadGpInto ins.Args.[0] gpScratch1
                            let d = gpDstReg dstV
                            let mOp = match uop with IntUnOp.Neg -> UnaryOp.Neg | IntUnOp.BitNot -> UnaryOp.Not
                            if bits = 64 then
                                a.Emit(Masm.unary mOp W64 d gpScratch1)
                            elif bits = 32 then
                                a.Emit(Masm.unary mOp W32 d gpScratch1)
                            else
                                a.Emit(Masm.unary mOp W32 d gpScratch1)
                                emitMaskToBits a bits d
                            finishGp dstV d
                        | IntBin(w, ibOp) ->
                            let bits = IntWidth.bits w
                            let d = gpDstReg dstV
                            match ibOp with
                            | IntBinOp.CmpEq | IntBinOp.CmpNe
                            | IntBinOp.CmpLt | IntBinOp.CmpLe | IntBinOp.CmpGt | IntBinOp.CmpGe
                            | IntBinOp.UCmpLt | IntBinOp.UCmpLe | IntBinOp.UCmpGt | IntBinOp.UCmpGe ->
                                let cmp =
                                    match ibOp with
                                    | IntBinOp.CmpEq -> Eq | IntBinOp.CmpNe -> Ne
                                    | IntBinOp.CmpLt -> Lt | IntBinOp.CmpLe -> Le
                                    | IntBinOp.CmpGt -> Gt | IntBinOp.CmpGe -> Ge
                                    | IntBinOp.UCmpLt -> LtU | IntBinOp.UCmpLe -> LeU
                                    | IntBinOp.UCmpGt -> GtU | IntBinOp.UCmpGe -> GeU
                                    | _ -> Eq
                                let isSigned =
                                    match ibOp with
                                    | IntBinOp.CmpLt | IntBinOp.CmpLe | IntBinOp.CmpGt | IntBinOp.CmpGe -> true
                                    | _ -> false
                                if bits = 64 then
                                    let lr = loadGp ins.Args.[0] gpScratch1
                                    let rr = loadGp ins.Args.[1] gpScratch2
                                    a.Emit(Masm.setCond (CCmp(cmp, W64, lr, Rg rr)) d)
                                elif bits = 32 then
                                    let lr = loadGp ins.Args.[0] gpScratch1
                                    let rr = loadGp ins.Args.[1] gpScratch2
                                    a.Emit(Masm.setCond (CCmp(cmp, W32, lr, Rg rr)) d)
                                else
                                    loadGpInto ins.Args.[0] gpScratch1
                                    loadGpInto ins.Args.[1] gpScratch2
                                    if isSigned then
                                        emitSignExtendFromBits a bits gpScratch1 gpScratch1
                                        emitSignExtendFromBits a bits gpScratch2 gpScratch2
                                    else
                                        emitMaskToBits a bits gpScratch1
                                        emitMaskToBits a bits gpScratch2
                                    a.Emit(Masm.setCond (CCmp(cmp, W32, gpScratch1, Rg gpScratch2)) d)
                                finishGp dstV d
                            | IntBinOp.Min | IntBinOp.Max ->
                                let cmp = if ibOp = IntBinOp.Min then Lt else Gt
                                if bits = 64 then
                                    let lr = loadGp ins.Args.[0] gpScratch1
                                    let rr = loadGp ins.Args.[1] gpScratch2
                                    a.Emit(Masm.select (CCmp(cmp, W64, lr, Rg rr)) W64 d lr rr)
                                elif bits = 32 then
                                    let lr = loadGp ins.Args.[0] gpScratch1
                                    let rr = loadGp ins.Args.[1] gpScratch2
                                    a.Emit(Masm.select (CCmp(cmp, W32, lr, Rg rr)) W32 d lr rr)
                                else
                                    loadGpInto ins.Args.[0] gpScratch1
                                    loadGpInto ins.Args.[1] gpScratch2
                                    emitSignExtendFromBits a bits gpScratch1 gpScratch1
                                    emitSignExtendFromBits a bits gpScratch2 gpScratch2
                                    a.Emit(Masm.select (CCmp(cmp, W32, gpScratch1, Rg gpScratch2)) W32 d gpScratch1 gpScratch2)
                                    emitMaskToBits a bits d
                                finishGp dstV d
                            | _ ->
                                if bits = 64 || bits = 32 then
                                    let mw = if bits = 64 then W64 else W32
                                    let lr = loadGp ins.Args.[0] gpScratch1
                                    let rr = loadGp ins.Args.[1] gpScratch2
                                    match ibOp with
                                    | IntBinOp.SDiv -> a.Emit(Masm.divRem true mw (ValueSome d) ValueNone lr rr)
                                    | IntBinOp.SRem -> a.Emit(Masm.divRem true mw ValueNone (ValueSome d) lr rr)
                                    | IntBinOp.UDiv -> a.Emit(Masm.divRem false mw (ValueSome d) ValueNone lr rr)
                                    | IntBinOp.URem -> a.Emit(Masm.divRem false mw ValueNone (ValueSome d) lr rr)
                                    | _ ->
                                        let aop =
                                            match ibOp with
                                            | IntBinOp.Add -> AluOp.Add | IntBinOp.Sub -> AluOp.Sub | IntBinOp.Mul -> AluOp.Mul
                                            | IntBinOp.Shl -> AluOp.Shl | IntBinOp.LShr -> AluOp.Shr | IntBinOp.AShr -> AluOp.Sar
                                            | IntBinOp.And -> AluOp.And | IntBinOp.Or -> AluOp.Or | IntBinOp.Xor -> AluOp.Xor
                                            | _ -> AluOp.Add
                                        a.Alu(aop, mw, d, lr, Rg rr)
                                else
                                    loadGpInto ins.Args.[0] gpScratch1
                                    loadGpInto ins.Args.[1] gpScratch2
                                    match ibOp with
                                    | IntBinOp.SDiv | IntBinOp.SRem ->
                                        emitSignExtendFromBits a bits gpScratch1 gpScratch1
                                        emitSignExtendFromBits a bits gpScratch2 gpScratch2
                                        let qOpt = if ibOp = IntBinOp.SDiv then ValueSome d else ValueNone
                                        let rOpt = if ibOp = IntBinOp.SRem then ValueSome d else ValueNone
                                        a.Emit(Masm.divRem true W32 qOpt rOpt gpScratch1 gpScratch2)
                                        emitMaskToBits a bits d
                                    | IntBinOp.UDiv | IntBinOp.URem ->
                                        emitMaskToBits a bits gpScratch1
                                        emitMaskToBits a bits gpScratch2
                                        let qOpt = if ibOp = IntBinOp.UDiv then ValueSome d else ValueNone
                                        let rOpt = if ibOp = IntBinOp.URem then ValueSome d else ValueNone
                                        a.Emit(Masm.divRem false W32 qOpt rOpt gpScratch1 gpScratch2)
                                        emitMaskToBits a bits d
                                    | IntBinOp.AShr ->
                                        emitSignExtendFromBits a bits gpScratch1 gpScratch1
                                        emitMaskToBits a bits gpScratch2
                                        a.Alu(AluOp.Sar, W32, d, gpScratch1, Rg gpScratch2)
                                        emitMaskToBits a bits d
                                    | IntBinOp.LShr ->
                                        emitMaskToBits a bits gpScratch1
                                        emitMaskToBits a bits gpScratch2
                                        a.Alu(AluOp.Shr, W32, d, gpScratch1, Rg gpScratch2)
                                        emitMaskToBits a bits d
                                    | _ ->
                                        let aop =
                                            match ibOp with
                                            | IntBinOp.Add -> AluOp.Add | IntBinOp.Sub -> AluOp.Sub | IntBinOp.Mul -> AluOp.Mul
                                            | IntBinOp.Shl -> AluOp.Shl | IntBinOp.And -> AluOp.And | IntBinOp.Or -> AluOp.Or
                                            | IntBinOp.Xor -> AluOp.Xor | _ -> AluOp.Add
                                        a.Alu(aop, W32, d, gpScratch1, Rg gpScratch2)
                                        emitMaskToBits a bits d
                                finishGp dstV d
                        | Fence ->
                            a.Emit(Masm.fence ())
                        | Custom (INarrowBinOp(bits, bop)) ->
                            if bits = 32 then
                                let lr = loadGp ins.Args.[0] gpScratch1
                                let rr = loadGp ins.Args.[1] gpScratch2
                                let d = gpDstReg dstV
                                match bop with
                                | BinOpSDiv -> a.Emit(Masm.divRem true W32 (ValueSome d) ValueNone lr rr)
                                | BinOpSRem -> a.Emit(Masm.divRem true W32 ValueNone (ValueSome d) lr rr)
                                | BinOpUDiv -> a.Emit(Masm.divRem false W32 (ValueSome d) ValueNone lr rr)
                                | BinOpURem -> a.Emit(Masm.divRem false W32 ValueNone (ValueSome d) lr rr)
                                | _ ->
                                    let aop =
                                        match bop with
                                        | BinOpAdd -> AluOp.Add | BinOpSub -> AluOp.Sub | BinOpMul -> AluOp.Mul
                                        | BinOpShl -> AluOp.Shl | BinOpLShr -> AluOp.Shr | BinOpAShr -> AluOp.Sar
                                        | BinOpAnd -> AluOp.And | BinOpOr -> AluOp.Or | BinOpXor -> AluOp.Xor
                                        | _ -> AluOp.Add
                                    a.Alu(aop, W32, d, lr, Rg rr)
                                finishGp dstV d
                            else
                                // Narrow integer (< 32 bits: i1, i8, i16, or custom)
                                loadGpInto ins.Args.[0] gpScratch1
                                loadGpInto ins.Args.[1] gpScratch2
                                let d = gpDstReg dstV
                                match bop with
                                | BinOpSDiv | BinOpSRem ->
                                    emitSignExtendFromBits a bits gpScratch1 gpScratch1
                                    emitSignExtendFromBits a bits gpScratch2 gpScratch2
                                    let qOpt = if bop = BinOpSDiv then ValueSome d else ValueNone
                                    let rOpt = if bop = BinOpSRem then ValueSome d else ValueNone
                                    a.Emit(Masm.divRem true W32 qOpt rOpt gpScratch1 gpScratch2)
                                    emitMaskToBits a bits d
                                | BinOpUDiv | BinOpURem ->
                                    emitMaskToBits a bits gpScratch1
                                    emitMaskToBits a bits gpScratch2
                                    let qOpt = if bop = BinOpUDiv then ValueSome d else ValueNone
                                    let rOpt = if bop = BinOpURem then ValueSome d else ValueNone
                                    a.Emit(Masm.divRem false W32 qOpt rOpt gpScratch1 gpScratch2)
                                    emitMaskToBits a bits d
                                | BinOpAShr ->
                                    emitSignExtendFromBits a bits gpScratch1 gpScratch1
                                    emitMaskToBits a bits gpScratch2
                                    a.Alu(AluOp.Sar, W32, d, gpScratch1, Rg gpScratch2)
                                    emitMaskToBits a bits d
                                | BinOpLShr ->
                                    emitMaskToBits a bits gpScratch1
                                    emitMaskToBits a bits gpScratch2
                                    a.Alu(AluOp.Shr, W32, d, gpScratch1, Rg gpScratch2)
                                    emitMaskToBits a bits d
                                | _ ->
                                    let aop =
                                        match bop with
                                        | BinOpAdd -> AluOp.Add | BinOpSub -> AluOp.Sub | BinOpMul -> AluOp.Mul
                                        | BinOpShl -> AluOp.Shl | BinOpAnd -> AluOp.And | BinOpOr -> AluOp.Or
                                        | BinOpXor -> AluOp.Xor | _ -> AluOp.Add
                                    a.Alu(aop, W32, d, gpScratch1, Rg gpScratch2)
                                    emitMaskToBits a bits d
                                finishGp dstV d
                        | Custom (ICmpExact(bits, pred)) ->
                            let cmp = icmpToMasmCmp pred
                            let d = gpDstReg dstV
                            if bits = 64 then
                                let lr = loadGp ins.Args.[0] gpScratch1
                                let rr = loadGp ins.Args.[1] gpScratch2
                                a.Emit(Masm.setCond (CCmp(cmp, W64, lr, Rg rr)) d)
                            elif bits = 32 then
                                let lr = loadGp ins.Args.[0] gpScratch1
                                let rr = loadGp ins.Args.[1] gpScratch2
                                a.Emit(Masm.setCond (CCmp(cmp, W32, lr, Rg rr)) d)
                            else
                                loadGpInto ins.Args.[0] gpScratch1
                                loadGpInto ins.Args.[1] gpScratch2
                                if isSignedICmp pred then
                                    emitSignExtendFromBits a bits gpScratch1 gpScratch1
                                    emitSignExtendFromBits a bits gpScratch2 gpScratch2
                                else
                                    emitMaskToBits a bits gpScratch1
                                    emitMaskToBits a bits gpScratch2
                                a.Emit(Masm.setCond (CCmp(cmp, W32, gpScratch1, Rg gpScratch2)) d)
                            finishGp dstV d
                        | Custom (F32BinOp bop) ->
                            let lr = loadFp ins.Args.[0] false fpScratch1
                            let rr = loadFp ins.Args.[1] false fpScratch2
                            let d = fpDstReg dstV
                            let fb =
                                match bop with
                                | BinOpAdd -> FBinOp.FAdd | BinOpSub -> FBinOp.FSub
                                | BinOpMul -> FBinOp.FMul | BinOpSDiv | BinOpUDiv -> FBinOp.FDiv
                                | _ -> FBinOp.FAdd
                            a.Emit(Masm.fBin fb Single d lr rr)
                            finishFp dstV false d
                        | Custom (F32UnOp _) ->
                            let sr = loadFp ins.Args.[0] false fpScratch1
                            let d = fpDstReg dstV
                            a.Emit(Masm.fUnary FUnaryOp.FNeg Single d sr)
                            finishFp dstV false d
                        | Custom (FCmpExact(is64, pred)) ->
                            emitFCmp is64 pred dstV ins.Args.[0] ins.Args.[1]
                        | Custom (CastOp(cop, sb, db, sf, df)) ->
                            match cop with
                            | CastTrunc ->
                                let sr = loadGp ins.Args.[0] gpScratch1
                                let d = gpDstReg dstV
                                if d <> sr then a.Mov(W64, d, sr)
                                emitMaskToBits a db d
                                finishGp dstV d
                            | CastZExt ->
                                let sr = loadGp ins.Args.[0] gpScratch1
                                let d = gpDstReg dstV
                                if d <> sr then a.Mov(W64, d, sr)
                                emitMaskToBits a sb d
                                finishGp dstV d
                            | CastSExt ->
                                let sr = loadGp ins.Args.[0] gpScratch1
                                let d = gpDstReg dstV
                                emitSignExtendFromBits a sb d sr
                                if db < 64 then emitMaskToBits a db d
                                finishGp dstV d
                            | CastFPExt ->
                                let sr = loadFp ins.Args.[0] false fpScratch1
                                let d = fpDstReg dstV
                                a.Emit(Masm.fConvert Double d sr)
                                finishFp dstV true d
                            | CastFPTrunc ->
                                let sr = loadFp ins.Args.[0] true fpScratch1
                                let d = fpDstReg dstV
                                a.Emit(Masm.fConvert Single d sr)
                                finishFp dstV false d
                            | CastSIToFP ->
                                loadGpInto ins.Args.[0] gpScratch1
                                let w = if sb <= 32 then W32 else W64
                                if sb < 32 then emitSignExtendFromBits a sb gpScratch1 gpScratch1
                                let prec = if db = 64 then Double else Single
                                let d = fpDstReg dstV
                                a.Emit(Masm.intToFloat true w prec d gpScratch1)
                                finishFp dstV (db = 64) d
                            | CastUIToFP ->
                                loadGpInto ins.Args.[0] gpScratch1
                                let w = if sb <= 32 then W32 else W64
                                if sb < 32 then emitMaskToBits a sb gpScratch1
                                let prec = if db = 64 then Double else Single
                                let d = fpDstReg dstV
                                a.Emit(Masm.intToFloat false w prec d gpScratch1)
                                finishFp dstV (db = 64) d
                            | CastFPToSI ->
                                let sr = loadFp ins.Args.[0] (sb = 64) fpScratch1
                                let w = if db <= 32 then W32 else W64
                                let prec = if sb = 64 then Double else Single
                                let d = gpDstReg dstV
                                a.Emit(Masm.floatToInt MinOnInvalid true w prec d sr)
                                if db < 32 then emitMaskToBits a db d
                                finishGp dstV d
                            | CastFPToUI ->
                                let sr = loadFp ins.Args.[0] (sb = 64) fpScratch1
                                let w = if db <= 32 then W32 else W64
                                let prec = if sb = 64 then Double else Single
                                let d = gpDstReg dstV
                                a.Emit(Masm.floatToInt MinOnInvalid false w prec d sr)
                                if db < 32 then emitMaskToBits a db d
                                finishGp dstV d
                            | CastBitCast ->
                                if sf && not df then
                                    let sr = loadFp ins.Args.[0] (sb = 64) fpScratch1
                                    let d = gpDstReg dstV
                                    a.Emit(Masm.fBitsToReg (if sb = 64 then Double else Single) d sr)
                                    finishGp dstV d
                                elif not sf && df then
                                    let sr = loadGp ins.Args.[0] gpScratch1
                                    let d = fpDstReg dstV
                                    a.Emit(Masm.regToFBits (if db = 64 then Double else Single) d sr)
                                    finishFp dstV (db = 64) d
                                else
                                    emitMoveLoc a (homeToCopyLoc (homeOf dstV)) (homeToCopyLoc (homeOf ins.Args.[0]))
                            | _ -> // PtrToInt / IntToPtr / AddrSpaceCast
                                let sr = loadGp ins.Args.[0] gpScratch1
                                let d = gpDstReg dstV
                                if d <> sr then a.Mov(W64, d, sr)
                                if db < 64 then emitMaskToBits a db d
                                finishGp dstV d
                        | Custom (StackAddr(slotIdx, byteOff)) ->
                            let d = gpDstReg dstV
                            let disp =
                                (if slotIdx >= 0 && slotIdx < allocaDisps.Length then allocaDisps.[slotIdx] else -8)
                                + byteOff
                            a.Lea(d, Mem.at Reg.FP disp)
                            finishGp dstV d
                        | Custom (GlobalAddr(gi, byteOff)) ->
                            let d = gpDstReg dstV
                            let sym =
                                if gi >= 0 && gi < lm.Globals.Length then lm.Globals.[gi].SymbolName
                                else "__llvm_g_" + string gi
                            emitAbs64Reloc d sym (int64 byteOff)
                            finishGp dstV d
                        | Custom (FuncAddr fi) ->
                            let d = gpDstReg dstV
                            let sym =
                                if fi >= 0 && fi < lm.FuncSymbolNames.Length then lm.FuncSymbolNames.[fi]
                                else "__llvm_fn_" + string fi
                            emitAbs64Reloc d sym 0L
                            finishGp dstV d
                        | Custom (DynAlloca(elemSz, reqAlign)) ->
                            loadGpInto ins.Args.[0] gpScratch1
                            if elemSz > 1 then
                                a.Alu(AluOp.Mul, W64, gpScratch1, gpScratch1, Imm (int64 elemSz))
                            let al = max 16 reqAlign
                            a.Alu(AluOp.Add, W64, gpScratch1, gpScratch1, Imm (int64 (al - 1)))
                            a.Alu(AluOp.And, W64, gpScratch1, gpScratch1, Imm (int64 (~~~(al - 1))))
                            a.Alu(AluOp.Sub, W64, Reg.SP, Reg.SP, Rg gpScratch1)
                            let d = gpDstReg dstV
                            a.Mov(W64, d, Reg.SP)
                            finishGp dstV d
                        | Custom (LlvmLoad(bsz, isF, _)) ->
                            let pr = loadGp ins.Args.[0] gpScratch1
                            if isF then
                                let is64 = bsz >= 8
                                let d = fpDstReg dstV
                                a.Emit(Masm.fLoad (if is64 then Double else Single) d (Mem.at pr 0))
                                finishFp dstV is64 d
                            else
                                let d = gpDstReg dstV
                                a.Load(widthForBytes bsz, false, d, Mem.at pr 0)
                                finishGp dstV d
                        | Custom (LlvmStore(bsz, isF, _)) ->
                            let pr = loadGp ins.Args.[0] gpScratch1
                            if isF then
                                let is64 = bsz >= 8
                                let vr = loadFp ins.Args.[1] is64 fpScratch1
                                a.Emit(Masm.fStore (if is64 then Double else Single) (Mem.at pr 0) vr)
                            else
                                let vr = loadGp ins.Args.[1] gpScratch2
                                a.Store(widthForBytes bsz, Mem.at pr 0, vr)
                        | Custom (AtomicRmw(binOp, bsz)) ->
                            let pr = loadGp ins.Args.[0] gpScratch1
                            let vr = loadGp ins.Args.[1] gpScratch2
                            let w = widthForBytes bsz
                            let aop =
                                match binOp with
                                | RmwXchg -> AXchg
                                | RmwAdd -> AAdd
                                | RmwSub -> ASub
                                | RmwAnd -> AAnd
                                | RmwOr -> AOr
                                | RmwXor -> AXor
                                | _ -> AAdd
                            a.Emit(Masm.atomicRmw aop w gpScratch0 (Mem.at pr 0) vr)
                            storeGp dstV gpScratch0
                        | Custom (CmpXchg bsz) ->
                            let pr = loadGp ins.Args.[0] gpScratch1
                            let cr = loadGp ins.Args.[1] gpScratch2
                            // Use gpScratch0 for old, load desired into a non-aliasing reg if needed
                            let nr = loadGp ins.Args.[2] gpScratch0
                            let w = widthForBytes bsz
                            if nr = gpScratch0 then
                                // Save desired on stack briefly if it was spilled into gpScratch0
                                a.Emit(Masm.push [ gpScratch0 ])
                                a.Load(W64, false, gpScratch0, Mem.at Reg.SP 0)
                                a.Emit(Masm.pop [ gpScratch0 ])
                            // CompareExchange: old cannot alias memRegs (gpScratch1)
                            // If nr = gpScratch0, pick a safe move:
                            let d = gpDstReg dstV
                            let oldReg =
                                if d <> pr && d <> cr && d <> nr then d
                                else gpScratch0
                            if oldReg = nr then
                                a.Emit(Masm.push [ nr ])
                                // Use compareExchange via scratch: not expected unless dst+desired both spilled
                                a.Emit(Masm.pop [ nr ])
                            a.Emit(Masm.compareExchange w oldReg (Mem.at pr 0) cr nr)
                            storeGp dstV oldReg
                        | Custom (DirectCall(fi, retK, argKs)) ->
                            emitCallSite None (Some fi) retK argKs ins.Args dstV
                        | Custom (IndirectCall(retK, argKs)) ->
                            let callArgs =
                                if ins.Args.Length > 1 then Array.sub ins.Args 1 (ins.Args.Length - 1)
                                else [||]
                            emitCallSite (Some ins.Args.[0]) None retK argKs callArgs dstV
                        | Custom (Intrinsic ik) ->
                            match ik with
                            | IntrinMemcpy ->
                                loadGpInto ins.Args.[0] gpScratch0
                                loadGpInto ins.Args.[1] gpScratch1
                                loadGpInto ins.Args.[2] gpScratch2
                                a.Emit(Masm.copyBytes gpScratch0 gpScratch1 gpScratch2)
                            | IntrinMemset ->
                                loadGpInto ins.Args.[0] gpScratch0
                                loadGpInto ins.Args.[1] gpScratch1
                                loadGpInto ins.Args.[2] gpScratch2
                                a.Emit(Masm.fillBytes gpScratch0 gpScratch1 gpScratch2)
                            | IntrinMemmove ->
                                // Overlap-safe memmove using only gpScratch0 (dst), gpScratch1 (src), gpScratch2 (len)
                                // Plus brief push of a temp byte register (Reg.R1)
                                let lDone = a.NewLabel()
                                let lBack = a.NewLabel()
                                let lBackLoop = a.NewLabel()
                                loadGpInto ins.Args.[0] gpScratch0
                                loadGpInto ins.Args.[1] gpScratch1
                                loadGpInto ins.Args.[2] gpScratch2
                                a.Branch(CZero gpScratch2, lDone)
                                a.Branch(CCmp(GtU, W64, gpScratch0, Rg gpScratch1), lBack)
                                a.Emit(Masm.copyBytes gpScratch0 gpScratch1 gpScratch2)
                                a.Jump lDone
                                a.Bind lBack
                                a.Emit(Masm.push [ Reg.R1 ])
                                a.Bind lBackLoop
                                a.Alu(AluOp.Sub, W64, gpScratch2, gpScratch2, Imm 1L)
                                a.Load(W8, false, Reg.R1, Mem.idx gpScratch1 gpScratch2 1 0)
                                a.Store(W8, Mem.idx gpScratch0 gpScratch2 1 0, Reg.R1)
                                a.Branch(CNotZero gpScratch2, lBackLoop)
                                a.Emit(Masm.pop [ Reg.R1 ])
                                a.Bind lDone
                            | IntrinTrap ->
                                a.Emit(Masm.trap 1)
                            | IntrinAbs bits ->
                                loadGpInto ins.Args.[0] gpScratch1
                                let w = if bits <= 32 then W32 else W64
                                if bits < 32 then emitSignExtendFromBits a bits gpScratch1 gpScratch1
                                a.Emit(Masm.unary UnaryOp.Neg w gpScratch2 gpScratch1)
                                let d = gpDstReg dstV
                                a.Emit(Masm.select (CCmp(Lt, w, gpScratch1, Imm 0L)) w d gpScratch2 gpScratch1)
                                if bits < 32 then emitMaskToBits a bits d
                                finishGp dstV d
                            | IntrinSMin bits | IntrinSMax bits | IntrinUMin bits | IntrinUMax bits ->
                                loadGpInto ins.Args.[0] gpScratch1
                                loadGpInto ins.Args.[1] gpScratch2
                                let w = if bits <= 32 then W32 else W64
                                let isSigned = match ik with IntrinSMin _ | IntrinSMax _ -> true | _ -> false
                                if bits < 32 then
                                    if isSigned then
                                        emitSignExtendFromBits a bits gpScratch1 gpScratch1
                                        emitSignExtendFromBits a bits gpScratch2 gpScratch2
                                    else
                                        emitMaskToBits a bits gpScratch1
                                        emitMaskToBits a bits gpScratch2
                                let cmp =
                                    match ik with
                                    | IntrinSMin _ -> Lt | IntrinSMax _ -> Gt
                                    | IntrinUMin _ -> LtU | _ -> GtU
                                let d = gpDstReg dstV
                                a.Emit(Masm.select (CCmp(cmp, w, gpScratch1, Rg gpScratch2)) w d gpScratch1 gpScratch2)
                                if bits < 32 then emitMaskToBits a bits d
                                finishGp dstV d
                            | IntrinCtlz bits ->
                                loadGpInto ins.Args.[0] gpScratch1
                                let d = gpDstReg dstV
                                if bits = 64 then
                                    a.Emit(Masm.unary UnaryOp.Clz W64 d gpScratch1)
                                elif bits = 32 then
                                    a.Emit(Masm.unary UnaryOp.Clz W32 d gpScratch1)
                                else
                                    emitMaskToBits a bits gpScratch1
                                    a.Emit(Masm.unary UnaryOp.Clz W32 d gpScratch1)
                                    a.Alu(AluOp.Sub, W32, d, d, Imm (int64 (32 - bits)))
                                finishGp dstV d
                            | IntrinCttz bits ->
                                loadGpInto ins.Args.[0] gpScratch1
                                let d = gpDstReg dstV
                                if bits = 64 then
                                    a.Emit(Masm.unary UnaryOp.Ctz W64 d gpScratch1)
                                elif bits = 32 then
                                    a.Emit(Masm.unary UnaryOp.Ctz W32 d gpScratch1)
                                else
                                    emitMaskToBits a bits gpScratch1
                                    a.Alu(AluOp.Or, W32, gpScratch1, gpScratch1, Imm (1L <<< bits))
                                    a.Emit(Masm.unary UnaryOp.Ctz W32 d gpScratch1)
                                finishGp dstV d
                            | IntrinCtpop bits ->
                                loadGpInto ins.Args.[0] gpScratch1
                                let d = gpDstReg dstV
                                if bits = 64 then
                                    a.Emit(Masm.unary UnaryOp.Popcnt W64 d gpScratch1)
                                else
                                    if bits < 32 then emitMaskToBits a bits gpScratch1
                                    a.Emit(Masm.unary UnaryOp.Popcnt W32 d gpScratch1)
                                finishGp dstV d
                            | IntrinBswap bits ->
                                loadGpInto ins.Args.[0] gpScratch1
                                let d = gpDstReg dstV
                                let w =
                                    match bits with
                                    | 16 -> W16 | 32 -> W32 | 64 -> W64 | _ -> W8
                                a.Emit(Masm.unary UnaryOp.Bswap w d gpScratch1)
                                finishGp dstV d
                            | IntrinFshl bits ->
                                // fshl(a, b, c): sh = c % bits; if sh == 0 then a else (a << sh) | (b >>> (bits - sh))
                                let w = if bits <= 32 then W32 else W64
                                let lZero = a.NewLabel()
                                let lDone = a.NewLabel()
                                loadGpInto ins.Args.[2] gpScratch2
                                a.Alu(AluOp.And, w, gpScratch2, gpScratch2, Imm (int64 (bits - 1)))
                                a.Branch(CCmp(Eq, w, gpScratch2, Imm 0L), lZero)
                                loadGpInto ins.Args.[0] gpScratch0
                                loadGpInto ins.Args.[1] gpScratch1
                                if bits < 32 then
                                    emitMaskToBits a bits gpScratch0
                                    emitMaskToBits a bits gpScratch1
                                a.Alu(AluOp.Shl, w, gpScratch0, gpScratch0, Rg gpScratch2)
                                // gpScratch2 := bits - sh
                                a.Emit(Masm.unary UnaryOp.Neg w gpScratch2 gpScratch2)
                                a.Alu(AluOp.Add, w, gpScratch2, gpScratch2, Imm (int64 bits))
                                a.Alu(AluOp.Shr, w, gpScratch1, gpScratch1, Rg gpScratch2)
                                a.Alu(AluOp.Or, w, gpScratch0, gpScratch0, Rg gpScratch1)
                                if bits < 32 then emitMaskToBits a bits gpScratch0
                                storeGp dstV gpScratch0
                                a.Jump lDone
                                a.Bind lZero
                                loadGpInto ins.Args.[0] gpScratch0
                                if bits < 32 then emitMaskToBits a bits gpScratch0
                                storeGp dstV gpScratch0
                                a.Bind lDone
                            | IntrinFshr bits ->
                                // fshr(a, b, c): sh = c % bits; if sh == 0 then b else (a << (bits - sh)) | (b >>> sh)
                                let w = if bits <= 32 then W32 else W64
                                let lZero = a.NewLabel()
                                let lDone = a.NewLabel()
                                loadGpInto ins.Args.[2] gpScratch2
                                a.Alu(AluOp.And, w, gpScratch2, gpScratch2, Imm (int64 (bits - 1)))
                                a.Branch(CCmp(Eq, w, gpScratch2, Imm 0L), lZero)
                                loadGpInto ins.Args.[0] gpScratch0
                                loadGpInto ins.Args.[1] gpScratch1
                                if bits < 32 then
                                    emitMaskToBits a bits gpScratch0
                                    emitMaskToBits a bits gpScratch1
                                a.Alu(AluOp.Shr, w, gpScratch1, gpScratch1, Rg gpScratch2)
                                a.Emit(Masm.unary UnaryOp.Neg w gpScratch2 gpScratch2)
                                a.Alu(AluOp.Add, w, gpScratch2, gpScratch2, Imm (int64 bits))
                                a.Alu(AluOp.Shl, w, gpScratch0, gpScratch0, Rg gpScratch2)
                                a.Alu(AluOp.Or, w, gpScratch0, gpScratch0, Rg gpScratch1)
                                if bits < 32 then emitMaskToBits a bits gpScratch0
                                storeGp dstV gpScratch0
                                a.Jump lDone
                                a.Bind lZero
                                loadGpInto ins.Args.[1] gpScratch0
                                if bits < 32 then emitMaskToBits a bits gpScratch0
                                storeGp dstV gpScratch0
                                a.Bind lDone
                            | IntrinFma32 ->
                                let ar = loadFp ins.Args.[0] false fpScratch0
                                let br = loadFp ins.Args.[1] false fpScratch1
                                let cr = loadFp ins.Args.[2] false fpScratch2
                                a.Emit(Masm.fBin FBinOp.FMul Single fpScratch0 ar br)
                                let d = fpDstReg dstV
                                a.Emit(Masm.fBin FBinOp.FAdd Single d fpScratch0 cr)
                                finishFp dstV false d
                            | IntrinFma64 ->
                                let ar = loadFp ins.Args.[0] true fpScratch0
                                let br = loadFp ins.Args.[1] true fpScratch1
                                let cr = loadFp ins.Args.[2] true fpScratch2
                                a.Emit(Masm.fBin FBinOp.FMul Double fpScratch0 ar br)
                                let d = fpDstReg dstV
                                a.Emit(Masm.fBin FBinOp.FAdd Double d fpScratch0 cr)
                                finishFp dstV true d
                            | IntrinFAbs is64 | IntrinFSqrt is64 | IntrinFFloor is64
                            | IntrinFCeil is64 | IntrinFTrunc is64 | IntrinFRint is64 ->
                                let prec = if is64 then Double else Single
                                let sr = loadFp ins.Args.[0] is64 fpScratch1
                                let d = fpDstReg dstV
                                let fu =
                                    match ik with
                                    | IntrinFAbs _ -> FUnaryOp.FAbs
                                    | IntrinFSqrt _ -> FUnaryOp.FSqrt
                                    | IntrinFFloor _ -> FUnaryOp.FFloor
                                    | IntrinFCeil _ -> FUnaryOp.FCeil
                                    | IntrinFTrunc _ -> FUnaryOp.FTrunc
                                    | _ -> FUnaryOp.FRoundNearestEven
                                a.Emit(Masm.fUnary fu prec d sr)
                                finishFp dstV is64 d
                            | IntrinFMin is64 | IntrinFMax is64 ->
                                let prec = if is64 then Double else Single
                                let lr = loadFp ins.Args.[0] is64 fpScratch1
                                let rr = loadFp ins.Args.[1] is64 fpScratch2
                                let d = fpDstReg dstV
                                let fb = match ik with IntrinFMin _ -> FBinOp.FMin | _ -> FBinOp.FMax
                                a.Emit(Masm.fBin fb prec d lr rr)
                                finishFp dstV is64 d
                            | IntrinCopySign is64 ->
                                let prec = if is64 then Double else Single
                                let lr = loadFp ins.Args.[0] is64 fpScratch1
                                let rr = loadFp ins.Args.[1] is64 fpScratch2
                                a.Emit(Masm.fBitsToReg prec gpScratch1 lr)
                                a.Emit(Masm.fBitsToReg prec gpScratch2 rr)
                                let signMask = if is64 then -9223372036854775807L - 1L else 0x80000000L
                                let magMask = ~~~signMask
                                let w = if is64 then W64 else W32
                                a.Alu(AluOp.And, w, gpScratch1, gpScratch1, Imm magMask)
                                a.Alu(AluOp.And, w, gpScratch2, gpScratch2, Imm signMask)
                                a.Alu(AluOp.Or, w, gpScratch1, gpScratch1, Rg gpScratch2)
                                let d = fpDstReg dstV
                                a.Emit(Masm.regToFBits prec d gpScratch1)
                                finishFp dstV is64 d
                        | Load | Store | Call _ | Cast _ | FClamp -> ()

                    // Shared freestanding ARM64 Peephole pass on the emitted block body
                    // (runs whenever the block has no external relocations/call labels).
                    if Target.isArm64 () && not blkHasLocalCallOrLabel && relocs.Count = relocsBefore then
                        let blkInstrLen = a.Position - blkInstrStart
                        if blkInstrLen >= 8 && (blkInstrLen &&& 3) = 0 then
                            let raw = a.Buffer.Slice(blkInstrStart, blkInstrLen)
                            let opt = Rbt.Compiler.Core.Arm64Peephole.optimizeBytes raw
                            if not (obj.ReferenceEquals(opt, raw)) then
                                a.Buffer.Rewind(blkInstrStart)
                                a.Emit(opt)

                    // ---- Terminator + Edge Phi Parallel Copies ----
                    match blk.Term with
                    | Jump targetBid ->
                        let ti = BlockId.index targetBid
                        // Emit parallel copies for any phis in targetBid
                        match DenseMap.tryGet ssa.Blocks targetBid with
                        | ValueSome tBlk when tBlk.Phis.Length > 0 ->
                            let moves = ResizeArray<CopyLoc * CopyLoc>(tBlk.Phis.Length)
                            for phi in tBlk.Phis do
                                let mutable found = false
                                let mutable k = 0
                                while not found && k < phi.Incoming.Length do
                                    if BlockId.index phi.Incoming.[k].Pred = bi then
                                        moves.Add(homeToCopyLoc (homeOf phi.Result), homeToCopyLoc (homeOf phi.Incoming.[k].Value))
                                        found <- true
                                    k <- k + 1
                            emitParallelCopy a moves
                        | _ -> ()
                        // Fall through if target is the very next block in RPO!
                        let isFallthrough =
                            oi + 1 < rpo.Length && BlockId.index rpo.[oi + 1] = ti
                        if not isFallthrough then
                            a.Jump blockLabels.[ti]
                    | Branch(condV, tBid, fBid) ->
                        let ti = BlockId.index tBid
                        let fi = BlockId.index fBid
                        let cr = loadGp condV gpScratch0
                        let nextBi = if oi + 1 < rpo.Length then BlockId.index rpo.[oi + 1] else -1
                        if nextBi = fi then
                            a.Branch(CTest(false, W64, cr, Imm 1L), blockLabels.[ti])
                        elif nextBi = ti then
                            a.Branch(CTest(true, W64, cr, Imm 1L), blockLabels.[fi])
                        else
                            a.Branch(CTest(false, W64, cr, Imm 1L), blockLabels.[ti])
                            a.Jump blockLabels.[fi]
                    | Return vOpt ->
                        match vOpt with
                        | ValueSome rv ->
                            match lf.RetKind with
                            | VKVoid -> ()
                            | VKF32 ->
                                let fr = loadFp rv false fpScratch0
                                if fr <> Abi.fret () then a.Emit(Masm.fMov Single (Abi.fret ()) fr)
                            | VKF64 ->
                                let fr = loadFp rv true fpScratch0
                                if fr <> Abi.fret () then a.Emit(Masm.fMov Double (Abi.fret ()) fr)
                            | _ ->
                                let gr = loadGp rv gpScratch0
                                if gr <> Abi.ret () then a.Mov(W64, Abi.ret (), gr)
                        | ValueNone -> ()
                        emitEpilogue ()
                    | Unreachable ->
                        a.Emit(Masm.trap 2)

            // Ensure all block labels are bound (including any unreachable blocks not in RPO)
            for bi = 0 to blockLabels.Length - 1 do
                if not blockLabels.[bi].IsBound then a.Bind blockLabels.[bi]

    // =========================================================================
    // 6. Module Compilation -> Js.Asm.AotObject.AotModule
    // =========================================================================

    /// Compile an already-lowered (and optionally optimized) module to a native
    /// relocatable `Js.Asm.AotObject.AotModule` for the current `Target`.
    let compileLowered (lm: LoweredModule) : AotModule =
        use buf = new Encoding.CodeBuffer()
        let a = Asm(buf)
        let relocs = ResizeArray<SymbolReloc>()
        let symbols = ResizeArray<SymbolDef>()

        // Pre-allocate labels for all defined functions in this module
        let definedFuncLabels = Dictionary<int, Label>()
        for lf in lm.Functions do
            definedFuncLabels.[lf.FuncIdx] <- a.NewLabel()

        // Emit each function, 16-byte aligned
        for lf in lm.Functions do
            let pad = (16 - (a.Position % 16)) % 16
            if pad > 0 then a.Emit(Masm.nops pad)
            let startOff = a.Position
            a.Bind definedFuncLabels.[lf.FuncIdx]
            emitFunction lm lf a definedFuncLabels relocs
            let size = a.Position - startOff
            let symName =
                if lf.FuncIdx >= 0 && lf.FuncIdx < lm.FuncSymbolNames.Length then lm.FuncSymbolNames.[lf.FuncIdx]
                else lf.Name
            symbols.Add
                { Name = symName
                  Section = ".text"
                  Offset = startOff
                  Size = size
                  IsExported = true
                  IsNoAllocSysV = false
                  IsNoAllocSysVHelper = false
                  Align = 16 }

        a.CheckResolved()

        // Add global data symbols (.rodata and .data)
        for g in lm.Globals do
            symbols.Add
                { Name = g.SymbolName
                  Section = g.Section
                  Offset = g.Offset
                  Size = g.Size
                  IsExported = false
                  IsNoAllocSysV = false
                  IsNoAllocSysVHelper = false
                  Align = g.Align }

        let dataRelocs =
            lm.DataRelocs
            |> Array.map (fun r ->
                { Section = r.Section
                  Offset = r.Offset
                  Symbol = r.TargetSymbol
                  Addend = r.Addend } : DataReloc)

        { emptyModule Target.current with
            Text = buf.ToArray()
            Rodata = lm.Rodata
            Data = lm.Data
            Symbols = symbols.ToArray()
            Relocations = relocs.ToArray()
            DataRelocations = dataRelocs }

    /// End-to-end pure freestanding pipeline:
    ///   LLVM bitcode bytes -> LlvmModule -> Rbt.Compiler.Core SsaFunc -> Batch 1+2 Optimizer -> AotModule.
    let compileBitcode (runOpt: bool) (bytes: byte[]) : Result<AotModule * LoweredModule, string> =
        match LlvmBitcodeReader.parseBitcode bytes with
        | Error e -> Error e
        | Ok llvmMod ->
            let lowered = LlvmToCore.lowerModule runOpt llvmMod
            let aot = compileLowered lowered
            Ok (aot, lowered)
