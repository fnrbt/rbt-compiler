module TestCps.CoreOptTests

open Rbt.Compiler.Core

// =============================================================================
// Helpers: Expect, Mock Target Ops, SSA Builder, and Reference SSA Interpreter
// =============================================================================

let private expect (label: string) (cond: bool) : int =
    if cond then
        printfn "  PASS: %s" label
        0
    else
        printfn "  FAIL: %s" label
        1

/// Mock GPU/target custom operations used to test generic OpTraits & interleaved target passes.
type private MockTargetOp =
    | TexFetch          // high-latency pure texture/buffer fetch (400 cycles)
    | IMad              // fused integer multiply-add: a * b + c
    | UniformScale      // pure uniform scaling op: a * 3 + 1
    | CustomFma         // custom target FMA hook target: a * b + c
    | CustomBarrier     // custom barrier op for IsBarrier callback testing

let private mockTraits : OpTraits<MockTargetOp> =
    { EffectOf = fun op ->
        match op with
        | TexFetch -> ReadMemory
        | IMad -> Pure
        | UniformScale -> Pure
        | CustomFma -> Pure
        | CustomBarrier -> Pure
      IsCommutative = fun _ -> false
      OpTag = fun op ->
        match op with
        | TexFetch -> 1
        | IMad -> 2
        | UniformScale -> 3
        | CustomFma -> 4
        | CustomBarrier -> 5
      CustomEquals = fun a b -> a = b
      EvalConst = fun op args ->
        match op with
        | IMad when args.Length = 3 ->
            match args.[0], args.[1], args.[2] with
            | ConstVal.CInt a, ConstVal.CInt b, ConstVal.CInt c -> ValueSome (ConstVal.CInt (a * b + c))
            | _ -> ValueNone
        | UniformScale when args.Length = 1 ->
            match args.[0] with
            | ConstVal.CInt a -> ValueSome (ConstVal.CInt (a * 3L + 1L))
            | _ -> ValueNone
        | CustomFma when args.Length = 3 ->
            match args.[0], args.[1], args.[2] with
            | ConstVal.CFloat a, ConstVal.CFloat b, ConstVal.CFloat c -> ValueSome (ConstVal.CFloat (a * b + c))
            | _ -> ValueNone
        | _ -> ValueNone
      TryFuse = fun op args lookupDef ->
        // Custom target fusion hook: Add(Mul(a, b), c) -> Custom IMad(a, b, c)
        match op with
        | Add when args.Length = 2 ->
            match lookupDef args.[0] with
            | ValueSome d when d.Op = Mul && d.Effect = Pure && d.Args.Length = 2 ->
                ValueSome (Custom IMad, [| d.Args.[0]; d.Args.[1]; args.[1] |])
            | _ ->
                match lookupDef args.[1] with
                | ValueSome d when d.Op = Mul && d.Effect = Pure && d.Args.Length = 2 ->
                    ValueSome (Custom IMad, [| d.Args.[0]; d.Args.[1]; args.[0] |])
                | _ -> ValueNone
        | _ -> ValueNone }

/// Tiny imperative builder for constructing readable test SsaFunc<'Op> instances.
type private FuncBuilder<'Op>(traits: OpTraits<'Op>, blockCount: int) =
    let mutable nextVReg = 0
    let mutable nextInstr = 0
    let paramBuf = ResizeArray<VRegId>()
    let paramClasses = ResizeArray<VRegId * int>()
    let phisByBlk = Array.init blockCount (fun _ -> ResizeArray<SsaPhi>())
    let instrsByBlk = Array.init blockCount (fun _ -> ResizeArray<SsaInstr<'Op>>())
    let termsByBlk = Array.create blockCount Unreachable
    let hasBlock = Array.zeroCreate<bool> blockCount

    member _.NewVReg() =
        let v = VRegId.ofIndex nextVReg
        nextVReg <- nextVReg + 1
        v

    member this.Param(?regClass: int) =
        let v = this.NewVReg()
        paramBuf.Add(v)
        paramClasses.Add(v, defaultArg regClass 0)
        v

    member _.Block(b: int) =
        hasBlock.[b] <- true
        BlockId.ofIndex b

    member this.Phi(b: int, incoming: (int * VRegId) list) =
        hasBlock.[b] <- true
        let r = this.NewVReg()
        let inc = incoming |> List.map (fun (p, v) -> { Pred = BlockId.ofIndex p; Value = v }) |> Array.ofList
        phisByBlk.[b].Add({ OrigVar = r; Result = r; Incoming = inc })
        r

    member _.AddPhi(b: int, res: VRegId, incoming: (int * VRegId) list) =
        hasBlock.[b] <- true
        let inc = incoming |> List.map (fun (p, v) -> { Pred = BlockId.ofIndex p; Value = v }) |> Array.ofList
        phisByBlk.[b].Add({ OrigVar = res; Result = res; Incoming = inc })

    member this.Emit(b: int, op: CoreOp<'Op>, args: VRegId[], ?effect: EffectKind, ?regClass: int) =
        hasBlock.[b] <- true
        let dst = this.NewVReg()
        let id = InstrId.ofIndex nextInstr
        nextInstr <- nextInstr + 1
        let eff = defaultArg effect (SsaGraph.defaultEffectOf traits op)
        let rc = defaultArg regClass 0
        instrsByBlk.[b].Add({ Id = id; Op = op; Dst = dst; Args = args; Effect = eff; RegClass = rc })
        dst

    member _.EmitVoid(b: int, op: CoreOp<'Op>, args: VRegId[], ?effect: EffectKind) =
        hasBlock.[b] <- true
        let id = InstrId.ofIndex nextInstr
        nextInstr <- nextInstr + 1
        let eff = defaultArg effect (SsaGraph.defaultEffectOf traits op)
        instrsByBlk.[b].Add({ Id = id; Op = op; Dst = VRegId.invalid; Args = args; Effect = eff; RegClass = 0 })

    member _.Term(b: int, term: SsaTerm) =
        hasBlock.[b] <- true
        termsByBlk.[b] <- term

    member _.Build(entry: int) : SsaFunc<'Op> =
        let blocks = DenseMap.createForBlocks blockCount
        for b = 0 to blockCount - 1 do
            if hasBlock.[b] then
                let bid = BlockId.ofIndex b
                DenseMap.set blocks bid
                    { Id = bid
                      Phis = phisByBlk.[b].ToArray()
                      Instrs = instrsByBlk.[b].ToArray()
                      Term = termsByBlk.[b] }
        let prc = DenseMap.createForVRegs nextVReg
        for (v, rc) in paramClasses do
            DenseMap.set prc v rc
        { Entry = BlockId.ofIndex entry
          BlockCount = blockCount
          VRegCount = nextVReg
          NextInstrId = nextInstr
          Params = paramBuf.ToArray()
          ParamRegClasses = prc
          Blocks = blocks }

/// Reference SSA interpreter for proving exact semantic equivalence before & after optimization.
type private EvalResult =
    { RetVal: ConstVal option
      Memory: int64[]
      SideEffectLog: string list }

let private evalSsaFunc
    (traits: OpTraits<MockTargetOp>)
    (fn: SsaFunc<MockTargetOp>)
    (paramVals: ConstVal[])
    (initMem: int64[]) : EvalResult =
    let mem = Array.copy initMem
    let env = Array.create (max 1 fn.VRegCount) (ConstVal.CInt 0L)
    let log = ResizeArray<string>()

    for i = 0 to min fn.Params.Length paramVals.Length - 1 do
        env.[VRegId.index fn.Params.[i]] <- paramVals.[i]

    let asInt (v: ConstVal) =
        match v with
        | ConstVal.CInt x -> x
        | ConstVal.CBool b -> if b then 1L else 0L
        | ConstVal.CFloat f -> int64 f

    let asBool (v: ConstVal) =
        match v with
        | ConstVal.CBool b -> b
        | ConstVal.CInt x -> x <> 0L
        | ConstVal.CFloat f -> f <> 0.0

    let mutable curBlk = fn.Entry
    let mutable prevBlk = BlockId.invalid
    let mutable steps = 0
    let mutable retVal : ConstVal option = None
    let mutable running = true

    while running && steps < 50000 do
        steps <- steps + 1
        match DenseMap.tryGet fn.Blocks curBlk with
        | ValueNone -> failwithf "Interpreter jumped to missing block %d" (BlockId.index curBlk)
        | ValueSome blk ->
            // 1. Evaluate all phis in parallel using `prevBlk`
            if blk.Phis.Length > 0 then
                let phiVals = Array.zeroCreate<ConstVal> blk.Phis.Length
                for pi = 0 to blk.Phis.Length - 1 do
                    let phi = blk.Phis.[pi]
                    let mutable matched = false
                    for inc in phi.Incoming do
                        if BlockId.index inc.Pred = BlockId.index prevBlk then
                            phiVals.[pi] <- env.[VRegId.index inc.Value]
                            matched <- true
                    if not matched then
                        failwithf "Phi in block %d missing incoming for pred %d" (BlockId.index curBlk) (BlockId.index prevBlk)
                for pi = 0 to blk.Phis.Length - 1 do
                    env.[VRegId.index blk.Phis.[pi].Result] <- phiVals.[pi]

            // 2. Evaluate instructions in order
            for ins in blk.Instrs do
                let argVals = ins.Args |> Array.map (fun a -> env.[VRegId.index a])
                match ins.Op with
                | Load ->
                    let idx = int (asInt argVals.[0])
                    let loaded = if idx >= 0 && idx < mem.Length then mem.[idx] else 0L
                    if VRegId.isValid ins.Dst then env.[VRegId.index ins.Dst] <- ConstVal.CInt loaded
                | Store ->
                    let idx = int (asInt argVals.[0])
                    let v = asInt argVals.[1]
                    if idx >= 0 && idx < mem.Length then mem.[idx] <- v
                    log.Add(sprintf "ST[%d]=%d" idx v)
                | Call tag ->
                    let s = argVals |> Array.map (fun x -> sprintf "%d" (asInt x)) |> String.concat ","
                    log.Add(sprintf "CALL(%d:%s)" tag s)
                    let res = (int64 tag) + (argVals |> Array.sumBy asInt)
                    if VRegId.isValid ins.Dst then env.[VRegId.index ins.Dst] <- ConstVal.CInt res
                | Fence ->
                    log.Add("FENCE")
                | Custom CustomBarrier ->
                    log.Add("CUSTOM_BARRIER")
                | Cast _ | BitCast _ ->
                    if VRegId.isValid ins.Dst then env.[VRegId.index ins.Dst] <- argVals.[0]
                | Custom TexFetch ->
                    let idx = int (asInt argVals.[0])
                    let tex = if idx >= 0 && idx < mem.Length then mem.[idx] * 2L + 7L else 7L
                    if VRegId.isValid ins.Dst then env.[VRegId.index ins.Dst] <- ConstVal.CInt tex
                | _ ->
                    match SsaGraph.evalConstOp traits ins.Op argVals with
                    | ValueSome cv ->
                        if VRegId.isValid ins.Dst then env.[VRegId.index ins.Dst] <- cv
                    | ValueNone ->
                        match ins.Op, argVals with
                        | FAdd, [| ConstVal.CFloat a; ConstVal.CFloat b |] ->
                            if VRegId.isValid ins.Dst then env.[VRegId.index ins.Dst] <- ConstVal.CFloat (a + b)
                        | FSub, [| ConstVal.CFloat a; ConstVal.CFloat b |] ->
                            if VRegId.isValid ins.Dst then env.[VRegId.index ins.Dst] <- ConstVal.CFloat (a - b)
                        | FMul, [| ConstVal.CFloat a; ConstVal.CFloat b |] ->
                            if VRegId.isValid ins.Dst then env.[VRegId.index ins.Dst] <- ConstVal.CFloat (a * b)
                        | FDiv, [| ConstVal.CFloat a; ConstVal.CFloat b |] ->
                            if VRegId.isValid ins.Dst then env.[VRegId.index ins.Dst] <- ConstVal.CFloat (a / b)
                        | FNeg, [| ConstVal.CFloat a |] ->
                            if VRegId.isValid ins.Dst then env.[VRegId.index ins.Dst] <- ConstVal.CFloat (-a)
                        | Fma, [| ConstVal.CFloat a; ConstVal.CFloat b; ConstVal.CFloat c |] ->
                            if VRegId.isValid ins.Dst then env.[VRegId.index ins.Dst] <- ConstVal.CFloat (System.Math.FusedMultiplyAdd(a, b, c))
                        | FMin, [| ConstVal.CFloat a; ConstVal.CFloat b |] ->
                            if VRegId.isValid ins.Dst then env.[VRegId.index ins.Dst] <- ConstVal.CFloat (SsaGraph.ieeeFMin a b)
                        | FMax, [| ConstVal.CFloat a; ConstVal.CFloat b |] ->
                            if VRegId.isValid ins.Dst then env.[VRegId.index ins.Dst] <- ConstVal.CFloat (SsaGraph.ieeeFMax a b)
                        | FClamp, [| ConstVal.CFloat x; ConstVal.CFloat lo; ConstVal.CFloat hi |] ->
                            if VRegId.isValid ins.Dst then env.[VRegId.index ins.Dst] <- ConstVal.CFloat (SsaGraph.ieeeFMin (SsaGraph.ieeeFMax x lo) hi)
                        | _ ->
                            failwithf "Eval failed for op %A" ins.Op

            // 3. Branch / Return
            match blk.Term with
            | Jump t ->
                prevBlk <- curBlk
                curBlk <- t
            | Branch(c, t, f) ->
                prevBlk <- curBlk
                curBlk <- if asBool env.[VRegId.index c] then t else f
            | Return (ValueSome v) ->
                retVal <- Some env.[VRegId.index v]
                running <- false
            | Return ValueNone ->
                retVal <- None
                running <- false
            | Unreachable ->
                failwith "Executed Unreachable"

    if running then failwith "Interpreter exceeded step budget (infinite loop)"
    { RetVal = retVal; Memory = mem; SideEffectLog = log |> Seq.toList }

let private evalResultsEqual (a: EvalResult) (b: EvalResult) : bool =
    let retEq =
        match a.RetVal, b.RetVal with
        | None, None -> true
        | Some x, Some y -> SsaGraph.constEquals x y
        | _ -> false
    retEq && a.Memory = b.Memory && a.SideEffectLog = b.SideEffectLog

let private countInstrs (fn: SsaFunc<'Op>) : int =
    let cfg = SsaGraph.toCfgView fn
    let mutable c = 0
    for b in Cfg.rpo cfg do
        match DenseMap.tryGet fn.Blocks b with
        | ValueSome blk -> c <- c + blk.Instrs.Length
        | ValueNone -> ()
    c

let private countPhis (fn: SsaFunc<'Op>) : int =
    let cfg = SsaGraph.toCfgView fn
    let mutable c = 0
    for b in Cfg.rpo cfg do
        match DenseMap.tryGet fn.Blocks b with
        | ValueSome blk -> c <- c + blk.Phis.Length
        | ValueNone -> ()
    c

let private countReachableBlocks (fn: SsaFunc<'Op>) : int =
    (Cfg.rpo (SsaGraph.toCfgView fn)).Length

let private verifyDagOrder (costModel: OpCostModel<'Op>) (vregCount: int) (orig: SsaInstr<'Op>[]) (sched: SsaInstr<'Op>[]) : bool =
    if orig.Length <> sched.Length then false
    else
        let dag = Schedule.buildBlockDag costModel vregCount orig
        let posById = System.Collections.Generic.Dictionary<int, int>()
        for i = 0 to sched.Length - 1 do
            posById.[InstrId.index sched.[i].Id] <- i
        let mutable ok = posById.Count = orig.Length
        for u = 0 to orig.Length - 1 do
            let pu = posById.[InstrId.index orig.[u].Id]
            for k = dag.SuccOff.[u] to dag.SuccOff.[u + 1] - 1 do
                let v = dag.SuccNodes.[k]
                let pv = posById.[InstrId.index orig.[v].Id]
                if pu >= pv then ok <- false
        ok

// =============================================================================
// 1. SCCP Tests (Wegman-Zadeck Lattice, Dead Branches, Algebraic & FMA Folding)
// =============================================================================

let private testSccpBranchAndPhiFolding () =
    // B0: c1 = 2; c2 = 3; s = c1 + c2; cmp = (s == 5); br cmp ? B1 : B2
    // B1: v1 = 42; jmp B3
    // B2: v2 = p0 * 99; jmp B3   (unreachable!)
    // B3: res = phi [B1: v1, B2: v2]; ret res
    let b = FuncBuilder(mockTraits, 4)
    let p0 = b.Param()
    let c1 = b.Emit(0, Const (ConstVal.CInt 2L), [||])
    let c2 = b.Emit(0, Const (ConstVal.CInt 3L), [||])
    let s = b.Emit(0, Add, [| c1; c2 |])
    let c5 = b.Emit(0, Const (ConstVal.CInt 5L), [||])
    let cmp = b.Emit(0, CmpEq, [| s; c5 |])
    b.Term(0, Branch(cmp, BlockId.ofIndex 1, BlockId.ofIndex 2))

    let v1 = b.Emit(1, Const (ConstVal.CInt 42L), [||])
    b.Term(1, Jump (BlockId.ofIndex 3))

    let c99 = b.Emit(2, Const (ConstVal.CInt 99L), [||])
    let v2 = b.Emit(2, Mul, [| p0; c99 |])
    b.Term(2, Jump (BlockId.ofIndex 3))

    let res = b.Phi(3, [ (1, v1); (2, v2) ])
    b.Term(3, Return (ValueSome res))

    let fn = b.Build(0)
    let opt = Sccp.run mockTraits fn
    let cleaned = DceCfg.run mockTraits opt

    let okSsa = SsaGraph.verify opt && SsaGraph.verify cleaned
    let b2Pruned = not (DenseMap.contains opt.Blocks (BlockId.ofIndex 2))
    let b0IsJump =
        match DenseMap.tryGet opt.Blocks (BlockId.ofIndex 0) with
        | ValueSome blk -> blk.Term = Jump (BlockId.ofIndex 1)
        | ValueNone -> false
    let noPhisLeft = countPhis opt = 0 && countReachableBlocks cleaned = 1
    let semEq =
        [ -7L; 0L; 123L ]
        |> List.forall (fun x ->
            let r0 = evalSsaFunc mockTraits fn [| ConstVal.CInt x |] [||]
            let r1 = evalSsaFunc mockTraits opt [| ConstVal.CInt x |] [||]
            let r2 = evalSsaFunc mockTraits cleaned [| ConstVal.CInt x |] [||]
            evalResultsEqual r0 r1 && evalResultsEqual r0 r2 && r2.RetVal = Some (ConstVal.CInt 42L))

    expect "SCCP: constant branch folding, unreachable block pruning, executable-edge phi fold"
        (okSsa && b2Pruned && b0IsJump && noPhisLeft && semEq)

let private testSccpAlgebraicAndStrengthReduction () =
    // Exercise: x + 0, x * 1, x * 0, x & 0, x ^ x, neg(neg x), x * 8 -> shl(x, 3),
    //           shl(shl(x, 2), 3) -> shl(x, 5), and(and(x, 0xFF), 0x0F) -> and(x, 0x0F)
    let b = FuncBuilder(mockTraits, 1)
    let x = b.Param()
    let c0 = b.Emit(0, Const (ConstVal.CInt 0L), [||])
    let c1 = b.Emit(0, Const (ConstVal.CInt 1L), [||])
    let c8 = b.Emit(0, Const (ConstVal.CInt 8L), [||])
    let c2 = b.Emit(0, Const (ConstVal.CInt 2L), [||])
    let c3 = b.Emit(0, Const (ConstVal.CInt 3L), [||])
    let cFF = b.Emit(0, Const (ConstVal.CInt 0xFFL), [||])
    let c0F = b.Emit(0, Const (ConstVal.CInt 0x0FL), [||])

    let a1 = b.Emit(0, Add, [| x; c0 |])             // -> x
    let a2 = b.Emit(0, Mul, [| a1; c1 |])            // -> x
    let z1 = b.Emit(0, Mul, [| x; c0 |])             // -> 0
    let z2 = b.Emit(0, And, [| x; c0 |])             // -> 0
    let z3 = b.Emit(0, Xor, [| x; x |])              // -> 0
    let n1 = b.Emit(0, Neg, [| a2 |])
    let n2 = b.Emit(0, Neg, [| n1 |])                // -> x
    let mul8 = b.Emit(0, Mul, [| n2; c8 |])          // -> shl(x, 3)
    let sh1 = b.Emit(0, Shl, [| x; c2 |])
    let sh2 = b.Emit(0, Shl, [| sh1; c3 |])          // -> shl(x, 5)
    let m1 = b.Emit(0, And, [| x; cFF |])
    let m2 = b.Emit(0, And, [| m1; c0F |])           // -> and(x, 0x0F)

    let s1 = b.Emit(0, Add, [| mul8; sh2 |])
    let s2 = b.Emit(0, Add, [| s1; m2 |])
    let s3 = b.Emit(0, Add, [| s2; z1 |])
    let s4 = b.Emit(0, Add, [| s3; z2 |])
    let s5 = b.Emit(0, Add, [| s4; z3 |])
    b.Term(0, Return (ValueSome s5))

    let fn = b.Build(0)
    let opt = DceCfg.run mockTraits (Sccp.run mockTraits fn)
    let blk0 =
        match DenseMap.tryGet opt.Blocks (BlockId.ofIndex 0) with
        | ValueSome blk -> blk
        | ValueNone -> failwith "missing block 0"

    let hasMul = blk0.Instrs |> Array.exists (fun ins -> ins.Op = Mul)
    let hasNeg = blk0.Instrs |> Array.exists (fun ins -> ins.Op = Neg)
    let hasXor = blk0.Instrs |> Array.exists (fun ins -> ins.Op = Xor)
    let hasShl5 =
        blk0.Instrs |> Array.exists (fun ins ->
            match ins.Op with
            | Const (ConstVal.CInt 5L) -> true
            | _ -> false)
    let hasMask0F =
        blk0.Instrs |> Array.exists (fun ins ->
            match ins.Op with
            | Const (ConstVal.CInt 0x0FL) -> true
            | _ -> false)

    let semEq =
        [ 0L; 1L; 7L; 42L; -19L; 0x12345L ]
        |> List.forall (fun v ->
            let r0 = evalSsaFunc mockTraits fn [| ConstVal.CInt v |] [||]
            let r1 = evalSsaFunc mockTraits opt [| ConstVal.CInt v |] [||]
            evalResultsEqual r0 r1)

    expect "SCCP: algebraic identities, strength reduction (mul->shl), shift & mask folding"
        (SsaGraph.verify opt && not hasMul && not hasNeg && not hasXor && hasShl5 && hasMask0F && semEq)

let private testSccpFmaAndCustomFusionAndDivZeroSafety () =
    // Test 1a (Bug 1 Strict IEEE-754 default): Sccp.run (defaultConfig.EnableFmaFusion = false) MUST NOT fuse FMA!
    // Test 1b (Opt-in FMA): Sccp.runWithConfig with EnableFmaFusion = true fuses FAdd(FMul(a, b), c) -> Fma(a, b, c)
    // Test 2: Custom TryFuse hook: Add(Mul(x, y), z) -> Custom IMad(x, y, z)
    // Test 3: SDiv(10, 0) must NOT crash SCCP (stays MayTrap)
    let b1 = FuncBuilder(mockTraits, 1)
    let fa = b1.Param()
    let fb = b1.Param()
    let fc = b1.Param()
    let prod = b1.Emit(0, FMul, [| fa; fb |])
    let sum = b1.Emit(0, FAdd, [| prod; fc |])
    b1.Term(0, Return (ValueSome sum))
    let fmaFn = b1.Build(0)
    let strictOpt = DceCfg.run mockTraits (Sccp.run mockTraits fmaFn)
    let strictHasNoFma =
        not Sccp.defaultConfig.EnableFmaFusion
        && match DenseMap.tryGet strictOpt.Blocks (BlockId.ofIndex 0) with
           | ValueSome blk -> not (blk.Instrs |> Array.exists (fun i -> i.Op = Fma))
           | ValueNone -> false
    let fmaCfg = { Sccp.defaultConfig with EnableFmaFusion = true }
    let fmaOpt = DceCfg.run mockTraits (Sccp.runWithConfig mockTraits fmaCfg fmaFn)
    let hasFma =
        match DenseMap.tryGet fmaOpt.Blocks (BlockId.ofIndex 0) with
        | ValueSome blk -> blk.Instrs |> Array.exists (fun i -> i.Op = Fma)
        | ValueNone -> false
    let fmaEq =
        let r0 = evalSsaFunc mockTraits fmaFn [| ConstVal.CFloat 2.5; ConstVal.CFloat 4.0; ConstVal.CFloat 1.25 |] [||]
        let r1 = evalSsaFunc mockTraits fmaOpt [| ConstVal.CFloat 2.5; ConstVal.CFloat 4.0; ConstVal.CFloat 1.25 |] [||]
        evalResultsEqual r0 r1 && r1.RetVal = Some (ConstVal.CFloat 11.25)

    let b2 = FuncBuilder(mockTraits, 1)
    let ix = b2.Param()
    let iy = b2.Param()
    let iz = b2.Param()
    let iprod = b2.Emit(0, Mul, [| ix; iy |])
    let isum = b2.Emit(0, Add, [| iz; iprod |]) // reversed order -> Custom IMad(ix, iy, iz)
    b2.Term(0, Return (ValueSome isum))
    let imadFn = b2.Build(0)
    let imadOpt = DceCfg.run mockTraits (Sccp.run mockTraits imadFn)
    let hasImad =
        match DenseMap.tryGet imadOpt.Blocks (BlockId.ofIndex 0) with
        | ValueSome blk -> blk.Instrs |> Array.exists (fun i -> i.Op = Custom IMad)
        | ValueNone -> false
    let imadEq =
        let r0 = evalSsaFunc mockTraits imadFn [| ConstVal.CInt 6L; ConstVal.CInt 7L; ConstVal.CInt 5L |] [||]
        let r1 = evalSsaFunc mockTraits imadOpt [| ConstVal.CInt 6L; ConstVal.CInt 7L; ConstVal.CInt 5L |] [||]
        evalResultsEqual r0 r1 && r1.RetVal = Some (ConstVal.CInt 47L)

    // Div by zero safety: must not throw during SCCP!
    let b3 = FuncBuilder(mockTraits, 1)
    let c10 = b3.Emit(0, Const (ConstVal.CInt 10L), [||])
    let c0 = b3.Emit(0, Const (ConstVal.CInt 0L), [||])
    let badDiv = b3.Emit(0, SDiv, [| c10; c0 |])
    b3.Term(0, Return (ValueSome badDiv))
    let divFn = b3.Build(0)
    let divOpt = Sccp.run mockTraits divFn
    let divSafe =
        SsaGraph.verify divOpt
        && match DenseMap.tryGet divOpt.Blocks (BlockId.ofIndex 0) with
           | ValueSome blk -> blk.Instrs |> Array.exists (fun i -> i.Op = SDiv)
           | ValueNone -> false

    expect "SCCP: strict IEEE default (no FMA), opt-in FMA fusion, custom TryFuse IMad hook, and div-by-zero safety"
        (SsaGraph.verify strictOpt && strictHasNoFma && SsaGraph.verify fmaOpt && hasFma && fmaEq
         && SsaGraph.verify imadOpt && hasImad && imadEq && divSafe)

let private testSccpOptimisticLoopConstantPhi () =
    // Loop where k = phi [B0: 7, B1: k] is constant across all loop iterations!
    // Optimistic lattice starts k at Top -> meets 7 -> stays 7!
    let b = FuncBuilder(mockTraits, 3)
    let n = b.Param()
    let c0 = b.Emit(0, Const (ConstVal.CInt 0L), [||])
    let c1 = b.Emit(0, Const (ConstVal.CInt 1L), [||])
    let c7 = b.Emit(0, Const (ConstVal.CInt 7L), [||])
    b.Term(0, Jump (BlockId.ofIndex 1))

    let iPhi = b.NewVReg()
    let kPhi = b.NewVReg()
    let accPhi = b.NewVReg()
    let accNext = b.Emit(1, Add, [| accPhi; kPhi |])
    let iNext = b.Emit(1, Add, [| iPhi; c1 |])
    let cond = b.Emit(1, CmpLt, [| iNext; n |])
    b.Term(1, Branch(cond, BlockId.ofIndex 1, BlockId.ofIndex 2))
    b.AddPhi(1, iPhi, [ (0, c0); (1, iNext) ])
    b.AddPhi(1, kPhi, [ (0, c7); (1, kPhi) ])
    b.AddPhi(1, accPhi, [ (0, c0); (1, accNext) ])

    b.Term(2, Return (ValueSome accNext))

    let fn = b.Build(0)
    let analysis, _, _, _ = Sccp.analyze mockTraits fn
    let kFolded =
        match DenseMap.tryGet analysis.Lattice kPhi with
        | ValueSome (LatticeVal.Const (ConstVal.CInt 7L)) -> true
        | _ -> false
    let opt = DceCfg.run mockTraits (Sccp.run mockTraits fn)
    let semEq =
        [ 1L; 4L; 9L ]
        |> List.forall (fun nv ->
            let r0 = evalSsaFunc mockTraits fn [| ConstVal.CInt nv |] [||]
            let r1 = evalSsaFunc mockTraits opt [| ConstVal.CInt nv |] [||]
            evalResultsEqual r0 r1 && r1.RetVal = Some (ConstVal.CInt (nv * 7L)))
    expect "SCCP: optimistic lattice folds loop-invariant constant phi (Top meet 7 = 7)"
        (kFolded && SsaGraph.verify opt && countPhis opt = 2 && semEq)

// =============================================================================
// 2. GVN Tests (Dom-Tree Scoped CSE, Commutativity, Memory Ordering)
// =============================================================================

let private testGvnCrossBlockCommutativeAndScoping () =
    // B0 (dominates B1, B2, B3):
    //   e0 = a + b
    //   cond = a < b
    //   br cond ? B1 : B2
    // B1 (then):
    //   e1 = b + a       // redundant with e0 (commutative!) -> eliminated
    //   s1 = a * b       // only in B1 (MUST NOT be visible in B2!)
    //   r1 = e1 + s1
    //   jmp B3
    // B2 (else):
    //   e2 = b + a       // redundant with e0 -> eliminated
    //   s2 = b * a       // sibling of B1 -> MUST NOT be replaced by B1's s1!
    //   r2 = e2 + s2
    //   jmp B3
    // B3 (join):
    //   p = phi [B1: r1, B2: r2]
    //   e3 = b + a       // redundant with e0 -> eliminated
    //   c2 = b > a       // relational mirror of a < b -> eliminated!
    //   sel = select(c2, p, e3)
    //   out = sel + e3
    //   ret out
    let b = FuncBuilder(mockTraits, 4)
    let pa = b.Param()
    let pb = b.Param()

    let e0 = b.Emit(0, Add, [| pa; pb |])
    let cond = b.Emit(0, CmpLt, [| pa; pb |])
    b.Term(0, Branch(cond, BlockId.ofIndex 1, BlockId.ofIndex 2))

    let e1 = b.Emit(1, Add, [| pb; pa |])
    let s1 = b.Emit(1, Mul, [| pa; pb |])
    let r1 = b.Emit(1, Add, [| e1; s1 |])
    b.Term(1, Jump (BlockId.ofIndex 3))

    let e2 = b.Emit(2, Add, [| pb; pa |])
    let s2 = b.Emit(2, Mul, [| pb; pa |])
    let r2 = b.Emit(2, Add, [| e2; s2 |])
    b.Term(2, Jump (BlockId.ofIndex 3))

    let phiR = b.Phi(3, [ (1, r1); (2, r2) ])
    let e3 = b.Emit(3, Add, [| pb; pa |])
    let c2 = b.Emit(3, CmpGt, [| pb; pa |])
    let sel = b.Emit(3, Select, [| c2; phiR; e3 |])
    let out = b.Emit(3, Add, [| sel; e3 |])
    b.Term(3, Return (ValueSome out))

    let fn = b.Build(0)
    let opt = Gvn.run mockTraits fn

    let okSsa = SsaGraph.verify opt
    let reduced = countInstrs opt <= countInstrs fn - 4 // e1, e2, e3, c2 all eliminated!
    // Verify s2 is STILL in B2 (scoping preserved!)
    let b2HasMul =
        match DenseMap.tryGet opt.Blocks (BlockId.ofIndex 2) with
        | ValueSome blk -> blk.Instrs |> Array.exists (fun i -> i.Op = Mul)
        | ValueNone -> false

    let semEq =
        [ (3L, 5L); (10L, 4L); (0L, 0L); (-4L, 9L) ]
        |> List.forall (fun (x, y) ->
            let r0 = evalSsaFunc mockTraits fn [| ConstVal.CInt x; ConstVal.CInt y |] [||]
            let r1 = evalSsaFunc mockTraits opt [| ConstVal.CInt x; ConstVal.CInt y |] [||]
            evalResultsEqual r0 r1)

    expect "GVN: cross-block commutative CSE, relational mirror CSE, and strict dom-tree sibling scoping"
        (okSsa && reduced && b2HasMul && semEq)

let private testGvnPreservesMemoryOrdering () =
    // Load(addr), Store(addr, 99), Load(addr) -> the two loads MUST NOT be CSE'd across Store!
    let b = FuncBuilder(mockTraits, 1)
    let addr = b.Param()
    let c99 = b.Emit(0, Const (ConstVal.CInt 99L), [||])
    let l1 = b.Emit(0, Load, [| addr |])
    b.EmitVoid(0, Store, [| addr; c99 |])
    let l2 = b.Emit(0, Load, [| addr |])
    let sum = b.Emit(0, Add, [| l1; l2 |])
    b.Term(0, Return (ValueSome sum))

    let fn = b.Build(0)
    let optDefault = Gvn.run mockTraits fn
    let optIntraRead = Gvn.runWithConfig mockTraits { Gvn.defaultConfig with CseBlockReadsBetweenWrites = true } fn

    let rOrig = evalSsaFunc mockTraits fn [| ConstVal.CInt 0L |] [| 10L |]
    let rDef = evalSsaFunc mockTraits optDefault [| ConstVal.CInt 0L |] [| 10L |]
    let rIntra = evalSsaFunc mockTraits optIntraRead [| ConstVal.CInt 0L |] [| 10L |]

    expect "GVN: preserves Load/Store memory ordering (never CSEs Load across Store)"
        (SsaGraph.verify optDefault
         && SsaGraph.verify optIntraRead
         && evalResultsEqual rOrig rDef
         && evalResultsEqual rOrig rIntra
         && rDef.RetVal = Some (ConstVal.CInt 109L))

let private testGvnDuplicatePhisAndCrossLoopCse () =
    // B0: br cond ? B1 : B2
    // B1: x1 = a + b; jmp B3
    // B2: x2 = a * b; jmp B3
    // B3 (loop header):
    //   p1 = phi [B1: x1, B2: x2, B3: p1Next]
    //   p2 = phi [B1: x1, B2: x2, B3: p2Next] -- Wait: test identical phis in a diamond join + cross-loop CSE!
    // Diamond join B3 has two identical phis p1 and p2, plus pre-loop `e0 = a + b` reused inside loop B4 as `b + a`!
    let b = FuncBuilder(mockTraits, 6)
    let a = b.Param()
    let bp = b.Param()
    let n = b.Param()
    let c0 = b.Emit(0, Const (ConstVal.CInt 0L), [||])
    let c1 = b.Emit(0, Const (ConstVal.CInt 1L), [||])
    let e0 = b.Emit(0, Add, [| a; bp |])
    let flag = b.Emit(0, CmpGt, [| a; bp |])
    b.Term(0, Branch(flag, BlockId.ofIndex 1, BlockId.ofIndex 2))

    let v1 = b.Emit(1, Sub, [| a; bp |])
    b.Term(1, Jump (BlockId.ofIndex 3))

    let v2 = b.Emit(2, Sub, [| bp; a |])
    b.Term(2, Jump (BlockId.ofIndex 3))

    let p1 = b.Phi(3, [ (1, v1); (2, v2) ])
    let p2 = b.Phi(3, [ (2, v2); (1, v1) ]) // identical incoming set in opposite order!
    let joinSum = b.Emit(3, Add, [| p1; p2 |])
    b.Term(3, Jump (BlockId.ofIndex 4))

    let iPhi = b.NewVReg()
    let accPhi = b.NewVReg()
    let dupInLoop = b.Emit(4, Add, [| bp; a |]) // cross-loop CSE with e0 in B0!
    let step = b.Emit(4, Add, [| dupInLoop; joinSum |])
    let accNext = b.Emit(4, Add, [| accPhi; step |])
    let iNext = b.Emit(4, Add, [| iPhi; c1 |])
    let lc = b.Emit(4, CmpLt, [| iNext; n |])
    b.Term(4, Branch(lc, BlockId.ofIndex 4, BlockId.ofIndex 5))
    b.AddPhi(4, iPhi, [ (3, c0); (4, iNext) ])
    b.AddPhi(4, accPhi, [ (3, c0); (4, accNext) ])

    b.Term(5, Return (ValueSome accNext))
    ignore e0

    let fn = b.Build(0)
    let opt = Gvn.run mockTraits fn
    let b3Phis = match DenseMap.tryGet opt.Blocks (BlockId.ofIndex 3) with ValueSome blk -> blk.Phis.Length | ValueNone -> -1
    let b4InstrsOrig = match DenseMap.tryGet fn.Blocks (BlockId.ofIndex 4) with ValueSome blk -> blk.Instrs.Length | ValueNone -> -1
    let b4InstrsOpt = match DenseMap.tryGet opt.Blocks (BlockId.ofIndex 4) with ValueSome blk -> blk.Instrs.Length | ValueNone -> -1
    let semEq =
        [ (8L, 3L, 4L); (2L, 9L, 3L) ]
        |> List.forall (fun (av, bv, nv) ->
            let args = [| ConstVal.CInt av; ConstVal.CInt bv; ConstVal.CInt nv |]
            evalResultsEqual (evalSsaFunc mockTraits fn args [||]) (evalSsaFunc mockTraits opt args [||]))

    expect "GVN: duplicate phi deduplication (order-independent) + cross-loop CSE"
        (SsaGraph.verify opt && b3Phis = 1 && b4InstrsOpt = b4InstrsOrig - 1 && semEq)

// =============================================================================
// 3. LICM Tests (Preheader Reuse/Synthesis, Nested Loops, Safety, Pressure Cap)
// =============================================================================

let private testLicmHoistingAndPreheaderSynthesis () =
    // B0 (conditional entry into loop, so NO dedicated preheader exists!):
    //   br (n > 0) ? B1 : B3
    // B1 (loop header):
    //   i = phi [B0: 0, B2: iNext]
    //   acc = phi [B0: 0, B2: accNext]
    //   cond = i < n
    //   br cond ? B2 : B3
    // B2 (loop body):
    //   inv1 = a * b           // loop-invariant!
    //   inv2 = inv1 + c        // transitively loop-invariant!
    //   accNext = acc + inv2
    //   iNext = i + 1
    //   jmp B1
    // B3 (exit):
    //   res = phi [B0: 0, B1: acc]
    //   ret res
    let b = FuncBuilder(mockTraits, 4)
    let n = b.Param()
    let a = b.Param()
    let bp = b.Param()
    let c = b.Param()
    let c0 = b.Emit(0, Const (ConstVal.CInt 0L), [||])
    let c1 = b.Emit(0, Const (ConstVal.CInt 1L), [||])
    let pos = b.Emit(0, CmpGt, [| n; c0 |])
    b.Term(0, Branch(pos, BlockId.ofIndex 1, BlockId.ofIndex 3))

    let iPhi = b.NewVReg()
    let accPhi = b.NewVReg()
    let cond = b.Emit(1, CmpLt, [| iPhi; n |])
    b.Term(1, Branch(cond, BlockId.ofIndex 2, BlockId.ofIndex 3))

    let inv1 = b.Emit(2, Mul, [| a; bp |])
    let inv2 = b.Emit(2, Add, [| inv1; c |])
    let accNext = b.Emit(2, Add, [| accPhi; inv2 |])
    let iNext = b.Emit(2, Add, [| iPhi; c1 |])
    b.Term(2, Jump (BlockId.ofIndex 1))

    b.AddPhi(1, iPhi, [ (0, c0); (2, iNext) ])
    b.AddPhi(1, accPhi, [ (0, c0); (2, accNext) ])

    let res = b.Phi(3, [ (0, c0); (1, accPhi) ])
    b.Term(3, Return (ValueSome res))

    let fn = b.Build(0)
    let opt = Licm.run mockTraits fn

    let okSsa = SsaGraph.verify opt
    let preheaderSynthesized = opt.BlockCount = 5
    let bodyHasNoMul =
        match DenseMap.tryGet opt.Blocks (BlockId.ofIndex 2) with
        | ValueSome blk -> not (blk.Instrs |> Array.exists (fun i -> i.Op = Mul))
        | ValueNone -> false
    let phHasBothInv =
        match DenseMap.tryGet opt.Blocks (BlockId.ofIndex 4) with
        | ValueSome blk -> blk.Instrs.Length = 2 && blk.Instrs.[0].Op = Mul && blk.Instrs.[1].Op = Add
        | ValueNone -> false

    let semEq =
        [ (0L, 3L, 4L, 5L); (1L, 3L, 4L, 5L); (6L, 3L, 4L, 5L); (-2L, 3L, 4L, 5L) ]
        |> List.forall (fun (nv, av, bv, cv) ->
            let args = [| ConstVal.CInt nv; ConstVal.CInt av; ConstVal.CInt bv; ConstVal.CInt cv |]
            let r0 = evalSsaFunc mockTraits fn args [||]
            let r1 = evalSsaFunc mockTraits opt args [||]
            evalResultsEqual r0 r1)

    expect "LICM: preheader synthesis on conditional loop entry + transitive invariant chain hoisting"
        (okSsa && preheaderSynthesized && bodyHasNoMul && phHasBothInv && semEq)

let private testLicmNestedLoopAndSafetyAndPressureCap () =
    // Part A: Nested loops (B0 preheader -> B1 outer header -> B2 inner header -> B3 inner body -> B4 outer latch -> B5 exit)
    // Pure invariant `a * b` inside inner body B3 should hoist ALL THE WAY to B0!
    // Side-effecting `Store` and `MayTrap` `SDiv` inside B3 MUST stay in B3!
    let b = FuncBuilder(mockTraits, 6)
    let a = b.Param()
    let bp = b.Param()
    let c0 = b.Emit(0, Const (ConstVal.CInt 0L), [||])
    let c1 = b.Emit(0, Const (ConstVal.CInt 1L), [||])
    let c3 = b.Emit(0, Const (ConstVal.CInt 3L), [||])
    b.Term(0, Jump (BlockId.ofIndex 1))

    let outerI = b.NewVReg()
    let outerAcc = b.NewVReg()
    let outerCond = b.Emit(1, CmpLt, [| outerI; c3 |])
    b.Term(1, Branch(outerCond, BlockId.ofIndex 2, BlockId.ofIndex 5))

    let innerJ = b.NewVReg()
    let innerAcc = b.NewVReg()
    let innerCond = b.Emit(2, CmpLt, [| innerJ; c3 |])
    b.Term(2, Branch(innerCond, BlockId.ofIndex 3, BlockId.ofIndex 4))

    let invMul = b.Emit(3, Mul, [| a; bp |])          // pure invariant -> hoists to B0!
    let trapDiv = b.Emit(3, SDiv, [| a; bp |])        // MayTrap -> MUST NOT hoist!
    let step = b.Emit(3, Add, [| invMul; trapDiv |])
    let innerAccNext = b.Emit(3, Add, [| innerAcc; step |])
    let innerJNext = b.Emit(3, Add, [| innerJ; c1 |])
    b.EmitVoid(3, Store, [| c0; innerAccNext |])      // WriteMemory -> MUST NOT hoist!
    b.Term(3, Jump (BlockId.ofIndex 2))

    let outerINext = b.Emit(4, Add, [| outerI; c1 |])
    b.Term(4, Jump (BlockId.ofIndex 1))

    b.AddPhi(1, outerI, [ (0, c0); (4, outerINext) ])
    b.AddPhi(1, outerAcc, [ (0, c0); (4, innerAcc) ])
    b.AddPhi(2, innerJ, [ (1, c0); (3, innerJNext) ])
    b.AddPhi(2, innerAcc, [ (1, outerAcc); (3, innerAccNext) ])

    b.Term(5, Return (ValueSome outerAcc))

    let nestedFn = b.Build(0)
    let nestedOpt = Licm.run mockTraits nestedFn
    let b3 =
        match DenseMap.tryGet nestedOpt.Blocks (BlockId.ofIndex 3) with
        | ValueSome blk -> blk
        | ValueNone -> failwith "missing B3"
    let b0 =
        match DenseMap.tryGet nestedOpt.Blocks (BlockId.ofIndex 0) with
        | ValueSome blk -> blk
        | ValueNone -> failwith "missing B0"

    let mulHoistedToOuterPh =
        (not (b3.Instrs |> Array.exists (fun i -> i.Op = Mul)))
        && (b0.Instrs |> Array.exists (fun i -> i.Op = Mul))
    let trapAndStoreKeptInInner =
        (b3.Instrs |> Array.exists (fun i -> i.Op = SDiv))
        && (b3.Instrs |> Array.exists (fun i -> i.Op = Store))
    let nestedEq =
        let r0 = evalSsaFunc mockTraits nestedFn [| ConstVal.CInt 12L; ConstVal.CInt 4L |] [| 0L |]
        let r1 = evalSsaFunc mockTraits nestedOpt [| ConstVal.CInt 12L; ConstVal.CInt 4L |] [| 0L |]
        evalResultsEqual r0 r1

    // Part B: Register-pressure hoist cap throttles hoisting when cap is tight
    let bp2 = FuncBuilder(mockTraits, 3)
    let x = bp2.Param()
    let y = bp2.Param()
    let z0 = bp2.Emit(0, Const (ConstVal.CInt 0L), [||])
    let z1 = bp2.Emit(0, Const (ConstVal.CInt 1L), [||])
    let z4 = bp2.Emit(0, Const (ConstVal.CInt 4L), [||])
    bp2.Term(0, Jump (BlockId.ofIndex 1))

    let li = bp2.NewVReg()
    let la = bp2.NewVReg()
    // 5 independent invariants over the same live-in (x, y): each hoist adds +1 net live-in register!
    // Baseline loop live-in: {x, y, z1, z4} = 4 regs.
    let iv1 = bp2.Emit(1, Add, [| x; y |])
    let iv2 = bp2.Emit(1, Sub, [| x; y |])
    let iv3 = bp2.Emit(1, Mul, [| x; y |])
    let iv4 = bp2.Emit(1, Xor, [| x; y |])
    let iv5 = bp2.Emit(1, Or, [| x; y |])
    let t1 = bp2.Emit(1, Add, [| la; iv1 |])
    let t2 = bp2.Emit(1, Add, [| t1; iv2 |])
    let t3 = bp2.Emit(1, Add, [| t2; iv3 |])
    let t4 = bp2.Emit(1, Add, [| t3; iv4 |])
    let t5 = bp2.Emit(1, Add, [| t4; iv5 |])
    let t6 = bp2.Emit(1, Add, [| t5; x |])
    let t7 = bp2.Emit(1, Add, [| t6; y |])
    let liNext = bp2.Emit(1, Add, [| li; z1 |])
    let lc = bp2.Emit(1, CmpLt, [| liNext; z4 |])
    bp2.Term(1, Branch(lc, BlockId.ofIndex 1, BlockId.ofIndex 2))
    bp2.AddPhi(1, li, [ (0, z0); (1, liNext) ])
    bp2.AddPhi(1, la, [ (0, z0); (1, t7) ])
    bp2.Term(2, Return (ValueSome t7))

    let capFn = bp2.Build(0)
    let uncapped = Licm.run mockTraits capFn
    let capped = Licm.runWithConfig mockTraits { Licm.defaultConfig with MaxHoistPressure = ValueSome 6 } capFn

    let phCount (f: SsaFunc<MockTargetOp>) =
        match DenseMap.tryGet f.Blocks (BlockId.ofIndex 0) with
        | ValueSome blk -> blk.Instrs.Length
        | ValueNone -> 0

    let capThrottled = phCount capped = phCount capFn + 2 && phCount uncapped = phCount capFn + 5
    let capEq =
        let r0 = evalSsaFunc mockTraits capFn [| ConstVal.CInt 5L; ConstVal.CInt 9L |] [||]
        let r1 = evalSsaFunc mockTraits uncapped [| ConstVal.CInt 5L; ConstVal.CInt 9L |] [||]
        let r2 = evalSsaFunc mockTraits capped [| ConstVal.CInt 5L; ConstVal.CInt 9L |] [||]
        evalResultsEqual r0 r1 && evalResultsEqual r0 r2

    expect "LICM: nested-loop multi-level hoisting, MayTrap/Store safety, and register-pressure hoist cap"
        (SsaGraph.verify nestedOpt && mulHoistedToOuterPh && trapAndStoreKeptInInner && nestedEq
         && SsaGraph.verify uncapped && SsaGraph.verify capped && capThrottled && capEq)

let private testLicmMultiEntryPreheaderSplitAndInvariantLoads () =
    // Part A: Loop header B3 has TWO outside predecessors (B1 and B2) + back-edge B3 -> B3!
    // Synthesized preheader B5 MUST split B3's phis into preheader phis cleanly!
    let b = FuncBuilder(mockTraits, 5)
    let flag = b.Param()
    let a = b.Param()
    let bp = b.Param()
    let c0 = b.Emit(0, Const (ConstVal.CInt 0L), [||])
    let c1 = b.Emit(0, Const (ConstVal.CInt 1L), [||])
    let c3 = b.Emit(0, Const (ConstVal.CInt 3L), [||])
    b.Term(0, Branch(flag, BlockId.ofIndex 1, BlockId.ofIndex 2))

    let init1 = b.Emit(1, Const (ConstVal.CInt 10L), [||])
    b.Term(1, Jump (BlockId.ofIndex 3))

    let init2 = b.Emit(2, Const (ConstVal.CInt 20L), [||])
    b.Term(2, Jump (BlockId.ofIndex 3))

    let iPhi = b.NewVReg()
    let accPhi = b.NewVReg()
    let inv = b.Emit(3, Mul, [| a; bp |])
    let accNext = b.Emit(3, Add, [| accPhi; inv |])
    let iNext = b.Emit(3, Add, [| iPhi; c1 |])
    let cond = b.Emit(3, CmpLt, [| iNext; c3 |])
    b.Term(3, Branch(cond, BlockId.ofIndex 3, BlockId.ofIndex 4))
    b.AddPhi(3, iPhi, [ (1, c0); (2, c0); (3, iNext) ])
    b.AddPhi(3, accPhi, [ (1, init1); (2, init2); (3, accNext) ])

    b.Term(4, Return (ValueSome accNext))

    let multiFn = b.Build(0)
    let multiOpt = Licm.run mockTraits multiFn
    let phCreatedWithPhis =
        multiOpt.BlockCount = 6
        && match DenseMap.tryGet multiOpt.Blocks (BlockId.ofIndex 5) with
           | ValueSome ph -> ph.Phis.Length = 2 && ph.Instrs.Length = 1 && ph.Instrs.[0].Op = Mul
           | ValueNone -> false
    let multiEq =
        [ (true, 4L, 5L); (false, 4L, 5L) ]
        |> List.forall (fun (f, av, bv) ->
            let args = [| ConstVal.CBool f; ConstVal.CInt av; ConstVal.CInt bv |]
            evalResultsEqual (evalSsaFunc mockTraits multiFn args [||]) (evalSsaFunc mockTraits multiOpt args [||]))

    // Part B: HoistInvariantLoads=true hoists Load from store-free loop, refuses when loop has Store!
    let mkLoadLoop (withStore: bool) =
        let lb = FuncBuilder(mockTraits, 3)
        let addr = lb.Param()
        let z0 = lb.Emit(0, Const (ConstVal.CInt 0L), [||])
        let z1 = lb.Emit(0, Const (ConstVal.CInt 1L), [||])
        let z3 = lb.Emit(0, Const (ConstVal.CInt 3L), [||])
        lb.Term(0, Jump (BlockId.ofIndex 1))

        let li = lb.NewVReg()
        let la = lb.NewVReg()
        let ld = lb.Emit(1, Load, [| addr |])
        let laNext = lb.Emit(1, Add, [| la; ld |])
        if withStore then lb.EmitVoid(1, Store, [| addr; laNext |])
        let liNext = lb.Emit(1, Add, [| li; z1 |])
        let lc = lb.Emit(1, CmpLt, [| liNext; z3 |])
        lb.Term(1, Branch(lc, BlockId.ofIndex 1, BlockId.ofIndex 2))
        lb.AddPhi(1, li, [ (0, z0); (1, liNext) ])
        lb.AddPhi(1, la, [ (0, z0); (1, laNext) ])
        lb.Term(2, Return (ValueSome laNext))
        lb.Build(0)

    let loadCfg = { Licm.defaultConfig with HoistInvariantLoads = true }
    let pureLoadLoop = mkLoadLoop false
    let storeLoadLoop = mkLoadLoop true
    let optPureLoad = Licm.runWithConfig mockTraits loadCfg pureLoadLoop
    let optStoreLoad = Licm.runWithConfig mockTraits loadCfg storeLoadLoop

    let pureLoadHoisted =
        match DenseMap.tryGet optPureLoad.Blocks (BlockId.ofIndex 1) with
        | ValueSome blk -> not (blk.Instrs |> Array.exists (fun i -> i.Op = Load))
        | ValueNone -> false
    let storeLoadKept =
        match DenseMap.tryGet optStoreLoad.Blocks (BlockId.ofIndex 1) with
        | ValueSome blk -> blk.Instrs |> Array.exists (fun i -> i.Op = Load)
        | ValueNone -> false
    let loadEq =
        evalResultsEqual (evalSsaFunc mockTraits pureLoadLoop [| ConstVal.CInt 0L |] [| 11L |]) (evalSsaFunc mockTraits optPureLoad [| ConstVal.CInt 0L |] [| 11L |])
        && evalResultsEqual (evalSsaFunc mockTraits storeLoadLoop [| ConstVal.CInt 0L |] [| 11L |]) (evalSsaFunc mockTraits optStoreLoad [| ConstVal.CInt 0L |] [| 11L |])

    expect "LICM: multi-entry preheader phi splitting + HoistInvariantLoads store-safety"
        (SsaGraph.verify multiOpt && phCreatedWithPhis && multiEq
         && SsaGraph.verify optPureLoad && SsaGraph.verify optStoreLoad
         && pureLoadHoisted && storeLoadKept && loadEq)

// =============================================================================
// 4. DCE + CFG Cleanup + Copy Coalescing Tests
// =============================================================================

let private testDceDeadCyclicPhiAndCfgCleanupAndCoalescing () =
    // B0: copy chain + jump to empty forwarding chain B1 -> B2 -> B3 (loop)
    // B3 (loop):
    //   liveI = phi [B2: 0, B3: liveINext]
    //   deadCycle = phi [B2: 100, B3: deadNext]   // DEAD CYCLIC PHI!
    //   deadNext = deadCycle + 1                  // ONLY feeds deadCycle!
    //   liveINext = liveI + 1
    //   cond = liveINext < pCopy2
    //   br cond ? B3 : B4
    // B4: trivial phi(liveINext, liveINext) -> coalesced; same-target branch -> Jump B5
    // B5: ret result
    // B6: unreachable block
    let b = FuncBuilder(mockTraits, 7)
    let p = b.Param()
    let c0 = b.Emit(0, Const (ConstVal.CInt 0L), [||])
    let c1 = b.Emit(0, Const (ConstVal.CInt 1L), [||])
    let c100 = b.Emit(0, Const (ConstVal.CInt 100L), [||])
    let pCopy1 = b.Emit(0, Copy, [| p |])
    let pCopy2 = b.Emit(0, Copy, [| pCopy1 |])
    let unused = b.Emit(0, Mul, [| pCopy2; c100 |])
    ignore unused
    b.Term(0, Jump (BlockId.ofIndex 1))

    // Empty forwarding chain B1 -> B2 -> B3
    b.Term(1, Jump (BlockId.ofIndex 2))
    b.Term(2, Jump (BlockId.ofIndex 3))

    let liveI = b.NewVReg()
    let deadCycle = b.NewVReg()
    let deadNext = b.Emit(3, Add, [| deadCycle; c1 |])
    let liveINext = b.Emit(3, Add, [| liveI; c1 |])
    let cond = b.Emit(3, CmpLt, [| liveINext; pCopy2 |])
    b.Term(3, Branch(cond, BlockId.ofIndex 3, BlockId.ofIndex 4))
    b.AddPhi(3, liveI, [ (2, c0); (3, liveINext) ])
    b.AddPhi(3, deadCycle, [ (2, c100); (3, deadNext) ])

    // Same-target branch in B4 -> B5
    let triv = b.Phi(4, [ (3, liveINext) ])
    b.Term(4, Branch(cond, BlockId.ofIndex 5, BlockId.ofIndex 5))

    let retCopy = b.Emit(5, Copy, [| triv |])
    b.Term(5, Return (ValueSome retCopy))

    // Unreachable block B6
    let u = b.Emit(6, Const (ConstVal.CInt 999L), [||])
    b.Term(6, Return (ValueSome u))

    let fn = b.Build(0)
    let opt = DceCfg.run mockTraits fn

    let okSsa = SsaGraph.verify opt
    let onlyOnePhiLeft = countPhis opt = 1 // deadCycle & triv eliminated, only liveI remains!
    let blocksCompacted = countReachableBlocks opt = 3 // B0 (entry), B3 (loop), B4+B5 merged (exit)!
    let noCopiesLeft =
        let cfg = SsaGraph.toCfgView opt
        Cfg.rpo cfg
        |> Array.forall (fun bid ->
            match DenseMap.tryGet opt.Blocks bid with
            | ValueSome blk -> not (blk.Instrs |> Array.exists (fun i -> i.Op = Copy))
            | ValueNone -> true)

    let semEq =
        [ 1L; 5L; 12L ]
        |> List.forall (fun x ->
            let r0 = evalSsaFunc mockTraits fn [| ConstVal.CInt x |] [||]
            let r1 = evalSsaFunc mockTraits opt [| ConstVal.CInt x |] [||]
            evalResultsEqual r0 r1 && r1.RetVal = Some (ConstVal.CInt x))

    expect "DCE+CFG: dead cyclic phi elimination, empty-block jump-threading, block merging, copy coalescing"
        (okSsa && onlyOnePhiLeft && blocksCompacted && noCopiesLeft && semEq)

let private testDceClassPreservingCoalescing () =
    let b = FuncBuilder(mockTraits, 1)
    let sgprP = b.Param(regClass = 0)
    let sameCopy = b.Emit(0, Copy, [| sgprP |], regClass = 0)
    let crossCopy = b.Emit(0, Copy, [| sameCopy |], regClass = 1) // SGPR -> VGPR move
    b.Term(0, Return (ValueSome crossCopy))
    let fn = b.Build(0)
    let optKeepCross = DceCfg.coalesceCopies false fn
    let optAll = DceCfg.coalesceCopies true fn
    let keptCross =
        match DenseMap.tryGet optKeepCross.Blocks (BlockId.ofIndex 0) with
        | ValueSome blk -> blk.Instrs.Length = 1 && blk.Instrs.[0].Op = Copy && blk.Instrs.[0].Args.[0] = sgprP
        | ValueNone -> false
    let droppedAll =
        match DenseMap.tryGet optAll.Blocks (BlockId.ofIndex 0) with
        | ValueSome blk -> blk.Instrs.Length = 0
        | ValueNone -> false
    expect "DCE+CFG: class-preserving copy coalescing keeps cross-class moves while collapsing same-class"
        (SsaGraph.verify optKeepCross && SsaGraph.verify optAll && keptCross && droppedAll)

// =============================================================================
// 5. Latency-Aware & Pressure-Aware List Scheduler Tests
// =============================================================================

let private gpuCostModel (budget: int) (throttle: int) : OpCostModel<MockTargetOp> =
    { Schedule.defaultGpuCostModel with
        Latency = fun op ->
            match op with
            | Custom TexFetch -> 400
            | Custom IMad -> 4
            | Custom UniformScale -> 2
            | _ -> Schedule.defaultGpuCostModel.Latency op
        IsHighLatencyLoad = fun op ->
            match op with
            | Load | Custom TexFetch -> true
            | _ -> false
        TargetRegBudget = budget
        PressureThrottleThreshold = throttle
        PressurePenaltyWeight = 128 }

let private testScheduleLatencyHidingLoadHoist () =
    // Original block order:
    //   a0 = x + 1; a1 = a0 + 2; a2 = a1 + 3; a3 = a2 + 4;   (independent ALU chain)
    //   tex = TexFetch(idx)                                   (400-cycle high-latency load!)
    //   res = tex + a3
    // With ample GPU VGPR budget, scheduler MUST hoist TexFetch to position 0 (before ALU chain)
    // so the ALU chain hides latency under the 400-cycle shadow!
    let b = FuncBuilder(mockTraits, 1)
    let x = b.Param()
    let idx = b.Param()
    let c1 = b.Emit(0, Const (ConstVal.CInt 1L), [||])
    let c2 = b.Emit(0, Const (ConstVal.CInt 2L), [||])
    let c3 = b.Emit(0, Const (ConstVal.CInt 3L), [||])
    let c4 = b.Emit(0, Const (ConstVal.CInt 4L), [||])
    let a0 = b.Emit(0, Add, [| x; c1 |])
    let a1 = b.Emit(0, Add, [| a0; c2 |])
    let a2 = b.Emit(0, Add, [| a1; c3 |])
    let a3 = b.Emit(0, Add, [| a2; c4 |])
    let tex = b.Emit(0, Custom TexFetch, [| idx |], effect = Pure)
    let res = b.Emit(0, Add, [| tex; a3 |])
    b.Term(0, Return (ValueSome res))

    let fn = b.Build(0)
    let cm = gpuCostModel 32 24
    let schedFn, stats = Schedule.runWithStats cm fn

    let origBlk =
        match DenseMap.tryGet fn.Blocks (BlockId.ofIndex 0) with
        | ValueSome blk -> blk
        | ValueNone -> failwith "missing orig B0"
    let schedBlk =
        match DenseMap.tryGet schedFn.Blocks (BlockId.ofIndex 0) with
        | ValueSome blk -> blk
        | ValueNone -> failwith "missing sched B0"

    let texPosOrig = origBlk.Instrs |> Array.findIndex (fun i -> i.Op = Custom TexFetch)
    let texPosSched = schedBlk.Instrs |> Array.findIndex (fun i -> i.Op = Custom TexFetch)
    let dagOk = verifyDagOrder cm fn.VRegCount origBlk.Instrs schedBlk.Instrs
    let semEq =
        let r0 = evalSsaFunc mockTraits fn [| ConstVal.CInt 10L; ConstVal.CInt 1L |] [| 5L; 20L |]
        let r1 = evalSsaFunc mockTraits schedFn [| ConstVal.CInt 10L; ConstVal.CInt 1L |] [| 5L; 20L |]
        evalResultsEqual r0 r1

    expect "Schedule: hoists 400-cycle TexFetch early to hide latency under independent ALU"
        (SsaGraph.verify schedFn && dagOk && texPosSched = 0 && texPosSched < texPosOrig && stats.TotalCycles > 0 && semEq)

let private testSchedulePressureThrottlingVsLatency () =
    // 8 independent TexFetch loads (each 400 cycles) whose values are consumed and accumulated into `acc`:
    //   t0 = TexFetch(p0); u0 = t0 + p0;
    //   t1 = TexFetch(p1); u1 = t1 + p1; ... t7, u7;
    //   acc = u0 + u1 + ... + u7
    // High-budget model (budget=32, throttle=28): hoists all 8 TexFetch loads upfront -> high peak live regs!
    // Tight-budget model (budget=6, throttle=4): throttles new TexFetch hoists and drains consumers first ->
    //   strictly lower PeakLiveRegs while maintaining 100% DAG validity and semantic equivalence!
    let b = FuncBuilder(mockTraits, 1)
    let baseIdx = b.Param()
    let c1 = b.Emit(0, Const (ConstVal.CInt 1L), [||])
    let mutable acc = b.Emit(0, Const (ConstVal.CInt 0L), [||])
    for k = 0 to 7 do
        let ck = b.Emit(0, Const (ConstVal.CInt (int64 k)), [||])
        let addr = b.Emit(0, Add, [| baseIdx; ck |])
        let tex = b.Emit(0, Custom TexFetch, [| addr |], effect = Pure)
        let sq = b.Emit(0, Mul, [| tex; tex |])
        let shifted = b.Emit(0, Add, [| sq; c1 |])
        acc <- b.Emit(0, Add, [| acc; shifted |])
    b.Term(0, Return (ValueSome acc))

    let fn = b.Build(0)
    let wideModel = gpuCostModel 64 56
    let tightModel = gpuCostModel 5 4

    let wideFn, wideStats = Schedule.runWithStats wideModel fn
    let tightFn, tightStats = Schedule.runWithStats tightModel fn

    let origBlk =
        match DenseMap.tryGet fn.Blocks (BlockId.ofIndex 0) with
        | ValueSome blk -> blk
        | ValueNone -> failwith "missing B0"
    let wideBlk =
        match DenseMap.tryGet wideFn.Blocks (BlockId.ofIndex 0) with
        | ValueSome blk -> blk
        | ValueNone -> failwith "missing wide B0"
    let tightBlk =
        match DenseMap.tryGet tightFn.Blocks (BlockId.ofIndex 0) with
        | ValueSome blk -> blk
        | ValueNone -> failwith "missing tight B0"

    let dagWide = verifyDagOrder wideModel fn.VRegCount origBlk.Instrs wideBlk.Instrs
    let dagTight = verifyDagOrder tightModel fn.VRegCount origBlk.Instrs tightBlk.Instrs
    let pressureThrottled = tightStats.PeakLiveRegs < wideStats.PeakLiveRegs

    let mem = [| 1L; 2L; 3L; 4L; 5L; 6L; 7L; 8L; 9L; 10L |]
    let rOrig = evalSsaFunc mockTraits fn [| ConstVal.CInt 0L |] mem
    let rWide = evalSsaFunc mockTraits wideFn [| ConstVal.CInt 0L |] mem
    let rTight = evalSsaFunc mockTraits tightFn [| ConstVal.CInt 0L |] mem

    expect "Schedule: tight-budget pressure throttling strictly reduces PeakLiveRegs vs wide latency-hiding"
        (SsaGraph.verify wideFn && SsaGraph.verify tightFn && dagWide && dagTight
         && pressureThrottled && evalResultsEqual rOrig rWide && evalResultsEqual rOrig rTight)

let private testScheduleBarrierAndMemorySafety () =
    // Verify Load -> Store -> Barrier -> Load never reorders across Store or Barrier!
    let b = FuncBuilder(mockTraits, 1)
    let addr = b.Param()
    let c5 = b.Emit(0, Const (ConstVal.CInt 5L), [||])
    let l1 = b.Emit(0, Load, [| addr |])
    b.EmitVoid(0, Store, [| addr; c5 |])
    b.EmitVoid(0, Fence, [||])
    let l2 = b.Emit(0, Load, [| addr |])
    let sum = b.Emit(0, Add, [| l1; l2 |])
    b.Term(0, Return (ValueSome sum))

    let fn = b.Build(0)
    let cm = gpuCostModel 32 24
    let schedFn = Schedule.run cm fn
    let origBlk = match DenseMap.tryGet fn.Blocks (BlockId.ofIndex 0) with ValueSome x -> x | ValueNone -> failwith "missing"
    let schedBlk = match DenseMap.tryGet schedFn.Blocks (BlockId.ofIndex 0) with ValueSome x -> x | ValueNone -> failwith "missing"

    let r0 = evalSsaFunc mockTraits fn [| ConstVal.CInt 0L |] [| 10L |]
    let r1 = evalSsaFunc mockTraits schedFn [| ConstVal.CInt 0L |] [| 10L |]

    expect "Schedule: respects Load/Store/Barrier DAG ordering edges"
        (verifyDagOrder cm fn.VRegCount origBlk.Instrs schedBlk.Instrs && evalResultsEqual r0 r1 && r1.RetVal = Some (ConstVal.CInt 15L))

let private testScheduleWarWawEdges () =
    // Non-SSA block reusing v0:
    //   0: v0 = Const 1
    //   1: v1 = Add(v0, v0)   (RAW 0->1)
    //   2: v0 = Const 2       (WAR 1->2, WAW 0->2)
    //   3: v2 = Add(v0, v1)   (RAW 2->3, RAW 1->3)
    let v0 = VRegId.ofIndex 0
    let v1 = VRegId.ofIndex 1
    let v2 = VRegId.ofIndex 2
    let instrs : SsaInstr<MockTargetOp>[] =
        [| { Id = InstrId.ofIndex 0; Op = Const (ConstVal.CInt 1L); Dst = v0; Args = [||]; Effect = Pure; RegClass = 0 }
           { Id = InstrId.ofIndex 1; Op = Add; Dst = v1; Args = [| v0; v0 |]; Effect = Pure; RegClass = 0 }
           { Id = InstrId.ofIndex 2; Op = Const (ConstVal.CInt 2L); Dst = v0; Args = [||]; Effect = Pure; RegClass = 0 }
           { Id = InstrId.ofIndex 3; Op = Add; Dst = v2; Args = [| v0; v1 |]; Effect = Pure; RegClass = 0 } |]
    let cm = Schedule.defaultCpuCostModel
    let dag = Schedule.buildBlockDag cm 3 instrs
    let hasEdge u v =
        let mutable found = false
        for k = dag.SuccOff.[u] to dag.SuccOff.[u + 1] - 1 do
            if dag.SuccNodes.[k] = v then found <- true
        found
    let liveOut = DenseBitset.createForVRegs 3
    DenseBitset.add liveOut v2
    let sched, _ = Schedule.scheduleBlock cm 3 liveOut instrs
    expect "Schedule: DAG builder enforces RAW, WAR, and WAW edges cleanly"
        (hasEdge 0 1 && hasEdge 1 2 && hasEdge 0 2 && hasEdge 2 3 && hasEdge 1 3
         && verifyDagOrder cm 3 instrs sched)

// =============================================================================
// 6. Register-Pressure-Aware RegAlloc Extensions (SGPR/VGPR + Loop Spill Cost)
// =============================================================================

let private testRegAllocMultiClassOccupancyAndLoopSpillCost () =
    // Build a small CFG with a loop (B0 -> B1 -> B1, B1 -> B2):
    //   VRegs 0, 1: SGPRs (class 0), overlapping [0..10]
    //   VRegs 2, 3, 4: VGPRs (class 1), ALL overlapping [0..10]
    //     - VReg 2 & VReg 3 are used heavily INSIDE loop B1 (depth 1 -> spill cost >= 20)
    //     - VReg 4 is used ONLY outside loop in B0/B2 (depth 0 -> spill cost = 2)
    let succs = DenseMap.createForBlocks 3
    DenseMap.set succs (BlockId.ofIndex 0) [| BlockId.ofIndex 1 |]
    DenseMap.set succs (BlockId.ofIndex 1) [| BlockId.ofIndex 1; BlockId.ofIndex 2 |]
    DenseMap.set succs (BlockId.ofIndex 2) [||]
    let cfg : CfgView = { Entry = BlockId.ofIndex 0; BlockCount = 3; Succs = succs }
    let dom = Dominators.compute cfg

    let blockInstrs = DenseMap.createForBlocks 3
    DenseMap.set blockInstrs (BlockId.ofIndex 0)
        [| { Id = InstrId.ofIndex 0; Defs = [| VRegId.ofIndex 0; VRegId.ofIndex 1; VRegId.ofIndex 4 |]; Uses = [||] } |]
    DenseMap.set blockInstrs (BlockId.ofIndex 1)
        [| { Id = InstrId.ofIndex 1; Defs = [| VRegId.ofIndex 2 |]; Uses = [| VRegId.ofIndex 0; VRegId.ofIndex 3 |] }
           { Id = InstrId.ofIndex 2; Defs = [| VRegId.ofIndex 3 |]; Uses = [| VRegId.ofIndex 1; VRegId.ofIndex 2 |] } |]
    DenseMap.set blockInstrs (BlockId.ofIndex 2)
        [| { Id = InstrId.ofIndex 3; Defs = [||]; Uses = [| VRegId.ofIndex 2; VRegId.ofIndex 3; VRegId.ofIndex 4 |] } |]

    let spillCosts = RegAlloc.computeSpillCosts cfg dom 5 blockInstrs
    let costLoopHot2 = DenseMap.getOr spillCosts (VRegId.ofIndex 2) 0L
    let costLoopHot3 = DenseMap.getOr spillCosts (VRegId.ofIndex 3) 0L
    let costCold4 = DenseMap.getOr spillCosts (VRegId.ofIndex 4) 0L
    let costsOrdered = costLoopHot2 > costCold4 * 5L && costLoopHot3 > costCold4 * 5L

    // Live ranges: all 5 VRegs live across [0 .. 10]
    let ranges = DenseMap.createForVRegs 5
    DenseMap.set ranges (VRegId.ofIndex 0) { VReg = VRegId.ofIndex 0; Start = InstrId.ofIndex 0; End = InstrId.ofIndex 10; RegClass = 0 }
    DenseMap.set ranges (VRegId.ofIndex 1) { VReg = VRegId.ofIndex 1; Start = InstrId.ofIndex 0; End = InstrId.ofIndex 10; RegClass = 0 }
    DenseMap.set ranges (VRegId.ofIndex 2) { VReg = VRegId.ofIndex 2; Start = InstrId.ofIndex 0; End = InstrId.ofIndex 10; RegClass = 1 }
    DenseMap.set ranges (VRegId.ofIndex 3) { VReg = VRegId.ofIndex 3; Start = InstrId.ofIndex 0; End = InstrId.ofIndex 10; RegClass = 1 }
    DenseMap.set ranges (VRegId.ofIndex 4) { VReg = VRegId.ofIndex 4; Start = InstrId.ofIndex 0; End = InstrId.ofIndex 10; RegClass = 1 }

    // Pressure report check (including span-weighted check)
    let pressure = RegAlloc.analyzePressure 5 2 ranges false
    let pressureOk =
        pressure.OverallPeakLive = 5
        && pressure.ByClass.[0].PeakLive = 2
        && pressure.ByClass.[1].PeakLive = 3

    let spans = DenseMap.createForVRegs 5
    DenseMap.set spans (VRegId.ofIndex 2) 4 // vec4 VGPR
    let spanPressure = RegAlloc.analyzePressureWithSpans 5 2 ranges spans false
    let spanPressureOk = spanPressure.ByClass.[1].PeakLive = 6 && spanPressure.OverallPeakLive = 8

    let sgprCfg : RegClassConfig =
        { ClassId = 0
          Regs = [| PhysReg.ofIndex 0; PhysReg.ofIndex 1; PhysReg.ofIndex 2; PhysReg.ofIndex 3 |]
          OccupancyTiers = [| 2; 4 |]
          OccupancySpillThreshold = 0L }

    // Case A: Tight VGPR occupancy tier [| 2; 4 |] with OccupancySpillThreshold = 5L:
    //   Spilling cold VReg 4 (cost=2 <= 5) lets VGPR stay in tight tier 2 (high wavefront occupancy!),
    //   while keeping loop-hot VReg 2 & VReg 3 in registers!
    let vgprTightCfg : RegClassConfig =
        { ClassId = 1
          Regs = [| PhysReg.ofIndex 100; PhysReg.ofIndex 101; PhysReg.ofIndex 102; PhysReg.ofIndex 103 |]
          OccupancyTiers = [| 2; 4 |]
          OccupancySpillThreshold = 5L }

    let resTight = RegAlloc.colorOccupancyAware 5 ranges [| sgprCfg; vgprTightCfg |] spillCosts (DenseMap.createForVRegs 5)
    let v2InReg = match DenseMap.tryGet resTight.Allocations (VRegId.ofIndex 2) with ValueSome (Reg _) -> true | _ -> false
    let v3InReg = match DenseMap.tryGet resTight.Allocations (VRegId.ofIndex 3) with ValueSome (Reg _) -> true | _ -> false
    let v4Spilled = match DenseMap.tryGet resTight.Allocations (VRegId.ofIndex 4) with ValueSome (Spill _) -> true | _ -> false
    let tightTierChosen = resTight.SelectedTierByClass.[0] = 2 && resTight.SelectedTierByClass.[1] = 2
    let tightValid = RegAlloc.verifyNoInterference false 5 ranges resTight.Allocations (DenseMap.createForVRegs 5)

    // Case B: OccupancySpillThreshold = 0L -> widens VGPR to tier 4 with ZERO spills!
    let vgprZeroSpillCfg = { vgprTightCfg with OccupancySpillThreshold = 0L }
    let resWide = RegAlloc.colorOccupancyAware 5 ranges [| sgprCfg; vgprZeroSpillCfg |] spillCosts (DenseMap.createForVRegs 5)
    let wideZeroSpills = resWide.SpillCount = 0 && resWide.SelectedTierByClass.[1] = 4
    let wideValid = RegAlloc.verifyNoInterference false 5 ranges resWide.Allocations (DenseMap.createForVRegs 5)

    // Case C: Existing RegAlloc.colorBitset remains 100% backwards-compatible
    let legacyRes =
        RegAlloc.colorBitset 5 ranges
            [| sgprCfg.Regs; vgprTightCfg.Regs |]
            (DenseMap.createForVRegs 5)
    let legacyOk =
        legacyRes.SpillCount = 0
        && RegAlloc.verifyNoInterference false 5 ranges legacyRes.Allocations (DenseMap.createForVRegs 5)

    expect "RegAlloc: multi-class SGPR/VGPR occupancy-aware coloring, loop-depth spill cost, and pressure report"
        (costsOrdered && pressureOk && spanPressureOk
         && v2InReg && v3InReg && v4Spilled && tightTierChosen && tightValid
         && wideZeroSpills && wideValid && legacyOk)

// =============================================================================
// 7. Full Composed & Interleaved Pipeline Test (Mock Target Pass Between Core Passes)
// =============================================================================

let private testInterleavedCoreAndTargetPipeline () =
    // Realistic kernel combining EVERY optimization opportunity:
    //   B0 (entry):
    //     base = a + b
    //     deadFlag = (10 - 10) == 0   // true constant!
    //     br deadFlag ? B1 : B5       // B5 unreachable!
    //   B1 (pre-loop):
    //     dupBase = b + a             // cross-block commutative CSE with `base`!
    //     texAddr = base + 0          // algebraic identity -> base
    //     jmp B2
    //   B2 (loop header):
    //     i = phi [B1: 0, B3: iNext]
    //     acc = phi [B1: 0, B3: accNext]
    //     deadIdx = phi [B1: 1, B3: deadIdxNext]  // DEAD CYCLIC PHI!
    //     kPhi = phi [B1: 4, B5: 99]              // B5 unreachable -> folds to 4!
    //     cond = i < n
    //     br cond ? B3 : B4
    //   B3 (loop body):
    //     invScale = UniformScale(dupBase)        // loop-invariant pure custom op -> hoists via LICM!
    //     prod = invScale * kPhi                  // loop-invariant -> hoists!
    //     mad = prod + c                          // target pass fuses Mul+Add -> Custom IMad (and hoists)!
    //     // Independent ALU before 400-cycle TexFetch (scheduler hoists TexFetch early!)
    //     w1 = i + 1
    //     w2 = w1 + 2
    //     tex = TexFetch(i)                       // 400-cycle fetch (Pure read-only texture)
    //     termVal = tex + w2
    //     step = termVal + mad
    //     accNext = acc + step
    //     iNext = i + 1
    //     deadIdxNext = deadIdx + 2               // feeds dead cyclic phi -> eliminated by ADCE!
    //     jmp B2
    //   B4 (exit):
    //     ret acc
    //   B5 (unreachable):
    //     dead99 = 99
    //     jmp B2
    let b = FuncBuilder(mockTraits, 6)
    let n = b.Param(regClass = 0)
    let a = b.Param(regClass = 0)
    let bp = b.Param(regClass = 0)
    let c = b.Param(regClass = 0)

    let c0 = b.Emit(0, Const (ConstVal.CInt 0L), [||])
    let c1 = b.Emit(0, Const (ConstVal.CInt 1L), [||])
    let c2 = b.Emit(0, Const (ConstVal.CInt 2L), [||])
    let c4 = b.Emit(0, Const (ConstVal.CInt 4L), [||])
    let c10 = b.Emit(0, Const (ConstVal.CInt 10L), [||])
    let baseVal = b.Emit(0, Add, [| a; bp |])
    let diff = b.Emit(0, Sub, [| c10; c10 |])
    let deadFlag = b.Emit(0, CmpEq, [| diff; c0 |])
    b.Term(0, Branch(deadFlag, BlockId.ofIndex 1, BlockId.ofIndex 5))

    let dupBase = b.Emit(1, Add, [| bp; a |])
    let texAddr = b.Emit(1, Add, [| baseVal; c0 |])
    ignore texAddr
    b.Term(1, Jump (BlockId.ofIndex 2))

    let iPhi = b.NewVReg()
    let accPhi = b.NewVReg()
    let deadIdx = b.NewVReg()
    let kPhi = b.NewVReg()
    let basePhi = b.NewVReg()
    let cond = b.Emit(2, CmpLt, [| iPhi; n |])
    b.Term(2, Branch(cond, BlockId.ofIndex 3, BlockId.ofIndex 4))

    let invScale = b.Emit(3, Custom UniformScale, [| basePhi |], effect = Pure)
    let prod = b.Emit(3, Mul, [| invScale; kPhi |])
    let mad = b.Emit(3, Add, [| prod; c |])
    let w1 = b.Emit(3, Add, [| iPhi; c1 |])
    let w2 = b.Emit(3, Add, [| w1; c2 |])
    let tex = b.Emit(3, Custom TexFetch, [| iPhi |], effect = Pure, regClass = 1)
    let termVal = b.Emit(3, Add, [| tex; w2 |], regClass = 1)
    let step = b.Emit(3, Add, [| termVal; mad |], regClass = 1)
    let accNext = b.Emit(3, Add, [| accPhi; step |], regClass = 1)
    let iNext = b.Emit(3, Add, [| iPhi; c1 |])
    let deadIdxNext = b.Emit(3, Add, [| deadIdx; c2 |])
    b.Term(3, Jump (BlockId.ofIndex 2))

    b.Term(4, Return (ValueSome accPhi))

    let dead99 = b.Emit(5, Const (ConstVal.CInt 99L), [||])
    b.Term(5, Jump (BlockId.ofIndex 2))

    b.AddPhi(2, iPhi, [ (1, c0); (3, iNext); (5, c0) ])
    b.AddPhi(2, accPhi, [ (1, c0); (3, accNext); (5, c0) ])
    b.AddPhi(2, deadIdx, [ (1, c1); (3, deadIdxNext); (5, c1) ])
    b.AddPhi(2, kPhi, [ (1, c4); (3, kPhi); (5, dead99) ])
    b.AddPhi(2, basePhi, [ (1, dupBase); (3, basePhi); (5, baseVal) ])

    let origFn = b.Build(0)

    // Mock target-specific SIMT pass interleaved BETWEEN Gvn, Licm, and Schedule:
    // Annotates pure uniform arithmetic as SGPR (class 0) and TexFetch consumers as VGPR (class 1),
    // and records that it ran!
    let mutable targetPassInvocations = 0
    let mockSimtClassPass : Pass<SsaFunc<MockTargetOp>> =
        fun fn ->
            targetPassInvocations <- targetPassInvocations + 1
            let newBlocks = DenseMap.createForBlocks fn.BlockCount
            for bi = 0 to fn.BlockCount - 1 do
                let bid = BlockId.ofIndex bi
                match DenseMap.tryGet fn.Blocks bid with
                | ValueSome blk ->
                    let newInstrs =
                        blk.Instrs
                        |> Array.map (fun ins ->
                            match ins.Op with
                            | Custom UniformScale | Custom IMad -> { ins with RegClass = 0 }
                            | Custom TexFetch -> { ins with RegClass = 1 }
                            | _ -> ins)
                    DenseMap.set newBlocks bid { blk with Instrs = newInstrs }
                | ValueNone -> ()
            { fn with Blocks = newBlocks }

    let cm = gpuCostModel 32 24
    let noFmaSccp = { Sccp.defaultConfig with EnableStrengthReduction = false }
    // Interleave: [SCCP -> DCE+CFG -> GVN] -> mockSimtClassPass -> [LICM -> DCE+CFG -> Schedule] (verified after every pass)
    let interleavedRound =
        Pipeline.interleave
            [| Pipeline.withVerify "SCCP" (Sccp.runWithConfig mockTraits noFmaSccp)
               Pipeline.withVerify "DCE+CFG" (DceCfg.run mockTraits)
               Pipeline.withVerify "GVN" (Gvn.run mockTraits) |]
            (Pipeline.withVerify "MockSimtClass" mockSimtClassPass)
            [| Pipeline.withVerify "LICM" (Licm.run mockTraits)
               Pipeline.withVerify "DCE+CFG" (DceCfg.run mockTraits) |]

    let fullPipeline =
        Pipeline.compose
            (Pipeline.fixpointByFingerprint 4 (SsaGraph.fingerprint mockTraits) interleavedRound)
            (Pipeline.withVerify "Schedule" (Schedule.run cm))

    let optFn = fullPipeline origFn

    let okSsa = SsaGraph.verify optFn
    let targetPassRan = targetPassInvocations >= 1
    let deadBlockGone = not (DenseMap.contains optFn.Blocks (BlockId.ofIndex 5))
    let phisReduced = countPhis optFn = 2 // only iPhi & accPhi remain; deadIdx & kPhi eliminated!
    let loopBody =
        match DenseMap.tryGet optFn.Blocks (BlockId.ofIndex 3) with
        | ValueSome blk -> blk
        | ValueNone -> failwith "missing loop body B3"
    let hoistedOutOfLoop =
        not (loopBody.Instrs |> Array.exists (fun i -> i.Op = Custom UniformScale || i.Op = Custom IMad))
    let texScheduledFirstInLoop =
        loopBody.Instrs.Length > 0 && loopBody.Instrs.[0].Op = Custom TexFetch

    // Also run Liveness + multi-class SGPR/VGPR RegAlloc on the optimized SSA function!
    let optCfg = SsaGraph.toCfgView optFn
    let optDom = Dominators.compute optCfg
    let optDefUse = SsaGraph.toBlockInstrDefUse optFn
    let regClasses = SsaGraph.collectRegClasses optFn
    let _, ranges = Liveness.computeCfgLiveRanges optCfg optFn.VRegCount regClasses optDefUse
    let spillCosts = RegAlloc.computeSpillCosts optCfg optDom optFn.VRegCount optDefUse
    let sgprCfg : RegClassConfig =
        { ClassId = 0
          Regs = Array.init 16 PhysReg.ofIndex
          OccupancyTiers = [| 8; 16 |]
          OccupancySpillThreshold = 0L }
    let vgprCfg : RegClassConfig =
        { ClassId = 1
          Regs = Array.init 32 (fun i -> PhysReg.ofIndex (100 + i))
          OccupancyTiers = [| 16; 32 |]
          OccupancySpillThreshold = 0L }
    let raRes = RegAlloc.colorOccupancyAware optFn.VRegCount ranges [| sgprCfg; vgprCfg |] spillCosts (DenseMap.createForVRegs optFn.VRegCount)
    let raOk =
        raRes.SpillCount = 0
        && RegAlloc.verifyNoInterference false optFn.VRegCount ranges raRes.Allocations (DenseMap.createForVRegs optFn.VRegCount)

    // Verify standardOptPasses & standardOptPipeline also work seamlessly with VerifyAfterEveryPass = true
    let stdCfg =
        { Pipeline.defaultOptConfig mockTraits with
            ScheduleCostModel = ValueSome cm
            VerifyAfterEveryPass = true }
    let stdPasses = Pipeline.standardOptPasses stdCfg
    let stdOptFn = Pipeline.standardOptPipeline stdCfg origFn
    let stdOk = stdPasses.Length = 8 && SsaGraph.verify stdOptFn

    // Prove semantic equivalence across multiple inputs & memories!
    let mem = [| 3L; 7L; 11L; 19L; 29L; 41L; 53L; 67L |]
    let semEq =
        [ (0L, 2L, 3L, 5L); (1L, 4L, 6L, 10L); (5L, 2L, 7L, -3L); (7L, -1L, 8L, 12L) ]
        |> List.forall (fun (nv, av, bv, cv) ->
            let args = [| ConstVal.CInt nv; ConstVal.CInt av; ConstVal.CInt bv; ConstVal.CInt cv |]
            let rOrig = evalSsaFunc mockTraits origFn args mem
            let rOpt = evalSsaFunc mockTraits optFn args mem
            let rStd = evalSsaFunc mockTraits stdOptFn args mem
            evalResultsEqual rOrig rOpt && evalResultsEqual rOrig rStd)

    expect "Pipeline: interleaved Core + mock target SIMT pass + Schedule + SGPR/VGPR RegAlloc + semantic equivalence"
        (okSsa && targetPassRan && deadBlockGone && phisReduced
         && hoistedOutOfLoop && texScheduledFirstInLoop && raOk && stdOk && semEq)

// =============================================================================
// 8. Batch 2: InstCombine (Algebraic, Bitwise, Reassociation, FMA, Strict vs Fast)
// =============================================================================

let private evalRetAndMemEqual (a: EvalResult) (b: EvalResult) : bool =
    let retEq =
        match a.RetVal, b.RetVal with
        | None, None -> true
        | Some x, Some y -> SsaGraph.constEquals x y
        | _ -> false
    retEq && a.Memory = b.Memory

let private evalFloatClose (eps: float) (a: EvalResult) (b: EvalResult) : bool =
    match a.RetVal, b.RetVal with
    | Some (ConstVal.CFloat x), Some (ConstVal.CFloat y) -> abs (x - y) <= eps
    | _ -> false

let private verifyDagOrderWith (costModel: CostModel<CoreOp<'Op>>) (vregCount: int) (orig: SsaInstr<'Op>[]) (sched: SsaInstr<'Op>[]) : bool =
    if orig.Length <> sched.Length then false
    else
        let dag = Schedule.buildBlockDagWith costModel vregCount orig
        let posOf = Array.create orig.Length -1
        let mutable ok = true
        for p = 0 to sched.Length - 1 do
            let targetId = InstrId.index sched.[p].Id
            let mutable origIdx = -1
            for q = 0 to orig.Length - 1 do
                if InstrId.index orig.[q].Id = targetId then origIdx <- q
            if origIdx < 0 || posOf.[origIdx] >= 0 then ok <- false
            else posOf.[origIdx] <- p
        if ok then
            for u = 0 to orig.Length - 1 do
                for k = dag.SuccOff.[u] to dag.SuccOff.[u + 1] - 1 do
                    let v = dag.SuccNodes.[k]
                    if posOf.[u] >= posOf.[v] then ok <- false
        ok

let private testInstCombineIntBitwiseSelectCmpAndCasts () =
    let b = FuncBuilder(mockTraits, 1)
    let x = b.Param()
    let y = b.Param()
    let cond = b.Param()

    let c0 = b.Emit(0, Const (ConstVal.CInt 0L), [||])
    let c1 = b.Emit(0, Const (ConstVal.CInt 1L), [||])
    let cm1 = b.Emit(0, Const (ConstVal.CInt -1L), [||])
    let c16 = b.Emit(0, Const (ConstVal.CInt 16L), [||])

    // Integer & bitwise identities
    let t1 = b.Emit(0, Add, [| x; c0 |])            // -> x
    let t2 = b.Emit(0, Sub, [| t1; c0 |])           // -> x
    let t3 = b.Emit(0, Sub, [| x; x |])             // -> 0
    let t4 = b.Emit(0, Mul, [| t2; c1 |])           // -> x
    let t5 = b.Emit(0, Mul, [| y; c0 |])            // -> 0
    let t6 = b.Emit(0, Mul, [| t4; c16 |])          // -> Shl(x, 4)
    let t7 = b.Emit(0, And, [| t6; cm1 |])          // -> t6
    let t8 = b.Emit(0, And, [| t7; t7 |])           // -> t6
    let t9 = b.Emit(0, And, [| y; c0 |])            // -> 0
    let t10 = b.Emit(0, Or, [| t8; c0 |])           // -> t6
    let t11 = b.Emit(0, Or, [| t10; t10 |])         // -> t6
    let t12 = b.Emit(0, Xor, [| t11; c0 |])         // -> t6
    let t13 = b.Emit(0, Xor, [| y; y |])            // -> 0

    // Double negation
    let neg1 = b.Emit(0, Neg, [| t12 |])
    let neg2 = b.Emit(0, Neg, [| neg1 |])           // -> t6
    let not1 = b.Emit(0, BitNot, [| neg2 |])
    let not2 = b.Emit(0, BitNot, [| not1 |])        // -> t6

    // Redundant truncs & casts
    let tr16 = b.Emit(0, Trunc 16, [| not2 |])
    let tr32 = b.Emit(0, Trunc 32, [| tr16 |])      // redundant wider trunc -> tr16
    let tr32b = b.Emit(0, Trunc 32, [| y |])
    let tr8 = b.Emit(0, Trunc 8, [| tr32b |])       // subsumes tr32b -> Trunc 8 y
    let cst1 = b.Emit(0, Cast 7, [| tr32 |])
    let cst2 = b.Emit(0, Cast 7, [| cst1 |])        // redundant idempotent cast -> cst1

    // Select & Cmp(x, x)
    let selSame = b.Emit(0, Select, [| cond; cst2; cst2 |]) // -> cst1
    let notCond = b.Emit(0, BitNot, [| cond |])
    let selFlip = b.Emit(0, Select, [| notCond; selSame; tr8 |]) // -> Select(cond, tr8, cst1)
    let eqSelf = b.Emit(0, CmpEq, [| x; x |])       // -> true
    let ltSelf = b.Emit(0, CmpLt, [| x; x |])       // -> false
    let cmpSel = b.Emit(0, Select, [| eqSelf; selFlip; c0 |])
    let cmpSel2 = b.Emit(0, Select, [| ltSelf; y; cmpSel |])
    let z1 = b.Emit(0, Add, [| cmpSel2; t3 |])
    let z2 = b.Emit(0, Add, [| z1; t5 |])
    let z3 = b.Emit(0, Add, [| z2; t9 |])
    let res = b.Emit(0, Add, [| z3; t13 |])
    b.Term(0, Return (ValueSome res))

    let origFn = b.Build(0)
    let optFn = Pipeline.compose (Pipeline.instCombine mockTraits) (Pipeline.dceCfg mockTraits) origFn

    let blk = match DenseMap.tryGet optFn.Blocks (BlockId.ofIndex 0) with ValueSome x -> x | ValueNone -> failwith "missing"
    let hasShl = blk.Instrs |> Array.exists (fun i -> i.Op = Shl)
    let hasNoMul = not (blk.Instrs |> Array.exists (fun i -> i.Op = Mul))
    let hasNoNeg = not (blk.Instrs |> Array.exists (fun i -> i.Op = Neg))
    let hasNoBitNot = not (blk.Instrs |> Array.exists (fun i -> i.Op = BitNot))
    let hasNoCmp = not (blk.Instrs |> Array.exists (fun i -> i.Op = CmpEq || i.Op = CmpLt))
    let trunc32Gone = not (blk.Instrs |> Array.exists (fun i -> i.Op = Trunc 32))
    let castCount = blk.Instrs |> Array.filter (fun i -> i.Op = Cast 7) |> Array.length
    let selectCount = blk.Instrs |> Array.filter (fun i -> i.Op = Select) |> Array.length

    let semEq =
        [ (0L, 0L, true); (7L, 300L, false); (-13L, 511L, true); (4095L, -99L, false) ]
        |> List.forall (fun (xv, yv, cv) ->
            let r0 = evalSsaFunc mockTraits origFn [| ConstVal.CInt xv; ConstVal.CInt yv; ConstVal.CBool cv |] [||]
            let r1 = evalSsaFunc mockTraits optFn [| ConstVal.CInt xv; ConstVal.CInt yv; ConstVal.CBool cv |] [||]
            evalResultsEqual r0 r1)

    expect "InstCombine: integer/bitwise identities, pow2 shl, double-neg, trunc/cast, select(!c), cmp(x,x)"
        (SsaGraph.verify optFn && hasShl && hasNoMul && hasNoNeg && hasNoBitNot && hasNoCmp
         && trunc32Gone && castCount = 1 && selectCount = 1 && countInstrs optFn < countInstrs origFn / 2 && semEq)

let private testInstCombineReassociationChains () =
    let b = FuncBuilder(mockTraits, 1)
    let x = b.Param()
    let c3 = b.Emit(0, Const (ConstVal.CInt 3L), [||])
    let c7 = b.Emit(0, Const (ConstVal.CInt 7L), [||])
    let c5 = b.Emit(0, Const (ConstVal.CInt 5L), [||])
    let cm5 = b.Emit(0, Const (ConstVal.CInt -5L), [||])
    let c4 = b.Emit(0, Const (ConstVal.CInt 4L), [||])
    let c2 = b.Emit(0, Const (ConstVal.CInt 2L), [||])
    let cFF = b.Emit(0, Const (ConstVal.CInt 0xFFL), [||])
    let c0F = b.Emit(0, Const (ConstVal.CInt 0x0FL), [||])
    let c55 = b.Emit(0, Const (ConstVal.CInt 0x55L), [||])

    // (x + 3) + 7 -> x + 10
    let a1 = b.Emit(0, Add, [| x; c3 |])
    let a2 = b.Emit(0, Add, [| a1; c7 |])
    // (a2 + 5) + (-5) -> a2 (cancels completely!)
    let b1 = b.Emit(0, Add, [| a2; c5 |])
    let b2 = b.Emit(0, Add, [| b1; cm5 |])
    // (b2 ^ 0x55) ^ 0x55 -> b2 (cancels completely!)
    let x1 = b.Emit(0, Xor, [| b2; c55 |])
    let x2 = b.Emit(0, Xor, [| x1; c55 |])
    // (x2 * 3) * 4 -> x2 * 12
    let m1 = b.Emit(0, Mul, [| x2; c3 |])
    let m2 = b.Emit(0, Mul, [| m1; c4 |])
    // (m2 & 0xFF) & 0x0F -> m2 & 0x0F
    let n1 = b.Emit(0, And, [| m2; cFF |])
    let n2 = b.Emit(0, And, [| n1; c0F |])
    // (n2 << 2) << 3 -> n2 << 5
    let s1 = b.Emit(0, Shl, [| n2; c2 |])
    let s2 = b.Emit(0, Shl, [| s1; c3 |])
    b.Term(0, Return (ValueSome s2))

    let origFn = b.Build(0)
    let optFn = Pipeline.compose (Pipeline.instCombine mockTraits) (Pipeline.dceCfg mockTraits) origFn
    let blk = match DenseMap.tryGet optFn.Blocks (BlockId.ofIndex 0) with ValueSome x -> x | ValueNone -> failwith "missing"

    let addCount = blk.Instrs |> Array.filter (fun i -> i.Op = Add) |> Array.length
    let xorCount = blk.Instrs |> Array.filter (fun i -> i.Op = Xor) |> Array.length
    let mulCount = blk.Instrs |> Array.filter (fun i -> i.Op = Mul) |> Array.length
    let andCount = blk.Instrs |> Array.filter (fun i -> i.Op = And) |> Array.length
    let shlCount = blk.Instrs |> Array.filter (fun i -> i.Op = Shl) |> Array.length

    let semEq =
        [ -100L; -1L; 0L; 1L; 17L; 255L; 1024L; 987654L ]
        |> List.forall (fun xv ->
            let r0 = evalSsaFunc mockTraits origFn [| ConstVal.CInt xv |] [||]
            let r1 = evalSsaFunc mockTraits optFn [| ConstVal.CInt xv |] [||]
            evalResultsEqual r0 r1)

    expect "InstCombine: associative chain reassociation (Add/Mul/And/Xor/Shl) & full cancellation"
        (SsaGraph.verify optFn && addCount = 1 && xorCount = 0 && mulCount = 1 && andCount = 1 && shlCount = 1 && semEq)

let private testInstCombineFpStrictVsContractVsFastAndFmaAndClamp () =
    // Build a float kernel exercising:
    //   x + 0.0, x * 1.0, x / 4.0, add(mul(a, b), c), sub(mul(a, b), c),
    //   fmin(fmax(x, y), x), fclamp(fclamp(x, 0.0, 10.0), 2.0, 8.0), fmin(fclamp(x, 0.0, 1.0), 5.0),
    //   fneg(fneg(a))
    let b = FuncBuilder(mockTraits, 1)
    let a = b.Param()
    let bp = b.Param()
    let c = b.Param()
    let x = b.Param()
    let y = b.Param()

    let f0 = b.Emit(0, Const (ConstVal.CFloat 0.0), [||])
    let f1 = b.Emit(0, Const (ConstVal.CFloat 1.0), [||])
    let f2 = b.Emit(0, Const (ConstVal.CFloat 2.0), [||])
    let f4 = b.Emit(0, Const (ConstVal.CFloat 4.0), [||])
    let f5 = b.Emit(0, Const (ConstVal.CFloat 5.0), [||])
    let f8 = b.Emit(0, Const (ConstVal.CFloat 8.0), [||])
    let f10 = b.Emit(0, Const (ConstVal.CFloat 10.0), [||])

    let na1 = b.Emit(0, FNeg, [| a |])
    let na2 = b.Emit(0, FNeg, [| na1 |])                // IEEE-strict involution -> a
    let xPlus0 = b.Emit(0, FAdd, [| x; f0 |])           // Fast only -> x
    let xMul1 = b.Emit(0, FMul, [| xPlus0; f1 |])       // Fast only -> x
    let xDiv4 = b.Emit(0, FDiv, [| xMul1; f4 |])        // Fast only -> x * 0.25
    let prod1 = b.Emit(0, FMul, [| na2; bp |])
    let fmaAdd = b.Emit(0, FAdd, [| prod1; c |])        // Contract/Fast -> Fma(a, b, c)
    let prod2 = b.Emit(0, FMul, [| a; bp |])
    let fmaSub = b.Emit(0, FSub, [| prod2; c |])        // Contract/Fast -> Fma(a, b, -c)
    let mx = b.Emit(0, FMax, [| x; y |])
    let absMin = b.Emit(0, FMin, [| mx; x |])           // Fast only -> x
    let cl1 = b.Emit(0, FClamp, [| x; f0; f10 |])
    let cl2 = b.Emit(0, FClamp, [| cl1; f2; f8 |])      // Fast only -> FClamp(x, 2.0, 8.0)
    let cl3 = b.Emit(0, FClamp, [| y; f0; f1 |])
    let absClamp = b.Emit(0, FMin, [| cl3; f5 |])       // Fast only -> cl3
    let s1 = b.Emit(0, FAdd, [| xDiv4; fmaAdd |])
    let s2 = b.Emit(0, FAdd, [| s1; fmaSub |])
    let s3 = b.Emit(0, FAdd, [| s2; absMin |])
    let s4 = b.Emit(0, FAdd, [| s3; cl2 |])
    let res = b.Emit(0, FAdd, [| s4; absClamp |])
    b.Term(0, Return (ValueSome res))

    let origFn = b.Build(0)

    // 1. Strict IEEE-754 mode: MUST NOT fuse FMA, MUST NOT fold x+0.0 / x*1.0 / x/4.0 / clamp absorption!
    //    (Only exact IEEE FNeg(FNeg(a)) -> a is allowed!)
    let strictFn = Pipeline.compose (Pipeline.instCombine mockTraits) (Pipeline.dceCfg mockTraits) origFn
    let strictBlk = match DenseMap.tryGet strictFn.Blocks (BlockId.ofIndex 0) with ValueSome x -> x | ValueNone -> failwith "missing"
    let strictNoFma = not (strictBlk.Instrs |> Array.exists (fun i -> i.Op = Fma))
    let strictKeptDiv = strictBlk.Instrs |> Array.exists (fun i -> i.Op = FDiv)
    let strictKeptFSub = strictBlk.Instrs |> Array.exists (fun i -> i.Op = FSub)
    let strictFoldedDoubleFNeg = not (strictBlk.Instrs |> Array.exists (fun i -> i.Op = FNeg))

    // Verify strict IEEE -0.0 + +0.0 = +0.0 (preserved in strict mode!)
    let negZeroTest =
        let b2 = FuncBuilder(mockTraits, 1)
        let p = b2.Param()
        let pz = b2.Emit(0, Const (ConstVal.CFloat 0.0), [||])
        let r = b2.Emit(0, FAdd, [| p; pz |])
        b2.Term(0, Return (ValueSome r))
        let f2orig = b2.Build(0)
        let f2strict = InstCombine.run mockTraits f2orig
        let rStrict = evalSsaFunc mockTraits f2strict [| ConstVal.CFloat -0.0 |] [||]
        match rStrict.RetVal with
        | Some (ConstVal.CFloat v) -> v = 0.0 && not (SsaGraph.isFloatNegZero v)
        | _ -> false

    // 2. Contract mode with custom MakeFmaOp hook: fuses BOTH add(mul) and sub(mul), keeps FDiv!
    let customFmaCfg =
        { InstCombine.contractConfig<MockTargetOp> with
            MakeFmaOp = ValueSome (fun a0 b0 c0 -> Custom CustomFma, [| a0; b0; c0 |]) }
    let contractFn = Pipeline.compose (Pipeline.instCombineWith mockTraits customFmaCfg) (Pipeline.dceCfg mockTraits) origFn
    let contractBlk = match DenseMap.tryGet contractFn.Blocks (BlockId.ofIndex 0) with ValueSome x -> x | ValueNone -> failwith "missing"
    let contractFmaCount = contractBlk.Instrs |> Array.filter (fun i -> i.Op = Custom CustomFma) |> Array.length
    let contractKeptDiv = contractBlk.Instrs |> Array.exists (fun i -> i.Op = FDiv)

    // 3. Fast+Contract mode: fuses FMA (add & sub), replaces FDiv by FMul(*0.25) which chains into a 3rd FMA,
    //    and absorbs FMin/FMax/FClamp!
    let fastFn = Pipeline.compose (Pipeline.instCombineWith mockTraits InstCombine.fastContractConfig) (Pipeline.dceCfg mockTraits) origFn
    let fastBlk = match DenseMap.tryGet fastFn.Blocks (BlockId.ofIndex 0) with ValueSome x -> x | ValueNone -> failwith "missing"
    let fastFmaCount = fastBlk.Instrs |> Array.filter (fun i -> i.Op = Fma) |> Array.length
    let fastNoDiv = not (fastBlk.Instrs |> Array.exists (fun i -> i.Op = FDiv))
    let fastNoFSub = not (fastBlk.Instrs |> Array.exists (fun i -> i.Op = FSub))
    let fastNoFMin = not (fastBlk.Instrs |> Array.exists (fun i -> i.Op = FMin))
    let fastClampCount = fastBlk.Instrs |> Array.filter (fun i -> i.Op = FClamp) |> Array.length

    let semEq =
        [ (2.5, 3.0, 1.5, 4.0, 0.5); (-1.5, 4.0, 2.0, -3.0, 7.0); (0.5, -2.0, -0.25, 12.0, -1.0) ]
        |> List.forall (fun (av, bv, cv, xv, yv) ->
            let args = [| ConstVal.CFloat av; ConstVal.CFloat bv; ConstVal.CFloat cv; ConstVal.CFloat xv; ConstVal.CFloat yv |]
            let r0 = evalSsaFunc mockTraits origFn args [||]
            let rS = evalSsaFunc mockTraits strictFn args [||]
            let rC = evalSsaFunc mockTraits contractFn args [||]
            let rF = evalSsaFunc mockTraits fastFn args [||]
            evalFloatClose 1e-12 r0 rS && evalFloatClose 1e-12 r0 rC && evalFloatClose 1e-12 r0 rF)

    expect "InstCombine: strict IEEE-754 untouched vs Contract FMA hook vs Fast (FDiv->FMul->FMA, FClamp/FMin/FMax absorption)"
        (SsaGraph.verify strictFn && SsaGraph.verify contractFn && SsaGraph.verify fastFn
         && strictNoFma && strictKeptDiv && strictKeptFSub && strictFoldedDoubleFNeg && negZeroTest
         && contractFmaCount = 2 && contractKeptDiv
         && fastFmaCount = 3 && fastNoDiv && fastNoFSub && fastNoFMin && fastClampCount = 2 && semEq)

let private testInstCombinePropertyFuzz () =
    // Deterministic pseudo-random property test over 40 expression DAGs proving exact semantic equivalence
    let mutable seed = 0x5EED1234UL
    let nextRand () =
        seed <- seed * 6364136223846793005UL + 1442695040888963407UL
        int (seed >>> 33)

    let mutable allOk = true
    for _ = 1 to 40 do
        let b = FuncBuilder(mockTraits, 1)
        let x = b.Param()
        let y = b.Param()
        let pool = ResizeArray<VRegId>()
        pool.Add(x)
        pool.Add(y)
        for k in [| 0L; 1L; -1L; 2L; 3L; 4L; 8L; 15L; 16L; 255L |] do
            pool.Add(b.Emit(0, Const (ConstVal.CInt k), [||]))

        for _ = 1 to 18 do
            let pick () = pool.[nextRand () % pool.Count]
            let a = pick ()
            let c = pick ()
            let dst =
                match nextRand () % 12 with
                | 0 -> b.Emit(0, Add, [| a; c |])
                | 1 -> b.Emit(0, Sub, [| a; c |])
                | 2 -> b.Emit(0, Mul, [| a; c |])
                | 3 -> b.Emit(0, And, [| a; c |])
                | 4 -> b.Emit(0, Or, [| a; c |])
                | 5 -> b.Emit(0, Xor, [| a; c |])
                | 6 -> b.Emit(0, Neg, [| a |])
                | 7 -> b.Emit(0, BitNot, [| a |])
                | 8 -> b.Emit(0, Min, [| a; c |])
                | 9 -> b.Emit(0, Max, [| a; c |])
                | 10 -> b.Emit(0, Trunc 16, [| a |])
                | _ ->
                    let cmp = b.Emit(0, CmpLt, [| a; c |])
                    b.Emit(0, Select, [| cmp; a; c |])
            pool.Add(dst)

        b.Term(0, Return (ValueSome pool.[pool.Count - 1]))
        let fn = b.Build(0)
        let optFn =
            Pipeline.composeNamedVerified true
                [| Pipeline.named "InstCombine" (Pipeline.instCombine mockTraits)
                   Pipeline.named "DCE+CFG" (Pipeline.dceCfg mockTraits) |] fn
        let stdOptFn =
            Pipeline.standardOptPipeline
                { Pipeline.defaultOptConfig mockTraits with VerifyAfterEveryPass = true } fn
        if not (SsaGraph.verify optFn && SsaGraph.verify stdOptFn) then allOk <- false
        for (xv, yv) in [ (0L, 0L); (13L, -7L); (-42L, 99L); (1023L, 256L) ] do
            let r0 = evalSsaFunc mockTraits fn [| ConstVal.CInt xv; ConstVal.CInt yv |] [||]
            let r1 = evalSsaFunc mockTraits optFn [| ConstVal.CInt xv; ConstVal.CInt yv |] [||]
            let r2 = evalSsaFunc mockTraits stdOptFn [| ConstVal.CInt xv; ConstVal.CInt yv |] [||]
            if not (evalResultsEqual r0 r1 && evalResultsEqual r0 r2) then allOk <- false

    expect "InstCombine: property fuzz (40 randomized expression DAGs x 4 inputs, 100% SSA + semantic equivalence)" allOk

// =============================================================================
// 9. Batch 2: MemOpt (Forwarding, Redundant Load Elim, DSE + Soundness Negatives)
// =============================================================================

let private testMemOptForwardingRleAndDse () =
    // B0:
    //   store [p+0], v1         // dead! overwritten in B0 after forwarding
    //   store [p+2], v2         // non-aliasing slot -> stays alive
    //   l0 = load [p+0]         // forwarded from store [p+0], v1 -> v1!
    //   store [p+0], v3         // overwrites [p+0], killing first store [p+0], v1!
    //   l1 = load [p+1]         // dominating load of [p+1]
    //   store [p+3], v1         // dead cross-block! overwritten in B3 on ALL paths!
    //   br cond ? B1 : B2
    // B1:
    //   l2 = load [p+0]         // forwarded along dominator path B0->B1 -> v3!
    //   l3 = load [p+1]         // redundant load along dominator path B0->B1 -> l1!
    //   s1 = l2 + l3
    //   jmp B3
    // B2:
    //   l4 = load [p+0]         // forwarded along dominator path B0->B2 -> v3!
    //   s2 = l4 + l0
    //   jmp B3
    // B3:
    //   l5 = load [p+1]         // redundant load across diamond (neither B1 nor B2 clobbers [p+1]!) -> l1!
    //   store [p+3], v2         // overwrites B0's store [p+3], v1 on ALL paths -> kills B0's store!
    //   res = phi [B1: s1, B2: s2] + l5
    //   ret res
    let b = FuncBuilder(mockTraits, 4)
    let p = b.Param()
    let v1 = b.Param()
    let v2 = b.Param()
    let v3 = b.Param()
    let cond = b.Param()

    let c0 = b.Emit(0, Const (ConstVal.CInt 0L), [||])
    let c1 = b.Emit(0, Const (ConstVal.CInt 1L), [||])
    let c2 = b.Emit(0, Const (ConstVal.CInt 2L), [||])
    let c3 = b.Emit(0, Const (ConstVal.CInt 3L), [||])
    let a0 = b.Emit(0, Add, [| p; c0 |])
    let a1 = b.Emit(0, Add, [| p; c1 |])
    let a2 = b.Emit(0, Add, [| p; c2 |])
    let a3 = b.Emit(0, Add, [| p; c3 |])

    b.EmitVoid(0, Store, [| a0; v1 |])
    b.EmitVoid(0, Store, [| a2; v2 |])
    let a0dup = b.Emit(0, Add, [| p; c0 |])
    let l0 = b.Emit(0, Load, [| a0dup |])
    b.EmitVoid(0, Store, [| a0; v3 |])
    let l1 = b.Emit(0, Load, [| a1 |])
    b.EmitVoid(0, Store, [| a3; v1 |])
    b.Term(0, Branch(cond, BlockId.ofIndex 1, BlockId.ofIndex 2))

    let l2 = b.Emit(1, Load, [| a0 |])
    let l3 = b.Emit(1, Load, [| a1 |])
    let s1 = b.Emit(1, Add, [| l2; l3 |])
    b.Term(1, Jump (BlockId.ofIndex 3))

    let l4 = b.Emit(2, Load, [| a0 |])
    let s2 = b.Emit(2, Add, [| l4; l0 |])
    b.Term(2, Jump (BlockId.ofIndex 3))

    let pMerge = b.Phi(3, [ (1, s1); (2, s2) ])
    let l5 = b.Emit(3, Load, [| a1 |])
    b.EmitVoid(3, Store, [| a3; v2 |])
    let res = b.Emit(3, Add, [| pMerge; l5 |])
    b.Term(3, Return (ValueSome res))

    let origFn = b.Build(0)
    let optFn = Pipeline.memOpt origFn

    let countOp op (fn: SsaFunc<MockTargetOp>) =
        let mutable c = 0
        for bid in Cfg.rpo (SsaGraph.toCfgView fn) do
            match DenseMap.tryGet fn.Blocks bid with
            | ValueSome blk ->
                for ins in blk.Instrs do
                    if ins.Op = op then c <- c + 1
            | ValueNone -> ()
        c

    let origLoads = countOp Load origFn      // 6 loads
    let optLoads = countOp Load optFn        // only 1 load (l1) remains!
    let origStores = countOp Store origFn    // 5 stores
    let optStores = countOp Store optFn      // 3 stores remain (both dead stores eliminated!)

    let semEq =
        [ (0L, 10L, 20L, 30L, true); (0L, 10L, 20L, 30L, false); (1L, 7L, -5L, 99L, true); (1L, 7L, -5L, 99L, false) ]
        |> List.forall (fun (pv, x1, x2, x3, cv) ->
            let mem = [| 100L; 200L; 300L; 400L; 500L; 600L |]
            let args = [| ConstVal.CInt pv; ConstVal.CInt x1; ConstVal.CInt x2; ConstVal.CInt x3; ConstVal.CBool cv |]
            let r0 = evalSsaFunc mockTraits origFn args mem
            let r1 = evalSsaFunc mockTraits optFn args mem
            evalRetAndMemEqual r0 r1)

    expect "MemOpt: store-to-load forwarding, dominator-path RLE, and intra/cross-block DSE"
        (SsaGraph.verify optFn && origLoads = 6 && optLoads = 1 && origStores = 5 && optStores = 3 && semEq)

let private testMemOptSoundnessNegativesAliasBarrierAndLoop () =
    let countOp op (fn: SsaFunc<MockTargetOp>) =
        let mutable c = 0
        for bid in Cfg.rpo (SsaGraph.toCfgView fn) do
            match DenseMap.tryGet fn.Blocks bid with
            | ValueSome blk ->
                for ins in blk.Instrs do
                    if ins.Op = op then c <- c + 1
            | ValueNone -> ()
        c

    // Negative 1: Diamond with potentially-aliasing store on ONE branch -> MUST NOT forward into merge!
    let neg1Ok =
        let b = FuncBuilder(mockTraits, 4)
        let p = b.Param()
        let q = b.Param()
        let v1 = b.Param()
        let v2 = b.Param()
        let cond = b.Param()
        b.EmitVoid(0, Store, [| p; v1 |])
        b.Term(0, Branch(cond, BlockId.ofIndex 1, BlockId.ofIndex 2))
        b.EmitVoid(1, Store, [| q; v2 |]) // q MAY ALIAS p!
        b.Term(1, Jump (BlockId.ofIndex 3))
        b.Term(2, Jump (BlockId.ofIndex 3))
        let loaded = b.Emit(3, Load, [| p |])
        b.Term(3, Return (ValueSome loaded))
        let fn = b.Build(0)
        let opt = Pipeline.memOpt fn
        let rTrueOrig = evalSsaFunc mockTraits fn [| ConstVal.CInt 0L; ConstVal.CInt 0L; ConstVal.CInt 11L; ConstVal.CInt 22L; ConstVal.CBool true |] [| 0L; 0L |]
        let rTrueOpt = evalSsaFunc mockTraits opt [| ConstVal.CInt 0L; ConstVal.CInt 0L; ConstVal.CInt 11L; ConstVal.CInt 22L; ConstVal.CBool true |] [| 0L; 0L |]
        let rFalseOrig = evalSsaFunc mockTraits fn [| ConstVal.CInt 0L; ConstVal.CInt 0L; ConstVal.CInt 11L; ConstVal.CInt 22L; ConstVal.CBool false |] [| 0L; 0L |]
        let rFalseOpt = evalSsaFunc mockTraits opt [| ConstVal.CInt 0L; ConstVal.CInt 0L; ConstVal.CInt 11L; ConstVal.CInt 22L; ConstVal.CBool false |] [| 0L; 0L |]
        SsaGraph.verify opt && countOp Load opt = 1
        && rTrueOpt.RetVal = Some (ConstVal.CInt 22L) && rFalseOpt.RetVal = Some (ConstVal.CInt 11L)
        && evalRetAndMemEqual rTrueOrig rTrueOpt && evalRetAndMemEqual rFalseOrig rFalseOpt

    // Negative 2: Fence & custom IsBarrier callback block BOTH forwarding and DSE!
    let neg2Ok =
        let b = FuncBuilder(mockTraits, 1)
        let p = b.Param()
        let v1 = b.Param()
        let v2 = b.Param()
        b.EmitVoid(0, Store, [| p; v1 |])
        b.EmitVoid(0, Fence, [||])
        let l1 = b.Emit(0, Load, [| p |])
        b.EmitVoid(0, Store, [| p; v1 |])
        b.EmitVoid(0, Custom CustomBarrier, [||], effect = Pure)
        let l2 = b.Emit(0, Load, [| p |])
        b.EmitVoid(0, Store, [| p; v2 |])
        let sum = b.Emit(0, Add, [| l1; l2 |])
        b.Term(0, Return (ValueSome sum))
        let fn = b.Build(0)
        let customBarCfg =
            { MemOpt.defaultConfig<MockTargetOp> with
                IsBarrier = fun ins -> ins.Effect = Barrier || ins.Op = Custom CustomBarrier }
        let opt = Pipeline.memOptWith customBarCfg fn
        SsaGraph.verify opt && countOp Load opt = 2 && countOp Store opt = 3

    // Negative 3: Aliasing read between two stores prevents DSE!
    let neg3Ok =
        let b = FuncBuilder(mockTraits, 1)
        let p = b.Param()
        let q = b.Param()
        let v1 = b.Param()
        let v2 = b.Param()
        b.EmitVoid(0, Store, [| p; v1 |])
        let y = b.Emit(0, Load, [| q |]) // q MAY ALIAS p!
        b.EmitVoid(0, Store, [| p; v2 |])
        b.Term(0, Return (ValueSome y))
        let fn = b.Build(0)
        let opt = Pipeline.memOpt fn
        let r0 = evalSsaFunc mockTraits fn [| ConstVal.CInt 0L; ConstVal.CInt 0L; ConstVal.CInt 77L; ConstVal.CInt 88L |] [| 0L; 0L |]
        let r1 = evalSsaFunc mockTraits opt [| ConstVal.CInt 0L; ConstVal.CInt 0L; ConstVal.CInt 77L; ConstVal.CInt 88L |] [| 0L; 0L |]
        SsaGraph.verify opt && countOp Store opt = 2 && r1.RetVal = Some (ConstVal.CInt 77L) && evalRetAndMemEqual r0 r1

    // Negative 4: Loop-clobbered store MUST NOT forward pre-loop store into loop header!
    let neg4Ok =
        let b = FuncBuilder(mockTraits, 3)
        let p = b.Param()
        let c10 = b.Emit(0, Const (ConstVal.CInt 10L), [||])
        let c1 = b.Emit(0, Const (ConstVal.CInt 1L), [||])
        let c15 = b.Emit(0, Const (ConstVal.CInt 15L), [||])
        b.EmitVoid(0, Store, [| p; c10 |])
        b.Term(0, Jump (BlockId.ofIndex 1))

        let cur = b.Emit(1, Load, [| p |]) // MUST NOT forward c10 because back-edge stores `next`!
        let next = b.Emit(1, Add, [| cur; c1 |])
        b.EmitVoid(1, Store, [| p; next |])
        let cont = b.Emit(1, CmpLt, [| next; c15 |])
        b.Term(1, Branch(cont, BlockId.ofIndex 1, BlockId.ofIndex 2))

        b.Term(2, Return (ValueSome cur))
        let fn = b.Build(0)
        let opt = Pipeline.memOpt fn
        let r0 = evalSsaFunc mockTraits fn [| ConstVal.CInt 0L |] [| 0L |]
        let r1 = evalSsaFunc mockTraits opt [| ConstVal.CInt 0L |] [| 0L |]
        SsaGraph.verify opt && countOp Load opt = 1 && r1.RetVal = Some (ConstVal.CInt 14L) && r1.Memory.[0] = 15L && evalRetAndMemEqual r0 r1

    // Positive 5: Custom MayAlias proving disjoint base pointers unlocks forwarding & DSE!
    let pos5Ok =
        let b = FuncBuilder(mockTraits, 1)
        let p = b.Param()
        let q = b.Param()
        let v1 = b.Param()
        let v2 = b.Param()
        b.EmitVoid(0, Store, [| p; v1 |])
        b.EmitVoid(0, Store, [| q; v2 |])
        let lp = b.Emit(0, Load, [| p |])
        b.Term(0, Return (ValueSome lp))
        let fn = b.Build(0)
        let noAliasCfg =
            { MemOpt.defaultConfig<MockTargetOp> with
                MayAlias = fun a b -> VRegId.index a.Base = VRegId.index b.Base && a.Offset = b.Offset }
        let opt = Pipeline.memOptWith noAliasCfg fn
        let r0 = evalSsaFunc mockTraits fn [| ConstVal.CInt 0L; ConstVal.CInt 1L; ConstVal.CInt 55L; ConstVal.CInt 66L |] [| 0L; 0L |]
        let r1 = evalSsaFunc mockTraits opt [| ConstVal.CInt 0L; ConstVal.CInt 1L; ConstVal.CInt 55L; ConstVal.CInt 66L |] [| 0L; 0L |]
        SsaGraph.verify opt && countOp Load opt = 0 && evalRetAndMemEqual r0 r1

    expect "MemOpt: sound negative tests (diamond aliasing store, Fence/custom barrier, aliasing read, loop clobber) + custom MayAlias"
        (neg1Ok && neg2Ok && neg3Ok && neg4Ok && pos5Ok)

// =============================================================================
// 10. Batch 2: Schedule CostModel<'Op> Latency-Hiding, Slack, Stall Metrics & Barriers
// =============================================================================

let private testScheduleCostModelStallReductionSlackAndPressure () =
    // Realistic load-heavy DAG:
    //   Naive order: load0 -> use0 -> load1 -> use1 -> load2 -> use2 -> load3 -> use3 -> 16 independent ALU ops -> combine
    //   Load latency = 200 cycles, Mul = 4 cycles, ALU = 1 cycle!
    let b = FuncBuilder(mockTraits, 1)
    let basePtr = b.Param()
    let x = b.Param()
    let c1 = b.Emit(0, Const (ConstVal.CInt 1L), [||])
    let c3 = b.Emit(0, Const (ConstVal.CInt 3L), [||])

    let useVals = Array.zeroCreate<VRegId> 4
    for k = 0 to 3 do
        let ck = b.Emit(0, Const (ConstVal.CInt (int64 k)), [||])
        let addr = b.Emit(0, Add, [| basePtr; ck |])
        let ld = b.Emit(0, Load, [| addr |])
        let m = b.Emit(0, Mul, [| ld; c3 |])
        useVals.[k] <- b.Emit(0, Add, [| m; c1 |])

    // 16 independent ALU ops that can completely hide load latency when loads are hoisted early!
    let mutable aluAcc = x
    for _ = 1 to 16 do
        let s = b.Emit(0, Add, [| aluAcc; c1 |])
        aluAcc <- b.Emit(0, Xor, [| s; c3 |])

    let sum01 = b.Emit(0, Add, [| useVals.[0]; useVals.[1] |])
    let sum23 = b.Emit(0, Add, [| useVals.[2]; useVals.[3] |])
    let sumAll = b.Emit(0, Add, [| sum01; sum23 |])
    let finalRes = b.Emit(0, Add, [| sumAll; aluAcc |])
    b.Term(0, Return (ValueSome finalRes))

    let fn = b.Build(0)
    let costModel : CostModel<CoreOp<MockTargetOp>> =
        { Latency = fun op ->
            match op with
            | Load -> 200
            | Mul -> 4
            | _ -> 1
          IsHighLatencyLoad = fun op -> op = Load
          IsBarrier = fun op -> match op with Fence | Call _ | Custom CustomBarrier -> true | _ -> false
          PressureWeight = fun _ -> 1
          PressureLimit = 12 }

    let origBlk = match DenseMap.tryGet fn.Blocks (BlockId.ofIndex 0) with ValueSome x -> x | ValueNone -> failwith "missing"
    let dag = Schedule.buildBlockDagWith costModel fn.VRegCount origBlk.Instrs
    // Verify critical-path height & latency-slack invariants:
    // - At least one node has Slack = 0 (critical path)
    // - Independent ALU nodes have Slack > 0
    // - Every node satisfies Asap[i] + CritHeight[i] + Slack[i] = CriticalPathLength
    let slackInvariant =
        let mutable hasZeroSlack = false
        let mutable hasPosSlack = false
        let mutable exact = true
        for i = 0 to dag.NodeCount - 1 do
            if dag.Slack.[i] = 0 then hasZeroSlack <- true
            if dag.Slack.[i] > 50 then hasPosSlack <- true
            if dag.Asap.[i] + dag.CritHeight.[i] + dag.Slack.[i] <> dag.CriticalPathLength then
                exact <- false
        hasZeroSlack && hasPosSlack && exact && dag.CriticalPathLength >= 200

    let schedFn, stats = Schedule.runWithCostModelStats costModel fn
    let schedBlk = match DenseMap.tryGet schedFn.Blocks (BlockId.ofIndex 0) with ValueSome x -> x | ValueNone -> failwith "missing"

    printfn "    [Schedule Metrics] Stalls: %d -> %d cycles (%.1f%% reduction), Total: %d -> %d cycles, PeakLive: %d (limit %d)"
        stats.TotalStallCyclesBefore stats.TotalStallCycles
        (100.0 * float (stats.TotalStallCyclesBefore - stats.TotalStallCycles) / float (max 1 stats.TotalStallCyclesBefore))
        stats.TotalCyclesBefore stats.TotalCycles stats.PeakLiveRegs costModel.PressureLimit

    let dagOk = verifyDagOrderWith costModel fn.VRegCount origBlk.Instrs schedBlk.Instrs
    let drasticStallDrop = stats.TotalStallCycles * 2 < stats.TotalStallCyclesBefore
    let underPressureLimit = stats.PeakLiveRegs <= costModel.PressureLimit

    let mem = [| 10L; 20L; 30L; 40L; 50L |]
    let r0 = evalSsaFunc mockTraits fn [| ConstVal.CInt 0L; ConstVal.CInt 7L |] mem
    let r1 = evalSsaFunc mockTraits schedFn [| ConstVal.CInt 0L; ConstVal.CInt 7L |] mem

    // Custom IsBarrier test: CustomBarrier (even with Effect = Pure!) MUST NOT be crossed!
    let barrierOk =
        let bb = FuncBuilder(mockTraits, 1)
        let bp = bb.Param()
        let vA = bb.Emit(0, Add, [| bp; bp |])
        bb.EmitVoid(0, Custom CustomBarrier, [||], effect = Pure)
        let ld = bb.Emit(0, Load, [| bp |])
        let out = bb.Emit(0, Add, [| vA; ld |])
        bb.Term(0, Return (ValueSome out))
        let bfn = bb.Build(0)
        let bSched = Schedule.runWithCostModel costModel bfn
        let bBlk = match DenseMap.tryGet bSched.Blocks (BlockId.ofIndex 0) with ValueSome x -> x | ValueNone -> failwith "missing"
        let barIdx = bBlk.Instrs |> Array.findIndex (fun i -> i.Op = Custom CustomBarrier)
        let ldIdx = bBlk.Instrs |> Array.findIndex (fun i -> i.Op = Load)
        let addIdx = bBlk.Instrs |> Array.findIndex (fun i -> i.Op = Add)
        addIdx < barIdx && barIdx < ldIdx

    expect "Schedule: CostModel<'Op> exact CritHeight/Slack, drastic stall reduction, <= PressureLimit, custom IsBarrier"
        (SsaGraph.verify schedFn && slackInvariant && dagOk && drasticStallDrop
         && underPressureLimit && evalResultsEqual r0 r1 && barrierOk)

// =============================================================================
// 11. Batch 2: Full À La Carte Interleaved Pipeline (SCCP -> InstCombine -> GVN ->
//              LICM -> MemOpt -> [TargetPass] -> DCE+CFG -> ScheduleWith)
// =============================================================================

let private testPipelineBatch2ComposableInterleaving () =
    let b = FuncBuilder(mockTraits, 1)
    let p = b.Param()
    let a = b.Param()
    let bp = b.Param()
    let c = b.Param()

    let c0 = b.Emit(0, Const (ConstVal.CInt 0L), [||])
    let c1 = b.Emit(0, Const (ConstVal.CInt 1L), [||])
    let c10 = b.Emit(0, Const (ConstVal.CInt 10L), [||])
    let f4 = b.Emit(0, Const (ConstVal.CFloat 4.0), [||])
    let f0 = b.Emit(0, Const (ConstVal.CFloat 0.0), [||])
    let p0 = b.Emit(0, Add, [| p; c0 |])
    let p1 = b.Emit(0, Add, [| p; c1 |])

    // Redundant store + load forwarding + DSE
    b.EmitVoid(0, Store, [| p0; c10 |])
    let l0 = b.Emit(0, Load, [| p0 |])        // forwards to 10
    let k1 = b.Emit(0, Add, [| l0; c0 |])     // InstCombine -> 10
    b.EmitVoid(0, Store, [| p0; k1 |])        // kills first store!
    let l1 = b.Emit(0, Load, [| p1 |])        // 200-cycle load

    // Float algebra + FMA fusion + reciprocal div
    let d = b.Emit(0, FDiv, [| a; f4 |])      // Fast -> a * 0.25
    let d0 = b.Emit(0, FAdd, [| d; f0 |])     // Fast -> d
    let prod = b.Emit(0, FMul, [| d0; bp |])
    let fused = b.Emit(0, FAdd, [| prod; c |]) // Fast/Contract -> Fma(d, bp, c)
    b.EmitVoid(0, Store, [| p1; l1 |])
    b.Term(0, Return (ValueSome fused))

    let origFn = b.Build(0)
    let mutable targetPassRan = false
    let mockTargetPass : Pass<SsaFunc<MockTargetOp>> =
        fun fn ->
            targetPassRan <- true
            fn

    let cm = Schedule.makeCostModel 200 16
    let pipe =
        Pipeline.composeNamedVerified true
            [| Pipeline.named "SCCP" (Pipeline.sccp mockTraits)
               Pipeline.named "InstCombine" (Pipeline.instCombineWith mockTraits InstCombine.fastContractConfig)
               Pipeline.named "GVN" (Pipeline.gvn mockTraits)
               Pipeline.named "LICM" (Pipeline.licm mockTraits)
               Pipeline.named "MemOpt" Pipeline.memOpt
               Pipeline.named "MockTarget" mockTargetPass
               Pipeline.named "DCE+CFG" (Pipeline.dceCfg mockTraits)
               Pipeline.named "Schedule" (Pipeline.scheduleWith cm) |]

    let optFn = pipe origFn
    let blk = match DenseMap.tryGet optFn.Blocks (BlockId.ofIndex 0) with ValueSome x -> x | ValueNone -> failwith "missing"
    let hasFma = blk.Instrs |> Array.exists (fun i -> i.Op = Fma)
    let noFDiv = not (blk.Instrs |> Array.exists (fun i -> i.Op = FDiv))
    let loadCount = blk.Instrs |> Array.filter (fun i -> i.Op = Load) |> Array.length
    let storeCount = blk.Instrs |> Array.filter (fun i -> i.Op = Store) |> Array.length

    let mem = [| 0L; 42L; 99L |]
    let r0 = evalSsaFunc mockTraits origFn [| ConstVal.CInt 0L; ConstVal.CFloat 8.0; ConstVal.CFloat 3.0; ConstVal.CFloat 5.0 |] mem
    let r1 = evalSsaFunc mockTraits optFn [| ConstVal.CInt 0L; ConstVal.CFloat 8.0; ConstVal.CFloat 3.0; ConstVal.CFloat 5.0 |] mem

    expect "Pipeline Batch 2: Sccp -> InstCombine -> Gvn -> Licm -> MemOpt -> [Target] -> DceCfg -> ScheduleWith (verified after every pass)"
        (SsaGraph.verify optFn && targetPassRan && hasFma && noFDiv
         && loadCount = 1 && storeCount = 2 && evalFloatClose 1e-12 r0 r1 && r0.Memory = r1.Memory)

// =============================================================================
// 12. Wave 1 Production Soundness Regression Suite (Bugs 1-5 + Hard SSA Verifier)
// =============================================================================

let private testWave1Bug1StrictFmaPipelineDefault () =
    // Pipeline.standardOptPipeline with defaultOptConfig MUST NOT contract FMA!
    let b = FuncBuilder(mockTraits, 1)
    let a = b.Param(regClass = 1)
    let bp = b.Param(regClass = 1)
    let c = b.Param(regClass = 1)
    let prod = b.Emit(0, FMul, [| a; bp |], regClass = 1)
    let sum = b.Emit(0, FAdd, [| prod; c |], regClass = 1)
    b.Term(0, Return (ValueSome sum))
    let orig = b.Build(0)

    let strictCfg = { Pipeline.defaultOptConfig mockTraits with VerifyAfterEveryPass = true }
    let strictFn = Pipeline.standardOptPipeline strictCfg orig
    let strictHasNoFma =
        match DenseMap.tryGet strictFn.Blocks (BlockId.ofIndex 0) with
        | ValueSome blk -> not (blk.Instrs |> Array.exists (fun i -> i.Op = Fma))
        | ValueNone -> false

    let contractCfg =
        { Pipeline.defaultOptConfig mockTraits with
            VerifyAfterEveryPass = true
            InstCombineConfig = InstCombine.contractConfig }
    let contractFn = Pipeline.standardOptPipeline contractCfg orig
    let contractHasFma =
        match DenseMap.tryGet contractFn.Blocks (BlockId.ofIndex 0) with
        | ValueSome blk -> blk.Instrs |> Array.exists (fun i -> i.Op = Fma)
        | ValueNone -> false

    expect "Wave1 Bug1: standardOptPipeline strict IEEE-754 default blocks FMA; explicit Contract opts in"
        (strictHasNoFma && contractHasFma)

let private testWave1Bug2MemOptCrossRegClassNegative () =
    // Negative soundness test:
    //   Store i64 (RegClass 0) -> [p+0] (size 8)
    //   f1 = Load f64 (RegClass 1) [p+0] (size 8)  <-- MUST NOT forward i64 VReg!
    //   f2 = Load f64 (RegClass 1) [p+0] (size 8)  <-- Same class as f1 -> RLE forwards f1!
    //   i1 = Load i64 (RegClass 0) [p+0] (size 8)  <-- Same class as iVal -> forwards iVal!
    //   res = FAdd(f1, f2) (RegClass 1)
    //   Store i64 i1 -> [p+8] (size 8)             <-- keeps i1 live
    let b = FuncBuilder(mockTraits, 1)
    let ptr = b.Param(regClass = 0)
    let iVal = b.Param(regClass = 0)
    let c8 = b.Emit(0, Const (ConstVal.CInt 8L), [||], regClass = 0)
    let p8 = b.Emit(0, Add, [| ptr; c8 |], regClass = 0)

    b.EmitVoid(0, Store, [| ptr; iVal |])
    let f1 = b.Emit(0, Load, [| ptr |], regClass = 1)
    let f2 = b.Emit(0, Load, [| ptr |], regClass = 1)
    let i1 = b.Emit(0, Load, [| ptr |], regClass = 0)
    let fsum = b.Emit(0, FAdd, [| f1; f2 |], regClass = 1)
    b.EmitVoid(0, Store, [| p8; i1 |])
    b.Term(0, Return (ValueSome fsum))

    let orig = b.Build(0)
    let memCfg = { MemOpt.defaultConfig<MockTargetOp> with DefaultAccessSize = 8 }
    let opt =
        Pipeline.composeNamedVerified true
            [| Pipeline.named "MemOpt" (Pipeline.memOptWith memCfg) |] orig

    let blk = match DenseMap.tryGet opt.Blocks (BlockId.ofIndex 0) with ValueSome x -> x | ValueNone -> failwith "missing"
    let loads = blk.Instrs |> Array.filter (fun i -> i.Op = Load)
    let faddOpt = blk.Instrs |> Array.tryFind (fun i -> i.Op = FAdd)
    // Exactly 1 Load must remain: the f64 (RegClass 1) load f1!
    // f2 must be RLE'd to f1, i1 must be forwarded to iVal, and f1 MUST NOT be forwarded to iVal!
    let faddUsesF1 =
        match faddOpt with
        | Some fa -> VRegId.index fa.Args.[0] = VRegId.index f1 && VRegId.index fa.Args.[1] = VRegId.index f1
        | None -> false
    let storeP8UsesIVal =
        blk.Instrs
        |> Array.exists (fun i -> i.Op = Store && VRegId.index i.Args.[0] = VRegId.index p8 && VRegId.index i.Args.[1] = VRegId.index iVal)

    // Also test cross-class invalidation: Store i64 after f64 load MUST invalidate cached f64 load!
    let b2 = FuncBuilder(mockTraits, 1)
    let p2 = b2.Param(regClass = 0)
    let iv2 = b2.Param(regClass = 0)
    let fa1 = b2.Emit(0, Load, [| p2 |], regClass = 1)
    b2.EmitVoid(0, Store, [| p2; iv2 |]) // overwrites bytes at [p2] with i64!
    let fa2 = b2.Emit(0, Load, [| p2 |], regClass = 1) // MUST NOT RLE to fa1!
    let fs2 = b2.Emit(0, FAdd, [| fa1; fa2 |], regClass = 1)
    b2.Term(0, Return (ValueSome fs2))
    let opt2 = Pipeline.withVerify "MemOpt-cross-inv" (Pipeline.memOptWith memCfg) (b2.Build(0))
    let blk2 = match DenseMap.tryGet opt2.Blocks (BlockId.ofIndex 0) with ValueSome x -> x | ValueNone -> failwith "missing"
    let loads2 = blk2.Instrs |> Array.filter (fun i -> i.Op = Load) |> Array.length

    expect "Wave1 Bug2: MemOpt blocks cross-RegClass forwarding (i64->f64), allows same-class RLE/fwd, invalidates across classes"
        (SsaGraph.verifyDetailed opt |> List.isEmpty
         && loads.Length = 1 && loads.[0].RegClass = 1
         && faddUsesF1 && storeP8UsesIVal && loads2 = 2)

let private testWave1Bug3UnsignedCmpAndNarrowIntWidths () =
    // 1. Unsigned 64-bit compares vs Signed compares
    let uLtNeg = SsaGraph.evalConstOp mockTraits UCmpLt [| ConstVal.CInt -1L; ConstVal.CInt 0L |]
    let sLtNeg = SsaGraph.evalConstOp mockTraits CmpLt [| ConstVal.CInt -1L; ConstVal.CInt 0L |]
    let uGtNeg = SsaGraph.evalConstOp mockTraits UCmpGt [| ConstVal.CInt -1L; ConstVal.CInt 1L |]
    let uLeEq = SsaGraph.evalConstOp mockTraits UCmpLe [| ConstVal.CInt -1L; ConstVal.CInt -1L |]
    let uGeZero = SsaGraph.evalConstOp mockTraits UCmpGe [| ConstVal.CInt 0L; ConstVal.CInt -1L |]

    // 2. Narrow W8 / W16 / W32 constant folding wraparound & shift bounds & overflow trap guard
    let w8Add = SsaGraph.evalConstOp mockTraits (IntBin(IntWidth.W8, IntBinOp.Add)) [| ConstVal.CInt 200L; ConstVal.CInt 100L |]
    let w16Sub = SsaGraph.evalConstOp mockTraits (IntBin(IntWidth.W16, IntBinOp.Sub)) [| ConstVal.CInt 0L; ConstVal.CInt 1L |]
    let w32Mul = SsaGraph.evalConstOp mockTraits (IntBin(IntWidth.W32, IntBinOp.Mul)) [| ConstVal.CInt 0x10000L; ConstVal.CInt 0x10000L |]
    let w32SLt = SsaGraph.evalConstOp mockTraits (IntBin(IntWidth.W32, IntBinOp.CmpLt)) [| ConstVal.CInt 0xFFFFFFFFL; ConstVal.CInt 0L |]
    let w32ULt = SsaGraph.evalConstOp mockTraits (IntBin(IntWidth.W32, IntBinOp.UCmpLt)) [| ConstVal.CInt 0xFFFFFFFFL; ConstVal.CInt 0L |]
    let w8DivTrap = SsaGraph.evalConstOp mockTraits (IntBin(IntWidth.W8, IntBinOp.SDiv)) [| ConstVal.CInt -128L; ConstVal.CInt -1L |]
    let w32ShlBad = SsaGraph.evalConstOp mockTraits (IntBin(IntWidth.W32, IntBinOp.Shl)) [| ConstVal.CInt 1L; ConstVal.CInt 32L |]
    let w32ShlOk = SsaGraph.evalConstOp mockTraits (IntBin(IntWidth.W32, IntBinOp.Shl)) [| ConstVal.CInt 1L; ConstVal.CInt 31L |]
    let sext8 = SsaGraph.evalConstOp mockTraits (SExt 8) [| ConstVal.CInt 0xFFL |]
    let zext8 = SsaGraph.evalConstOp mockTraits (ZExt 8) [| ConstVal.CInt -1L |]

    // 3. Width-strict shift combining in SCCP & InstCombine:
    //    W32: shl(shl(x, 20), 20) MUST NOT combine to shl(x, 40)! (40 >= 32!)
    //    W32: shl(shl(x, 10), 15) SHOULD combine to shl(x, 25)! (25 < 32!)
    let b = FuncBuilder(mockTraits, 1)
    let x = b.Param()
    let c20 = b.Emit(0, Const (ConstVal.CInt 20L), [||])
    let c10 = b.Emit(0, Const (ConstVal.CInt 10L), [||])
    let c15 = b.Emit(0, Const (ConstVal.CInt 15L), [||])
    let shBad1 = b.Emit(0, IntBin(IntWidth.W32, IntBinOp.Shl), [| x; c20 |])
    let shBad2 = b.Emit(0, IntBin(IntWidth.W32, IntBinOp.Shl), [| shBad1; c20 |])
    let shOk1 = b.Emit(0, IntBin(IntWidth.W32, IntBinOp.Shl), [| x; c10 |])
    let shOk2 = b.Emit(0, IntBin(IntWidth.W32, IntBinOp.Shl), [| shOk1; c15 |])
    let sum = b.Emit(0, IntBin(IntWidth.W32, IntBinOp.Add), [| shBad2; shOk2 |])
    b.Term(0, Return (ValueSome sum))
    let shFn = b.Build(0)
    let optSh =
        Pipeline.standardOptPipeline { Pipeline.defaultOptConfig mockTraits with VerifyAfterEveryPass = true } shFn
    let blkSh = match DenseMap.tryGet optSh.Blocks (BlockId.ofIndex 0) with ValueSome x -> x | ValueNone -> failwith "missing"
    let hasConst40 = blkSh.Instrs |> Array.exists (fun i -> i.Op = Const (ConstVal.CInt 40L))
    let hasConst25 = blkSh.Instrs |> Array.exists (fun i -> i.Op = Const (ConstVal.CInt 25L))

    // 4. GVN mirror canonicalization for UCmpGt -> UCmpLt & InstCombine UCmpLe(x, x) -> true
    let b2 = FuncBuilder(mockTraits, 1)
    let p0 = b2.Param()
    let p1 = b2.Param()
    let u1 = b2.Emit(0, UCmpLt, [| p0; p1 |])
    let u2 = b2.Emit(0, UCmpGt, [| p1; p0 |]) // mirror of u1 -> GVN eliminates!
    let uSelf = b2.Emit(0, UCmpLe, [| p0; p0 |]) // -> true!
    let uAnd1 = b2.Emit(0, And, [| u1; u2 |])
    let uAnd2 = b2.Emit(0, And, [| uAnd1; uSelf |])
    b2.Term(0, Return (ValueSome uAnd2))
    let uFn = b2.Build(0)
    let uOpt =
        Pipeline.standardOptPipeline { Pipeline.defaultOptConfig mockTraits with VerifyAfterEveryPass = true } uFn
    let uBlk = match DenseMap.tryGet uOpt.Blocks (BlockId.ofIndex 0) with ValueSome x -> x | ValueNone -> failwith "missing"
    let uCmpCount = uBlk.Instrs |> Array.filter (fun i -> match i.Op with UCmpLt | UCmpGt | UCmpLe | UCmpGe -> true | _ -> false) |> Array.length
    let uSemEq =
        [ (-1L, 0L); (0L, -1L); (5L, 10L); (10L, 5L); (7L, 7L) ]
        |> List.forall (fun (av, bv) ->
            let r0 = evalSsaFunc mockTraits uFn [| ConstVal.CInt av; ConstVal.CInt bv |] [||]
            let r1 = evalSsaFunc mockTraits uOpt [| ConstVal.CInt av; ConstVal.CInt bv |] [||]
            evalResultsEqual r0 r1)

    expect "Wave1 Bug3: UCmpLt/Le/Gt/Ge, narrow IntWidth W8/W16/W32 folding & shift bounds, SExt/ZExt"
        (uLtNeg = ValueSome (ConstVal.CBool false)
         && sLtNeg = ValueSome (ConstVal.CBool true)
         && uGtNeg = ValueSome (ConstVal.CBool true)
         && uLeEq = ValueSome (ConstVal.CBool true)
         && uGeZero = ValueSome (ConstVal.CBool false)
         && w8Add = ValueSome (ConstVal.CInt 44L)
         && w16Sub = ValueSome (ConstVal.CInt 65535L)
         && w32Mul = ValueSome (ConstVal.CInt 0L)
         && w32SLt = ValueSome (ConstVal.CBool true)
         && w32ULt = ValueSome (ConstVal.CBool false)
         && w8DivTrap = ValueNone
         && w32ShlBad = ValueNone
         && w32ShlOk = ValueSome (ConstVal.CInt 0x80000000L)
         && sext8 = ValueSome (ConstVal.CInt -1L)
         && zext8 = ValueSome (ConstVal.CInt 255L)
         && not hasConst40 && hasConst25
         && uCmpCount = 1 && uSemEq)

let private testWave1Bug4SccpXorBoolFoldsToCBoolFalse () =
    // Xor(cond, cond) where cond = CmpLt(a, b) (non-constant CBool!) MUST fold to CBool false, NEVER CInt 0L!
    let b = FuncBuilder(mockTraits, 1)
    let pa = b.Param()
    let pb = b.Param()
    let cond = b.Emit(0, CmpLt, [| pa; pb |])
    let xored = b.Emit(0, Xor, [| cond; cond |])
    let cTrue = b.Emit(0, Const (ConstVal.CBool true), [||])
    let res = b.Emit(0, And, [| xored; cTrue |])
    b.Term(0, Return (ValueSome res))
    let fn = b.Build(0)

    let analysis, _, _, _ = Sccp.analyze mockTraits fn
    let latticeIsCBoolFalse =
        match DenseMap.tryGet analysis.Lattice xored with
        | ValueSome (LatticeVal.Const (ConstVal.CBool false)) -> true
        | _ -> false

    let opt = Pipeline.withVerify "SCCP-xor-bool" (Sccp.run mockTraits) fn
    let blk = match DenseMap.tryGet opt.Blocks (BlockId.ofIndex 0) with ValueSome x -> x | ValueNone -> failwith "missing"
    let hasNoCInt0 = not (blk.Instrs |> Array.exists (fun i -> i.Op = Const (ConstVal.CInt 0L)))
    let hasCBoolFalse = blk.Instrs |> Array.exists (fun i -> i.Op = Const (ConstVal.CBool false))
    let rOpt = evalSsaFunc mockTraits opt [| ConstVal.CInt 3L; ConstVal.CInt 9L |] [||]

    expect "Wave1 Bug4: SCCP Xor(bool, bool) folds to ConstVal.CBool false (never CInt 0L)"
        (latticeIsCBoolFalse && hasNoCInt0 && hasCBoolFalse && rOpt.RetVal = Some (ConstVal.CBool false))

let private testWave1Bug5ExactFloatHashSignedZeroAndFma () =
    // 1. GVN & fingerprint MUST NOT collide -0.0 and +0.0!
    let mkConstFn (v: float) =
        let b = FuncBuilder(mockTraits, 1)
        let c = b.Emit(0, Const (ConstVal.CFloat v), [||])
        b.Term(0, Return (ValueSome c))
        b.Build(0)

    let fpPos0 = SsaGraph.fingerprint mockTraits (mkConstFn 0.0)
    let fpNeg0 = SsaGraph.fingerprint mockTraits (mkConstFn -0.0)
    let fpTiny1 = SsaGraph.fingerprint mockTraits (mkConstFn 1e-12)
    let fpTiny2 = SsaGraph.fingerprint mockTraits (mkConstFn 2e-12)
    let fpSub1 = SsaGraph.fingerprint mockTraits (mkConstFn 5e-324)
    let fpSub2 = SsaGraph.fingerprint mockTraits (mkConstFn 1e-323)
    let fpHuge1 = SsaGraph.fingerprint mockTraits (mkConstFn 1e15)
    let fpHuge2 = SsaGraph.fingerprint mockTraits (mkConstFn (1e15 + 1.0))
    let fpGig1 = SsaGraph.fingerprint mockTraits (mkConstFn 1e100)
    let fpGig2 = SsaGraph.fingerprint mockTraits (mkConstFn 2e100)

    // GVN on a block containing BOTH +0.0 and -0.0, tiny floats, and huge floats must keep ALL distinct!
    let b = FuncBuilder(mockTraits, 1)
    let p0 = b.Emit(0, Const (ConstVal.CFloat 0.0), [||])
    let n0 = b.Emit(0, Const (ConstVal.CFloat -0.0), [||])
    let t1 = b.Emit(0, Const (ConstVal.CFloat 1e-12), [||])
    let t2 = b.Emit(0, Const (ConstVal.CFloat 2e-12), [||])
    let h1 = b.Emit(0, Const (ConstVal.CFloat 1e15), [||])
    let h2 = b.Emit(0, Const (ConstVal.CFloat (1e15 + 1.0)), [||])
    let s1 = b.Emit(0, FAdd, [| p0; n0 |])
    let s2 = b.Emit(0, FAdd, [| t1; t2 |])
    let s3 = b.Emit(0, FAdd, [| h1; h2 |])
    let s4 = b.Emit(0, FAdd, [| s1; s2 |])
    let s5 = b.Emit(0, FAdd, [| s4; s3 |])
    b.Term(0, Return (ValueSome s5))
    let gvnFn = Pipeline.withVerify "GVN-float-bits" (Gvn.run mockTraits) (b.Build(0))
    let gvnBlk = match DenseMap.tryGet gvnFn.Blocks (BlockId.ofIndex 0) with ValueSome x -> x | ValueNone -> failwith "missing"
    let floatConstCount =
        gvnBlk.Instrs
        |> Array.filter (fun i -> match i.Op with Const (ConstVal.CFloat _) -> true | _ -> false)
        |> Array.length

    // 2. IEEE-754 signed-zero FMin / FMax
    let fminPN = SsaGraph.evalConstOp mockTraits FMin [| ConstVal.CFloat 0.0; ConstVal.CFloat -0.0 |]
    let fminNP = SsaGraph.evalConstOp mockTraits FMin [| ConstVal.CFloat -0.0; ConstVal.CFloat 0.0 |]
    let fmaxNP = SsaGraph.evalConstOp mockTraits FMax [| ConstVal.CFloat -0.0; ConstVal.CFloat 0.0 |]
    let fmaxPN = SsaGraph.evalConstOp mockTraits FMax [| ConstVal.CFloat 0.0; ConstVal.CFloat -0.0 |]
    let isNegZeroVal = function ValueSome (ConstVal.CFloat f) -> SsaGraph.isFloatNegZero f | _ -> false
    let isPosZeroVal = function ValueSome (ConstVal.CFloat f) -> f = 0.0 && not (SsaGraph.isFloatNegZero f) | _ -> false

    // 3. Exact single-rounded FMA constant folding (no double rounding!)
    //    (1 + 2^-52) * (1 - 2^-52) - 1 = -2^-104 (exact FMA), whereas double-rounded (a*b)+c = 0.0!
    let eps = System.BitConverter.Int64BitsToDouble(0x3CB0000000000000L) // 2^-52
    let fmaA = 1.0 + eps
    let fmaB = 1.0 - eps
    let fmaFolded = SsaGraph.evalConstOp mockTraits Fma [| ConstVal.CFloat fmaA; ConstVal.CFloat fmaB; ConstVal.CFloat -1.0 |]
    let doubleRounded = fmaA * fmaB + (-1.0)
    let fmaExactOk =
        doubleRounded = 0.0
        && match fmaFolded with
           | ValueSome (ConstVal.CFloat r) -> r <> 0.0 && r = System.Math.FusedMultiplyAdd(fmaA, fmaB, -1.0)
           | _ -> false

    expect "Wave1 Bug5: exact IEEE-754 floatBits hashing (-0/+0/tiny/huge), signed-zero FMin/FMax, single-rounded FMA"
        (fpPos0 <> fpNeg0 && fpTiny1 <> fpTiny2 && fpSub1 <> fpSub2 && fpHuge1 <> fpHuge2 && fpGig1 <> fpGig2
         && floatConstCount = 6
         && isNegZeroVal fminPN && isNegZeroVal fminNP
         && isPosZeroVal fmaxNP && isPosZeroVal fmaxPN
         && fmaExactOk)

let private testWave1SsaVerifierDetailedAndPipelineEnforcement () =
    // 1. EntryBlockHasPhis
    let b1 = FuncBuilder(mockTraits, 1)
    let p1 = b1.Param()
    ignore (b1.Phi(0, [ (0, p1) ]))
    b1.Term(0, Return (ValueSome p1))
    let errEntryPhi = SsaGraph.verifyDetailed (b1.Build(0))
    let caughtEntryPhi = errEntryPhi |> List.exists (function EntryBlockHasPhis _ -> true | _ -> false)

    // 2. PhiMissingPredecessor (the exact gap in old SsaGraph.verify!)
    let b2 = FuncBuilder(mockTraits, 4)
    let cond = b2.Param()
    let c1 = b2.Emit(0, Const (ConstVal.CInt 1L), [||])
    b2.Term(0, Branch(cond, BlockId.ofIndex 1, BlockId.ofIndex 2))
    b2.Term(1, Jump (BlockId.ofIndex 3))
    b2.Term(2, Jump (BlockId.ofIndex 3))
    let badPhi = b2.Phi(3, [ (1, c1) ]) // missing predecessor B2!
    b2.Term(3, Return (ValueSome badPhi))
    let errMissingPred = SsaGraph.verifyDetailed (b2.Build(0))
    let caughtMissingPred = errMissingPred |> List.exists (function PhiMissingPredecessor _ -> true | _ -> false)

    // 3. PhiDuplicatePredecessor
    let b3 = FuncBuilder(mockTraits, 3)
    let cond3 = b3.Param()
    let c3 = b3.Emit(0, Const (ConstVal.CInt 3L), [||])
    b3.Term(0, Branch(cond3, BlockId.ofIndex 1, BlockId.ofIndex 2))
    b3.Term(1, Jump (BlockId.ofIndex 2))
    let dupPhi = b3.Phi(2, [ (0, c3); (1, c3); (1, c3) ]) // duplicate pred B1!
    b3.Term(2, Return (ValueSome dupPhi))
    let errDupPred = SsaGraph.verifyDetailed (b3.Build(0))
    let caughtDupPred = errDupPred |> List.exists (function PhiDuplicatePredecessor _ -> true | _ -> false)

    // 4. DuplicateDefinition
    let b4 = FuncBuilder(mockTraits, 1)
    let p4 = b4.Param()
    let v4 = b4.Emit(0, Const (ConstVal.CInt 1L), [||])
    let fn4 = b4.Build(0)
    let blk4 = match DenseMap.tryGet fn4.Blocks (BlockId.ofIndex 0) with ValueSome x -> x | ValueNone -> failwith "missing"
    let dupIns = { blk4.Instrs.[0] with Id = InstrId.ofIndex 99 } // same Dst v4!
    let blocks4 = DenseMap.createForBlocks 1
    DenseMap.set blocks4 (BlockId.ofIndex 0) { blk4 with Instrs = [| blk4.Instrs.[0]; dupIns |]; Term = Return (ValueSome p4) }
    let errDupDef = SsaGraph.verifyDetailed { fn4 with Blocks = blocks4 }
    let caughtDupDef = errDupDef |> List.exists (function DuplicateDefinition _ -> true | _ -> false)

    // 5. WrongArity (Add with 1 operand)
    let b5 = FuncBuilder(mockTraits, 1)
    let p5 = b5.Param()
    let badAdd = b5.Emit(0, Add, [| p5 |]) // arity 1 instead of 2!
    b5.Term(0, Return (ValueSome badAdd))
    let errArity = SsaGraph.verifyDetailed (b5.Build(0))
    let caughtArity = errArity |> List.exists (function WrongArity _ -> true | _ -> false)

    // 6. RegClassMismatch (FAdd rc=1 consuming arg of rc=0)
    let b6 = FuncBuilder(mockTraits, 1)
    let intP = b6.Param(regClass = 0)
    let fltP = b6.Param(regClass = 1)
    let badFAdd = b6.Emit(0, FAdd, [| intP; fltP |], regClass = 1)
    b6.Term(0, Return (ValueSome badFAdd))
    let errRc = SsaGraph.verifyDetailed (b6.Build(0))
    let caughtRc = errRc |> List.exists (function RegClassMismatch _ -> true | _ -> false)

    // 7. UseNotDominated (use in B2 of value defined in sibling B1)
    let b7 = FuncBuilder(mockTraits, 3)
    let c7 = b7.Param()
    b7.Term(0, Branch(c7, BlockId.ofIndex 1, BlockId.ofIndex 2))
    let onlyInB1 = b7.Emit(1, Const (ConstVal.CInt 7L), [||])
    b7.Term(1, Return (ValueSome onlyInB1))
    let badUse = b7.Emit(2, Add, [| onlyInB1; onlyInB1 |])
    b7.Term(2, Return (ValueSome badUse))
    let errDom = SsaGraph.verifyDetailed (b7.Build(0))
    let caughtDom = errDom |> List.exists (function UseNotDominated _ -> true | _ -> false)

    // 8. Pipeline.VerifyAfterEveryPass = true throws loudly naming the exact corrupting pass!
    let validFn =
        let bv = FuncBuilder(mockTraits, 1)
        let pv = bv.Param()
        bv.Term(0, Return (ValueSome pv))
        bv.Build(0)
    let corruptingPass : Pass<SsaFunc<MockTargetOp>> = fun _ -> b5.Build(0)
    let pipelineThrewWithPassName =
        try
            ignore (Pipeline.composeNamedVerified true [| Pipeline.named "BrokenTestPass" corruptingPass |] validFn)
            false
        with ex ->
            ex.Message.Contains("after:BrokenTestPass") && ex.Message.Contains("WrongArity")

    // Also confirm standardOptPipeline VerifyAfterEveryPass = true rejects bad input immediately!
    let stdInputRejected =
        try
            ignore (Pipeline.standardOptPipeline { Pipeline.defaultOptConfig mockTraits with VerifyAfterEveryPass = true } (b2.Build(0)))
            false
        with ex ->
            ex.Message.Contains("input") && ex.Message.Contains("PhiMissingPredecessor")

    expect "Wave1 Verifier: verifyDetailed catches entry-phi, missing/dup pred, dup-def, arity, RegClass, dom + Pipeline hard failure"
        (caughtEntryPhi && caughtMissingPred && caughtDupPred && caughtDupDef
         && caughtArity && caughtRc && caughtDom
         && pipelineThrewWithPassName && stdInputRejected)

/// Regression Test (Wave 2 Differential Fuzz Catch):
/// DceCfg straight-line block merging of a 2-block `do { ... } while (cond)` loop
/// (`B1 -> Jump B2`, `B2 -> Branch(cond, B1, B3)`) into a self-loop (`B1 -> Branch(cond, B1, B3)`)
/// MUST preserve B1's updated loop-carried phis (rewritten from `Pred=B2` to `Pred=B1`)
/// instead of overwriting `cur.Blocks.[B1]` with stale pre-rewrite `aBlk.Phis`!
let private testWave2DceCfgTwoBlockSelfLoopPhiPreservation () =
    // B0 (entry): init = param0; limit = param1; step = 8; jmp B1
    // B1 (header):
    //   p = phi(B0: init, B2: pNext)
    //   acc = phi(B0: 0, B2: accNext)
    //   accNext = acc + p
    //   pNext = p + step
    //   jmp B2
    // B2 (single-pred latch):
    //   cond = UCmpLe(pNext, limit)
    //   br cond ? B1 : B3
    // B3 (exit):
    //   ret accNext
    let b = FuncBuilder(mockTraits, 4)
    let pInit = b.Param()
    let pLimit = b.Param()
    let cZero = b.Emit(0, Const (ConstVal.CInt 0L), [||])
    let cStep = b.Emit(0, Const (ConstVal.CInt 8L), [||])
    b.Term(0, Jump (BlockId.ofIndex 1))

    let phiP = b.NewVReg()
    let phiAcc = b.NewVReg()
    let accNext = b.Emit(1, Add, [| phiAcc; phiP |])
    let pNext = b.Emit(1, Add, [| phiP; cStep |])
    b.Term(1, Jump (BlockId.ofIndex 2))
    b.AddPhi(1, phiP, [ (0, pInit); (2, pNext) ])
    b.AddPhi(1, phiAcc, [ (0, cZero); (2, accNext) ])

    let cond = b.Emit(2, UCmpLe, [| pNext; pLimit |])
    b.Term(2, Branch(cond, BlockId.ofIndex 1, BlockId.ofIndex 3))

    b.Term(3, Return (ValueSome accNext))

    let fn = b.Build(0)
    let cfg = { Pipeline.defaultOptConfig mockTraits with VerifyAfterEveryPass = true }
    let dceFn = DceCfg.run mockTraits fn
    let optFn = Pipeline.standardOptPipeline cfg fn

    // Evaluate with init=10, limit=34 -> iterations p=10, 18, 26, 34 -> sum = 88!
    let rOrig = evalSsaFunc mockTraits fn [| ConstVal.CInt 10L; ConstVal.CInt 34L |] [||]
    let rDce = evalSsaFunc mockTraits dceFn [| ConstVal.CInt 10L; ConstVal.CInt 34L |] [||]
    let rOpt = evalSsaFunc mockTraits optFn [| ConstVal.CInt 10L; ConstVal.CInt 34L |] [||]

    let verifyOk =
        SsaGraph.verifyDetailed dceFn |> List.isEmpty
        && SsaGraph.verifyDetailed optFn |> List.isEmpty

    expect "Wave2 Regression: DceCfg 2-block do-while loop merge preserves self-loop phis (no silent infinite loop)"
        (verifyOk
         && rOrig.RetVal = Some (ConstVal.CInt 88L)
         && rDce.RetVal = Some (ConstVal.CInt 88L)
         && rOpt.RetVal = Some (ConstVal.CInt 88L))

let private testDceCfgBatchedScaleLinear () =
    // Build 3,000-block straight-line merge chain + 3,000 empty forwarding blocks fanning into a join block.
    // The old O(B^2) cleanupCfg ran one block per full RPO+coalesce/substitute round and took tens of seconds.
    // Layout:
    //   0 .. (fanLen - 1): decision spine, each branches to (fanLen + k) or (k + 1) [last falls to join]
    //   fanLen .. (2 * fanLen - 1): empty forwarding blocks, each Jumps to `join`
    //   join = 2 * fanLen: jumps to `cStart`
    //   cStart .. (cStart + chainLen - 1): straight-line chain of `acc = acc + 1` blocks
    //   finalExit = cStart + chainLen: returns acc
    let chainLen = 3000
    let fanLen = 3000
    let join = 2 * fanLen
    let cStart = join + 1
    let finalExit = cStart + chainLen
    let b = FuncBuilder(mockTraits, finalExit + 1)
    let p0 = b.Param()
    let one = b.Emit(0, Const (ConstVal.CInt 1L), [||])
    let cmpOne = b.Emit(0, CmpEq, [| p0; one |])
    for k = 0 to fanLen - 1 do
        let fwd = fanLen + k
        let nextSpine = if k + 1 < fanLen then k + 1 else join
        if k > 0 then
            let _ = b.Emit(k, Add, [| p0; one |])
            ()
        b.Term(k, Branch(cmpOne, BlockId.ofIndex fwd, BlockId.ofIndex nextSpine))
        b.Term(fwd, Jump (BlockId.ofIndex join))
    b.Term(join, Jump (BlockId.ofIndex cStart))
    let mutable sumV = p0
    for j = 0 to chainLen - 1 do
        let blkIdx = cStart + j
        let nextBlk = blkIdx + 1
        sumV <- b.Emit(blkIdx, Add, [| sumV; one |])
        b.Term(blkIdx, Jump (BlockId.ofIndex nextBlk))
    b.Term(finalExit, Return (ValueSome sumV))

    let scaleFn = b.Build(0)
    let sw = System.Diagnostics.Stopwatch.StartNew()
    let opt = DceCfg.cleanupCfg DceCfg.defaultConfig scaleFn
    sw.Stop()
    let liveBlocks = Cfg.rpo (SsaGraph.toCfgView opt)
    let verifyOk = SsaGraph.verifyDetailed opt |> List.isEmpty
    let r = evalSsaFunc mockTraits opt [| ConstVal.CInt 42L |] [||]
    expect (sprintf "Scale Regression: DceCfg batched cleanupCfg collapses %d-chain + %d-fan in %dms (live=%d)" chainLen fanLen sw.ElapsedMilliseconds liveBlocks.Length)
        (verifyOk && liveBlocks.Length <= fanLen + 2 && sw.ElapsedMilliseconds < 2000L && r.RetVal = Some (ConstVal.CInt (42L + int64 chainLen)))

let runAll () : int =
    printfn "\n  Rbt.Compiler.Core SSA Opt / Schedule / RegAlloc Tests"
    testSccpBranchAndPhiFolding ()
    + testSccpAlgebraicAndStrengthReduction ()
    + testSccpFmaAndCustomFusionAndDivZeroSafety ()
    + testSccpOptimisticLoopConstantPhi ()
    + testGvnCrossBlockCommutativeAndScoping ()
    + testGvnPreservesMemoryOrdering ()
    + testGvnDuplicatePhisAndCrossLoopCse ()
    + testLicmHoistingAndPreheaderSynthesis ()
    + testLicmNestedLoopAndSafetyAndPressureCap ()
    + testLicmMultiEntryPreheaderSplitAndInvariantLoads ()
    + testDceDeadCyclicPhiAndCfgCleanupAndCoalescing ()
    + testDceClassPreservingCoalescing ()
    + testScheduleLatencyHidingLoadHoist ()
    + testSchedulePressureThrottlingVsLatency ()
    + testScheduleBarrierAndMemorySafety ()
    + testScheduleWarWawEdges ()
    + testRegAllocMultiClassOccupancyAndLoopSpillCost ()
    + testInterleavedCoreAndTargetPipeline ()
    + testInstCombineIntBitwiseSelectCmpAndCasts ()
    + testInstCombineReassociationChains ()
    + testInstCombineFpStrictVsContractVsFastAndFmaAndClamp ()
    + testInstCombinePropertyFuzz ()
    + testMemOptForwardingRleAndDse ()
    + testMemOptSoundnessNegativesAliasBarrierAndLoop ()
    + testScheduleCostModelStallReductionSlackAndPressure ()
    + testPipelineBatch2ComposableInterleaving ()
    + testWave1Bug1StrictFmaPipelineDefault ()
    + testWave1Bug2MemOptCrossRegClassNegative ()
    + testWave1Bug3UnsignedCmpAndNarrowIntWidths ()
    + testWave1Bug4SccpXorBoolFoldsToCBoolFalse ()
    + testWave1Bug5ExactFloatHashSignedZeroAndFma ()
    + testWave1SsaVerifierDetailedAndPipelineEnforcement ()
    + testWave2DceCfgTwoBlockSelfLoopPhiPreservation ()
    + testDceCfgBatchedScaleLinear ()
