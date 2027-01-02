/// Wave 5 — Core SSA (AliasAnalysis / BCE / LSR / dbtHotLoopPipeline),
/// Shared Freestanding `Arm64Peephole`, x86_64 LEA/CMOV/BMI1/BMI2 ISel,
/// ARM64 Shifted-ALU/BIC/MADD/CSEL/TBZ/CBZ/LDP-STP ISel, and Hot/Cold Layout Tests.
module TestCps.Wave5CoreIselTests

open System
open Rbt.Compiler.Core
open Js.Asm
open Js.Asm.Machine
open Js.Asm.BackendInterface
open Js.Asm.StructuredAsm
open Js.IR.Types
open Js.IR.LowIR

module A64 = Js.Asm.Arm64Asm
module AP = Rbt.Compiler.Core.Arm64Peephole
module LCG = Js.IR.LowCodeGen

let private expect (name: string) (cond: bool) : int =
    if cond then
        printfn "  PASS: %s" name
        0
    else
        printfn "  FAIL: %s" name
        1

// ============================================================================
// Helper: Compact SsaFunc Builder for Unit Tests
// ============================================================================

type private TestCustomOp =
    | TAlloca of int
    | TArrayLen
    | TArrayElemLoad
    | TArrayElemStore

let private testTraits : OpTraits<TestCustomOp> =
    { EffectOf = function
        | TAlloca _ -> Pure
        | TArrayLen -> ReadMemory
        | TArrayElemLoad -> ReadMemory
        | TArrayElemStore -> WriteMemory
      IsCommutative = fun _ -> false
      OpTag = function
        | TAlloca id -> 100 + id
        | TArrayLen -> 200
        | TArrayElemLoad -> 201
        | TArrayElemStore -> 202
      CustomEquals = (=)
      EvalConst = fun _ _ -> ValueNone
      TryFuse = fun _ _ _ -> ValueNone }

let private testAliasCfg : AliasConfig<TestCustomOp> =
    { ClassifyProvenance =
        ValueSome (fun ins ->
            match ins.Op with
            | Custom (TAlloca id) -> ObjProvenance.Alloca id
            | _ -> ObjProvenance.Unknown)
      ClassifyAccess =
        ValueSome (fun ins lookupDef ->
            match ins.Op with
            | CoreOp.Load when ins.Args.Length = 1 ->
                let b, off = AliasAnalysis.canonicalizeAddr lookupDef ins.Args.[0]
                MemLoad { Base = b; Offset = off; Space = 0; Size = 8 }
            | CoreOp.Store when ins.Args.Length = 2 ->
                let b, off = AliasAnalysis.canonicalizeAddr lookupDef ins.Args.[0]
                MemStore ({ Base = b; Offset = off; Space = 0; Size = 8 }, ins.Args.[1])
            | Custom TArrayLen when ins.Args.Length = 1 ->
                MemLoad { Base = ins.Args.[0]; Offset = 4L; Space = 2; Size = 4 }
            | Custom TArrayElemLoad -> MemUnknownRead
            | Custom TArrayElemStore -> MemUnknownWrite
            | _ -> MemNone)
      ClassifyTbaa =
        ValueSome (fun ins _ ->
            match ins.Op with
            | Custom TArrayLen -> TbaaTag.readOnly TbaaTag.TagArrayLength
            | Custom TArrayElemLoad | Custom TArrayElemStore -> TbaaTag.typed TbaaTag.TagArrayElement
            | _ -> TbaaTag.universal)
      NoAliasParams = ValueNone
      EnableRegClassTbaa = false
      DefaultAccessSize = 8 }

let private mkInstr (id: int) (op: CoreOp<'Op>) (dst: int) (args: int[]) (eff: EffectKind) : SsaInstr<'Op> =
    { Id = InstrId.ofIndex id
      Op = op
      Dst = if dst < 0 then VRegId.invalid else VRegId.ofIndex dst
      Args = args |> Array.map VRegId.ofIndex
      Effect = eff
      RegClass = 0 }

let private mkBlock (id: int) (phis: SsaPhi[]) (instrs: SsaInstr<'Op>[]) (term: SsaTerm) : SsaBlock<'Op> =
    { Id = BlockId.ofIndex id; Phis = phis; Instrs = instrs; Term = term }

let private mkFunc (vCount: int) (nextId: int) (pars: int[]) (blks: SsaBlock<'Op>[]) : SsaFunc<'Op> =
    let map = DenseMap.createForBlocks blks.Length
    for b in blks do DenseMap.set map b.Id b
    let prc = DenseMap.createForVRegs vCount
    for p in pars do DenseMap.set prc (VRegId.ofIndex p) 0
    { Entry = BlockId.ofIndex 0
      BlockCount = blks.Length
      VRegCount = vCount
      NextInstrId = nextId
      Params = pars |> Array.map VRegId.ofIndex
      ParamRegClasses = prc
      Blocks = map }

let private countOpInBlock (pred: CoreOp<'Op> -> bool) (fn: SsaFunc<'Op>) (bid: int) : int =
    match DenseMap.tryGet fn.Blocks (BlockId.ofIndex bid) with
    | ValueSome blk -> blk.Instrs |> Array.filter (fun i -> pred i.Op) |> Array.length
    | ValueNone -> 0

let private totalOps (pred: CoreOp<'Op> -> bool) (fn: SsaFunc<'Op>) : int =
    let rpo = Cfg.rpo (SsaGraph.toCfgView fn)
    let mutable c = 0
    for b in rpo do
        match DenseMap.tryGet fn.Blocks b with
        | ValueSome blk ->
            for ins in blk.Instrs do
                if pred ins.Op then c <- c + 1
        | ValueNone -> ()
    c

// ============================================================================
// 1. BasicAA / TBAA Soundness + Negative Tests (MemOpt & LICM)
// ============================================================================

let private testAliasAnalysisSoundness () : int =
    let mutable fails = 0

    // (a) Disjoint Alloca objects: store to alloca A, store to alloca B, load from alloca A -> forwarded!
    let fnDisjoint =
        mkFunc 6 10 [| 0; 1 |] [|
            mkBlock 0 [||] [|
                mkInstr 0 (Custom (TAlloca 1)) 2 [||] Pure
                mkInstr 1 (Custom (TAlloca 2)) 3 [||] Pure
                mkInstr 2 CoreOp.Store -1 [| 2; 0 |] WriteMemory
                mkInstr 3 CoreOp.Store -1 [| 3; 1 |] WriteMemory
                mkInstr 4 CoreOp.Load 4 [| 2 |] ReadMemory
            |] (SsaTerm.Return (ValueSome (VRegId.ofIndex 4)))
        |]
    let memCfg = MemOpt.withAliasAnalysis testAliasCfg MemOpt.defaultConfig<TestCustomOp>
    let optDisjoint = MemOpt.runWithConfig memCfg fnDisjoint
    fails <- fails + expect "BasicAA + MemOpt forwards load from Alloca1 across store to disjoint Alloca2"
        (SsaGraph.verifyDetailed optDisjoint = [] && totalOps (function CoreOp.Load -> true | _ -> false) optDisjoint = 0)

    // (b) Negative test: two unknown pointer params (p0, p1) MAY alias -> load MUST NOT be forwarded!
    let fnAliasing =
        mkFunc 5 10 [| 0; 1; 2; 3 |] [|
            mkBlock 0 [||] [|
                mkInstr 0 CoreOp.Store -1 [| 0; 2 |] WriteMemory
                mkInstr 1 CoreOp.Store -1 [| 1; 3 |] WriteMemory
                mkInstr 2 CoreOp.Load 4 [| 0 |] ReadMemory
            |] (SsaTerm.Return (ValueSome (VRegId.ofIndex 4)))
        |]
    let optAliasing = MemOpt.runWithConfig memCfg fnAliasing
    fails <- fails + expect "BasicAA negative: unknown pointer params p0/p1 conservatively MayAlias (load preserved)"
        (SsaGraph.verifyDetailed optAliasing = [] && totalOps (function CoreOp.Load -> true | _ -> false) optAliasing = 1)

    // (c) Distinct constant offsets from same base ([p+0] vs [p+8]) -> NoAlias; overlapping ([p+0] vs [p+4]) -> MayAlias!
    let fnOffsets =
        mkFunc 8 12 [| 0; 1; 2 |] [|
            mkBlock 0 [||] [|
                mkInstr 0 (Const (ConstVal.CInt 8L)) 3 [||] Pure
                mkInstr 1 CoreOp.Add 4 [| 0; 3 |] Pure
                mkInstr 2 CoreOp.Store -1 [| 0; 1 |] WriteMemory
                mkInstr 3 CoreOp.Store -1 [| 4; 2 |] WriteMemory
                mkInstr 4 CoreOp.Load 5 [| 0 |] ReadMemory
            |] (SsaTerm.Return (ValueSome (VRegId.ofIndex 5)))
        |]
    let optOffsets = MemOpt.runWithConfig memCfg fnOffsets
    fails <- fails + expect "BasicAA + MemOpt forwards [p+0] across disjoint [p+8] store"
        (SsaGraph.verifyDetailed optOffsets = [] && totalOps (function CoreOp.Load -> true | _ -> false) optOffsets = 0)

    let fnOverlap =
        mkFunc 8 12 [| 0; 1; 2 |] [|
            mkBlock 0 [||] [|
                mkInstr 0 (Const (ConstVal.CInt 4L)) 3 [||] Pure
                mkInstr 1 CoreOp.Add 4 [| 0; 3 |] Pure
                mkInstr 2 CoreOp.Store -1 [| 0; 1 |] WriteMemory
                mkInstr 3 CoreOp.Store -1 [| 4; 2 |] WriteMemory
                mkInstr 4 CoreOp.Load 5 [| 0 |] ReadMemory
            |] (SsaTerm.Return (ValueSome (VRegId.ofIndex 5)))
        |]
    let optOverlap = MemOpt.runWithConfig memCfg fnOverlap
    fails <- fails + expect "BasicAA negative: overlapping [p+0](8B) and [p+4](8B) MayAlias (load preserved)"
        (SsaGraph.verifyDetailed optOverlap = [] && totalOps (function CoreOp.Load -> true | _ -> false) optOverlap = 1)

    // (d) TBAA ReadOnly + LICM: loop writes array elements (TArrayElemStore) AND reads arr.Length (TArrayLen)
    //     + reads mutable aliasing array element (TArrayElemLoad).
    //     LICM MUST hoist TArrayLen out of loop, and MUST NOT hoist TArrayElemLoad!
    let fnLicm =
        mkFunc 12 20 [| 0; 1 |] [|
            // b0: preheader
            mkBlock 0 [||] [|
                mkInstr 0 (Const (ConstVal.CInt 0L)) 2 [||] Pure
                mkInstr 1 (Const (ConstVal.CInt 1L)) 3 [||] Pure
            |] (Jump (BlockId.ofIndex 1))
            // b1: loop header (i = phi(0, iNext))
            mkBlock 1 [|
                { OrigVar = VRegId.ofIndex 4; Result = VRegId.ofIndex 4
                  Incoming = [| { Pred = BlockId.ofIndex 0; Value = VRegId.ofIndex 2 }; { Pred = BlockId.ofIndex 2; Value = VRegId.ofIndex 9 } |] }
            |] [|
                mkInstr 2 (Custom TArrayLen) 5 [| 0 |] ReadMemory
                mkInstr 3 (Custom TArrayElemLoad) 6 [| 0 |] ReadMemory
                mkInstr 4 CoreOp.CmpLt 7 [| 4; 5 |] Pure
            |] (Branch (VRegId.ofIndex 7, BlockId.ofIndex 2, BlockId.ofIndex 3))
            // b2: loop body with array element store!
            mkBlock 2 [||] [|
                mkInstr 5 (Custom TArrayElemStore) -1 [| 0; 6 |] WriteMemory
                mkInstr 6 CoreOp.Add 9 [| 4; 3 |] Pure
            |] (Jump (BlockId.ofIndex 1))
            // b3: exit
            mkBlock 3 [||] [||] (SsaTerm.Return (ValueSome (VRegId.ofIndex 6)))
        |]
    let licmCfg : LicmConfig = { MaxHoistPressure = ValueNone; HoistInvariantLoads = true; MaxLoopPasses = 4 }
    let optLicm = Licm.runWithAlias testTraits licmCfg (ValueSome testAliasCfg) fnLicm
    let lenInPre = countOpInBlock (function Custom TArrayLen -> true | _ -> false) optLicm 0
    let lenInHdr = countOpInBlock (function Custom TArrayLen -> true | _ -> false) optLicm 1
    let elemLoadInHdr = countOpInBlock (function Custom TArrayElemLoad -> true | _ -> false) optLicm 1
    fails <- fails + expect "TBAA + LICM hoists immutable arr.Length across loop stores while keeping aliasing element load inside loop"
        (SsaGraph.verifyDetailed optLicm = [] && lenInPre = 1 && lenInHdr = 0 && elemLoadInHdr = 1)

    fails

// ============================================================================
// 2. BCE (Loop Bounds-Check Elimination) Soundness + Negative Tests
// ============================================================================

let private buildBoundsCheckLoop (initVal: int64) (guardOp: CoreOp<unit>) (useSubOneUpper: bool) : SsaFunc<unit> =
    // Params: v0 = len
    // b0: preheader -> v1 = initVal, v2 = 1, v3 = 0 (acc0), [v12 = len - 1 if useSubOneUpper]
    // b1: header -> v4 = phi(v1, v9), v5 = phi(v3, v10), cond = guardOp(v4, limit) -> br(cond, b2, b5)
    // b2: body -> chk = UCmpLt(v4, v0) -> br(chk, b3, b4_trap)
    // b3: ok -> v10 = Add(v5, v4), v9 = Add(v4, v2) -> jump b1
    // b4: trap -> Unreachable
    // b5: exit -> return v5
    let preInstrs =
        [| yield mkInstr 0 (Const (ConstVal.CInt initVal)) 1 [||] Pure
           yield mkInstr 1 (Const (ConstVal.CInt 1L)) 2 [||] Pure
           yield mkInstr 2 (Const (ConstVal.CInt 0L)) 3 [||] Pure
           if useSubOneUpper then yield mkInstr 3 CoreOp.Sub 11 [| 0; 2 |] Pure |]
    let limitV = if useSubOneUpper then 11 else 0
    mkFunc 13 30 [| 0 |] [|
        mkBlock 0 [||] preInstrs (Jump (BlockId.ofIndex 1))
        mkBlock 1 [|
            { OrigVar = VRegId.ofIndex 4; Result = VRegId.ofIndex 4
              Incoming = [| { Pred = BlockId.ofIndex 0; Value = VRegId.ofIndex 1 }; { Pred = BlockId.ofIndex 3; Value = VRegId.ofIndex 9 } |] }
            { OrigVar = VRegId.ofIndex 5; Result = VRegId.ofIndex 5
              Incoming = [| { Pred = BlockId.ofIndex 0; Value = VRegId.ofIndex 3 }; { Pred = BlockId.ofIndex 3; Value = VRegId.ofIndex 10 } |] }
        |] [|
            mkInstr 4 guardOp 6 [| 4; limitV |] Pure
        |] (Branch (VRegId.ofIndex 6, BlockId.ofIndex 2, BlockId.ofIndex 5))
        mkBlock 2 [||] [|
            mkInstr 5 CoreOp.UCmpLt 7 [| 4; 0 |] Pure
        |] (Branch (VRegId.ofIndex 7, BlockId.ofIndex 3, BlockId.ofIndex 4))
        mkBlock 3 [||] [|
            mkInstr 6 CoreOp.Add 10 [| 5; 4 |] Pure
            mkInstr 7 CoreOp.Add 9 [| 4; 2 |] Pure
        |] (Jump (BlockId.ofIndex 1))
        mkBlock 4 [||] [||] Unreachable
        mkBlock 5 [||] [||] (SsaTerm.Return (ValueSome (VRegId.ofIndex 5)))
    |]

let private hasUnreachableBlock (fn: SsaFunc<'Op>) : bool =
    let rpo = Cfg.rpo (SsaGraph.toCfgView fn)
    let mutable found = false
    for b in rpo do
        match DenseMap.tryGet fn.Blocks b with
        | ValueSome blk -> if blk.Term = Unreachable then found <- true
        | ValueNone -> ()
    found

let private testBceSoundness () : int =
    let mutable fails = 0
    let bcePipe =
        Pipeline.standardOptPipeline
            { Pipeline.defaultOptConfig OpTraits.unitTraits with
                EnableBce = true
                VerifyAfterEveryPass = true }

    // Positive 1: `for i = 0; i < len; i++` -> bounds check eliminated, trap deleted!
    let optLt = bcePipe (buildBoundsCheckLoop 0L CoreOp.CmpLt false)
    fails <- fails + expect "BCE positive: 0 <= i < len eliminates UCmpLt bounds check & deletes trap block"
        (SsaGraph.verifyDetailed optLt = [] && not (hasUnreachableBlock optLt))

    // Positive 2: `for i = 0; i <= len - 1; i++` -> bounds check eliminated, trap deleted!
    let optLeSub1 = bcePipe (buildBoundsCheckLoop 0L CoreOp.CmpLe true)
    fails <- fails + expect "BCE positive: 0 <= i <= len - 1 (F# for-loop) eliminates bounds check & deletes trap block"
        (SsaGraph.verifyDetailed optLeSub1 = [] && not (hasUnreachableBlock optLeSub1))

    // Negative 1: off-by-one `for i = 0; i <= len; i++` -> MUST NOT eliminate bounds check!
    let optOffByOne = bcePipe (buildBoundsCheckLoop 0L CoreOp.CmpLe false)
    fails <- fails + expect "BCE negative: off-by-one i <= len PRESERVES bounds check & trap block"
        (SsaGraph.verifyDetailed optOffByOne = [] && hasUnreachableBlock optOffByOne)

    // Negative 2: negative init `for i = -1; i < len; i++` -> MUST NOT eliminate bounds check!
    let optNegInit = bcePipe (buildBoundsCheckLoop -1L CoreOp.CmpLt false)
    fails <- fails + expect "BCE negative: negative init i = -1 PRESERVES bounds check & trap block"
        (SsaGraph.verifyDetailed optNegInit = [] && hasUnreachableBlock optNegInit)

    fails

// ============================================================================
// 3. LSR (Loop Strength Reduction) Test
// ============================================================================

let private testLsrSoundness () : int =
    // Loop: acc += load(base + i * 8) for i = 0..n-1
    let fn =
        mkFunc 15 30 [| 0; 1 |] [|
            // b0: preheader (v0 = base, v1 = n)
            mkBlock 0 [||] [|
                mkInstr 0 (Const (ConstVal.CInt 0L)) 2 [||] Pure
                mkInstr 1 (Const (ConstVal.CInt 1L)) 3 [||] Pure
                mkInstr 2 (Const (ConstVal.CInt 8L)) 4 [||] Pure
            |] (Jump (BlockId.ofIndex 1))
            // b1: header (i = v5, acc = v6)
            mkBlock 1 [|
                { OrigVar = VRegId.ofIndex 5; Result = VRegId.ofIndex 5
                  Incoming = [| { Pred = BlockId.ofIndex 0; Value = VRegId.ofIndex 2 }; { Pred = BlockId.ofIndex 2; Value = VRegId.ofIndex 12 } |] }
                { OrigVar = VRegId.ofIndex 6; Result = VRegId.ofIndex 6
                  Incoming = [| { Pred = BlockId.ofIndex 0; Value = VRegId.ofIndex 2 }; { Pred = BlockId.ofIndex 2; Value = VRegId.ofIndex 11 } |] }
            |] [|
                mkInstr 3 CoreOp.CmpLt 7 [| 5; 1 |] Pure
            |] (Branch (VRegId.ofIndex 7, BlockId.ofIndex 2, BlockId.ofIndex 3))
            // b2: body: off = i * 8; addr = base + off; v = load(addr); acc' = acc + v; i' = i + 1
            mkBlock 2 [||] [|
                mkInstr 4 CoreOp.Mul 8 [| 5; 4 |] Pure
                mkInstr 5 CoreOp.Add 9 [| 0; 8 |] Pure
                mkInstr 6 CoreOp.Load 10 [| 9 |] ReadMemory
                mkInstr 7 CoreOp.Add 11 [| 6; 10 |] Pure
                mkInstr 8 CoreOp.Add 12 [| 5; 3 |] Pure
            |] (Jump (BlockId.ofIndex 1))
            mkBlock 3 [||] [||] (SsaTerm.Return (ValueSome (VRegId.ofIndex 6)))
        |]
    let afterLsr = Lsr.run fn |> DceCfg.run OpTraits.unitTraits
    let mulsRemaining = totalOps (function CoreOp.Mul -> true | _ -> false) afterLsr
    let hdrPhiCount =
        match DenseMap.tryGet afterLsr.Blocks (BlockId.ofIndex 1) with
        | ValueSome blk -> blk.Phis.Length
        | ValueNone -> 0
    expect "LSR rewrites `base + i * 8` into incremental pointer IV (0 Mul inside loop, SSA verified)"
        (SsaGraph.verifyDetailed afterLsr = [] && mulsRemaining = 0 && hdrPhiCount = 3)

// ============================================================================
// 4. Shared Freestanding `Rbt.Compiler.Core.Arm64Peephole` & ARM64 ISel Tests
// ============================================================================

let private testArm64Peephole () : int =
    let mutable fails = 0

    // (a) Exhaustive 64-bit & 32-bit `tryDecodeSingleBitTst` proof across ALL bit positions 0..63!
    let mutable tstOk = true
    for b = 0 to 63 do
        let w64 = A64.tstImm true 5 (1UL <<< b)
        match AP.tryDecodeSingleBitTst w64 with
        | ValueSome (struct (5, b')) when b' = b -> ()
        | _ -> tstOk <- false
    for b = 0 to 31 do
        let w32 = A64.tstImm false 7 (1UL <<< b)
        match AP.tryDecodeSingleBitTst w32 with
        | ValueSome (struct (7, b')) when b' = b -> ()
        | _ -> tstOk <- false
    fails <- fails + expect "Arm64Peephole.tryDecodeSingleBitTst bit-exact across all 64+32 bit positions" tstOk

    // (b) DBT SHA-256 3-insn chain `MOV + ROR + EOR` -> single `EOR d, d, s, ROR #k`
    let stats = AP.createStats ()
    let seq1 = [|
        A64.movReg false 9 3               // mov w9, w3
        A64.rorImm false 9 9 6             // ror w9, w9, #6
        A64.eorReg false 9 4 9             // eor w9, w4, w9  (rt=9 overwritten -> 100% sound without liveness!)
        // MVN + AND -> BIC
        A64.mvnReg true 10 5               // mvn x10, x5
        A64.andReg true 10 6 10            // and x10, x6, x10 -> bic x10, x6, x5
        // MUL + ADD -> MADD
        A64.mul true 11 1 2                // mul x11, x1, x2
        A64.addReg true 11 11 3            // add x11, x11, x3 -> madd x11, x1, x2, x3
        // MUL + SUB -> MSUB
        A64.mul true 12 1 2                // mul x12, x1, x2
        A64.subReg true 12 3 12            // sub x12, x3, x12 -> msub x12, x1, x2, x3
        // Adjacent LDR -> LDP & adjacent negative STUR -> STP
        A64.ldrX 1 29 16
        A64.ldrX 2 29 24
        A64.ldstUnscaled A64.LdSt.Store 8 3 29 -16
        A64.ldstUnscaled A64.LdSt.Store 8 4 29 -8
        // Redundant MOV x, x and redundant UXTW after 32-bit ADD
        A64.movReg true 8 8
        A64.addReg false 13 1 2
        A64.uxtw 13 13
        // TST #(1<<7) + B.EQ +8 -> TBZ +4 (skip 1 insn)
        A64.tstImm true 5 (1UL <<< 7)
        A64.bcond A64.Cond.EQ 8
        A64.addImm true 0 0 1
        // CMP #0 + B.NE -4 -> CBZ/CBNZ
        A64.cmpImm true 6 0
        A64.bcond A64.Cond.NE (-4)
    |]
    let opt1 = AP.optimizeWordsWithStats stats seq1
    let expectedMadd = A64.madd true 11 1 2 3
    let expectedMsub = A64.msub true 12 1 2 3
    let expectedBic  = A64.bicReg true 10 6 5
    let expectedEorRor = A64.eorRegS false 9 4 3 A64.Shift.ROR 6
    let expectedLdp  = A64.ldpX A64.PairMode.Offset 1 2 29 16
    let expectedStp  = A64.stpX A64.PairMode.Offset 3 4 29 -16
    let hasWord w = opt1 |> Array.exists ((=) w)
    let hasTbz = opt1 |> Array.exists (fun w -> A64.classifyPcRel w = A64.TestBranch)
    let hasCbnz = opt1 |> Array.exists (fun w -> A64.classifyPcRel w = A64.CompareBranch)
    fails <- fails + expect "Arm64Peephole fuses EOR-ROR, BIC, MADD, MSUB, LDP, STP, TBZ, CBNZ & elides MOV/UXTW"
        (opt1.Length < seq1.Length - 8
         && hasWord expectedEorRor
         && hasWord expectedBic
         && hasWord expectedMadd
         && hasWord expectedMsub
         && hasWord expectedLdp
         && hasWord expectedStp
         && hasTbz && hasCbnz
         && stats.ShiftedAluFused >= 1 && stats.BicFused >= 1 && stats.MaddMsubFused >= 2
         && stats.LdpStpPaired >= 2 && stats.TbzCbzFused >= 2 && stats.RedundantMovExtElided >= 2)

    // (c) Arm64Masm.Branch emits single-word TBZ/TBNZ directly for single-bit CTest!
    let tbzBytes, tbzSite = Target.withTarget Target.Arm64 (fun () -> Masm.branch (CTest(true, Machine.W64, Reg.R7, Imm (1L <<< 3))) false)
    let tbzWord = A64.readWord tbzBytes 0
    fails <- fails + expect "Arm64Masm.Branch emits single-word TBZ (TinyBranch) for single-bit CTest"
        (tbzBytes.Length = 4 && tbzSite.Kind = TinyBranch && A64.classifyPcRel tbzWord = A64.TestBranch)

    // (d) Full LowIR -> ARM64 compile verifies MADD, BIC, CSEL, shifted-ADD & Arm64Peephole!
    Target.withTarget Target.Arm64 (fun () ->
        LCG.resetWave5CodegenDiagCounters ()
        let savedPeep = StructuredAsm.diagArm64PeepholeBytesSaved
        let a = VReg.stated 0 ValueKind.Int
        let b = VReg.stated 1 ValueKind.Int
        let c = VReg.stated 2 ValueKind.Int
        let vMul = VReg.stated 3 ValueKind.Int
        let vMadd = VReg.stated 4 ValueKind.Int
        let vNot = VReg.stated 5 ValueKind.Int
        let vBic = VReg.stated 6 ValueKind.Int
        let vSh = VReg.stated 7 ValueKind.Int
        let vShAdd = VReg.stated 8 ValueKind.Int
        let vCmp = VReg.stated 9 ValueKind.Int
        let body =
            LetPrim(vMul, LowOp(IMul W64), [Vreg a; Vreg b],
            LetPrim(vMadd, LowOp(IAdd W64), [Vreg c; Vreg vMul],
            LetPrim(vNot, LowOp(IXor W64), [Vreg b; Lit -1L],
            LetPrim(vBic, LowOp(IAnd W64), [Vreg vMadd; Vreg vNot],
            LetPrim(vSh, LowOp(IShl W64), [Vreg a; Lit 4L],
            LetPrim(vShAdd, LowOp(IAdd W64), [Vreg vBic; Vreg vSh],
            LetPrim(vCmp, LowOp(ICmp(W64, Gt)), [Vreg vShAdd; Vreg c],
            CaseRawBool(Vreg vCmp, Return (Vreg vShAdd), Return (Vreg c)))))))))
        let prog : Program =
            { Functions = [ { Name = "arm64_idioms"; Params = [a; b; c]; ThisParam = false; EnvParam = false; DirectCallAbi = true; Body = body } ]
              Main = Return (Lit 0L) }
        let code, _, _ = LCG.compileProgramToBytesWithSites (Js.Asm.Backend.current ()) BuiltinRegistry.empty prog false
        let hasCsel =
            let mutable f = false
            for off in 0 .. 4 .. code.Length - 4 do
                let w = A64.readWord code off
                if (w &&& 0x7FE00C00u) = 0x1A800000u then f <- true // CSEL
            f
        let _ = savedPeep
        fails <- fails + expect "LowIR -> ARM64 emits MADD, BIC, shifted-ADD, and branchless CSEL"
            (LCG.diagWave5MaddMsubEmitted >= 1L
             && LCG.diagWave5AndnBicEmitted >= 1L
             && LCG.diagWave5ShiftedAluEmitted >= 1L
             && LCG.diagWave5SelectsEmitted >= 1L
             && hasCsel))

    fails

// ============================================================================
// 5. x86_64 LEA / CMOV / BMI1 / BMI2 Encoding & Live Hardware Execution Tests
// ============================================================================

let private hasBytePattern (haystack: byte[]) (needle: byte[]) : bool =
    if needle.Length = 0 || needle.Length > haystack.Length then false
    else
        let mutable found = false
        for i = 0 to haystack.Length - needle.Length do
            if not found then
                let mutable eq = true
                for j = 0 to needle.Length - 1 do
                    if haystack.[i + j] <> needle.[j] then eq <- false
                if eq then found <- true
        found

type private Fn3Int64 = delegate of int64 * int64 * int64 -> int64

let private testX64IselAndBmi () : int =
    let mutable fails = 0

    // (a) 3-operand LEA encoding checks in X64Masm
    let leaAdd = Target.withTarget Target.X64 (fun () -> Masm.alu Add Machine.W64 Reg.R6 Reg.R7 (Rg Reg.R8))
    let leaDisp = Target.withTarget Target.X64 (fun () -> Masm.alu Add Machine.W64 Reg.R6 Reg.R7 (Imm 40L))
    let leaMul5 = Target.withTarget Target.X64 (fun () -> Masm.alu Mul Machine.W64 Reg.R6 Reg.R7 (Imm 5L))
    let leaMul9 = Target.withTarget Target.X64 (fun () -> Masm.alu Mul Machine.W64 Reg.R6 Reg.R7 (Imm 9L))
    fails <- fails + expect "x86_64 X64Masm emits single 3-operand LEA (0x8D) for Add/Disp/Mul3-5-9"
        (leaAdd |> Array.contains 0x8Duy
         && leaDisp |> Array.contains 0x8Duy
         && leaMul5 |> Array.contains 0x8Duy
         && leaMul9 |> Array.contains 0x8Duy
         && leaAdd.Length <= 5 && leaMul5.Length <= 5)

    // (b) BMI2 SHLX/SHRX/SARX/RORX + BMI1 ANDN encoding checks + safe baseline fallback
    let shlxBmi2, rorxBmi2, andnBmi1 =
        Target.withTarget Target.X64 (fun () ->
            Target.withX64Bmi true true (fun () ->
                Masm.alu Shl Machine.W64 Reg.R6 Reg.R7 (Rg Reg.R8),
                Masm.alu Ror Machine.W64 Reg.R6 Reg.R7 (Imm 13L),
                Masm.andn Machine.W64 Reg.R6 Reg.R7 Reg.R8))
    let shlBase, rorBase, andnBase =
        Target.withTarget Target.X64 (fun () ->
            Target.withX64Bmi false false (fun () ->
                Masm.alu Shl Machine.W64 Reg.R6 Reg.R7 (Rg Reg.R8),
                Masm.alu Ror Machine.W64 Reg.R6 Reg.R7 (Imm 13L),
                Masm.andn Machine.W64 Reg.R6 Reg.R7 Reg.R8))
    fails <- fails + expect "x86_64 emits VEX BMI2 SHLX/RORX & BMI1 ANDN when enabled, and safe baseline fallback when disabled"
        (shlxBmi2.[0] = 0xC4uy && shlxBmi2.Length = 5
         && rorxBmi2.[0] = 0xC4uy && rorxBmi2.Length = 6
         && andnBmi1.[0] = 0xC4uy && andnBmi1.Length = 5
         && shlBase.[0] <> 0xC4uy && shlBase.Length > shlxBmi2.Length
         && rorBase.[0] <> 0xC4uy
         && andnBase.[0] <> 0xC4uy)

    // (c) Live hardware execution on x86_64 host: prove BMI1/BMI2 & baseline fallback return IDENTICAL bit-exact values!
    if Target.host = Target.X64 then
        let runSeq (bmi1: bool) (bmi2: bool) (aVal: int64) (bVal: int64) (shVal: int64) : int64 =
            Target.withX64Bmi bmi1 bmi2 (fun () ->
                use jit = new Js.Asm.Jit.JitCompiler(4096)
                let code =
                    Array.concat [
                        // SysV args: R7(RDI)=aVal, R6(RSI)=bVal, R2(RDX)=shVal
                        // R8 = shlx(aVal, shVal)
                        Masm.alu Shl Machine.W64 Reg.R8 Reg.R7 (Rg Reg.R2)
                        // R9 = shrx(aVal, shVal)
                        Masm.alu Shr Machine.W64 Reg.R9 Reg.R7 (Rg Reg.R2)
                        // R10 = sarx(aVal, shVal)
                        Masm.alu Sar Machine.W64 Reg.R10 Reg.R7 (Rg Reg.R2)
                        // R11 = rorx(bVal, 11)
                        Masm.alu Ror Machine.W64 Reg.R11 Reg.R6 (Imm 11L)
                        // R0 = andn(aVal, bVal) = (~aVal) & bVal
                        Masm.andn Machine.W64 Reg.R0 Reg.R7 Reg.R6
                        // Mix all results using 3-op LEA!
                        Masm.alu Add Machine.W64 Reg.R0 Reg.R0 (Rg Reg.R8)
                        Masm.alu Xor Machine.W64 Reg.R0 Reg.R0 (Rg Reg.R9)
                        Masm.alu Add Machine.W64 Reg.R0 Reg.R0 (Rg Reg.R10)
                        Masm.alu Xor Machine.W64 Reg.R0 Reg.R0 (Rg Reg.R11)
                        Masm.ret ()
                    ]
                let ptr = jit.WriteCode code
                let fn = System.Runtime.InteropServices.Marshal.GetDelegateForFunctionPointer<Fn3Int64>(ptr)
                fn.Invoke(aVal, bVal, shVal))
        let rBmi = runSeq true true 0x123456789ABCDEF0L -0x1FEDCBA987654321L 7L
        let rBase = runSeq false false 0x123456789ABCDEF0L -0x1FEDCBA987654321L 7L
        let rBmi2 = runSeq true true -42L 0x55AA55AA55AA55AAL 3L
        let rBase2 = runSeq false false -42L 0x55AA55AA55AA55AAL 3L
        fails <- fails + expect "x86_64 live execution: BMI1/BMI2 (SHLX/SHRX/SARX/RORX/ANDN) bit-exact vs baseline fallback"
            (rBmi = rBase && rBmi2 = rBase2)

        // (d) LowIR -> x86_64 emits CMOVcc (0x0F 0x4x) and fused LEA (0x8D)
        LCG.resetWave5CodegenDiagCounters ()
        let x = VReg.stated 0 ValueKind.Int
        let y = VReg.stated 1 ValueKind.Int
        let idx = VReg.stated 2 ValueKind.Int
        let vSc = VReg.stated 3 ValueKind.Int
        let vAddr = VReg.stated 4 ValueKind.Int
        let vDisp = VReg.stated 5 ValueKind.Int
        let vCmp = VReg.stated 6 ValueKind.Int
        let body =
            LetPrim(vSc, LowOp(IShl W64), [Vreg idx; Lit 3L],
            LetPrim(vAddr, LowOp(IAdd W64), [Vreg x; Vreg vSc],
            LetPrim(vDisp, LowOp(IAdd W64), [Vreg vAddr; Lit 16L],
            LetPrim(vCmp, LowOp(ICmp(W64, Lt)), [Vreg vDisp; Vreg y],
            CaseRawBool(Vreg vCmp, Return (Vreg y), Return (Vreg vDisp))))))
        let prog : Program =
            { Functions = [ { Name = "x64_lea_cmov"; Params = [x; y; idx]; ThisParam = false; EnvParam = false; DirectCallAbi = true; Body = body } ]
              Main = Return (Lit 0L) }
        let code, _, _ = LCG.compileProgramToBytesWithSites (Js.Asm.Backend.current ()) BuiltinRegistry.empty prog false
        let hasCmov =
            let mutable f = false
            for i = 0 to code.Length - 2 do
                if code.[i] = 0x0Fuy && code.[i + 1] >= 0x40uy && code.[i + 1] <= 0x4Fuy then f <- true
            f
        let hasLea = code |> Array.contains 0x8Duy
        fails <- fails + expect "LowIR -> x86_64 emits fused 3-op LEA [base+idx*8+16] and branchless CMOVcc"
            (LCG.diagWave5LeaFused >= 1L && LCG.diagWave5SelectsEmitted >= 1L && hasCmov && hasLea)

    fails

// ============================================================================
// 6. Hot / Cold Block Layout Splitting Test
// ============================================================================

let private testHotColdLayout () : int =
    let backend = Js.Asm.Backend.current ()
    let savedSunk = StructuredAsm.diagColdBlocksSunk
    let s =
        LabelBlock [
            ("fn_entry", seqList [
                Instr (Masm.movImm Machine.W64 Reg.R0 0L)
                StructuredAsm.Goto "loop_hdr"
            ])
            ("loop_hdr", seqList [
                Br(CCmp(Machine.Lt, Machine.W64, Reg.R0, Imm 100L), "loop_body", "loop_exit")
            ])
            ("loop_body", seqList [
                // Cold bounds check & GC check inside loop!
                Br(CCmp(Machine.LtU, Machine.W64, Reg.R0, Imm 100L), "loop_gc_chk", "bounds_fail_cold")
            ])
            ("bounds_fail_cold", seqList [
                CallExternalSym "rt_panic_bounds"
                Ret
            ])
            ("loop_gc_chk", seqList [
                Br(CCmp(Machine.Lt, Machine.W64, Reg.R0, Imm 999L), "loop_latch", "gc_trig_slow")
            ])
            ("gc_trig_slow", seqList [
                CallExternalSym "rt_gc"
                StructuredAsm.Goto "loop_latch"
            ])
            ("loop_latch", seqList [
                Instr (Masm.alu Add Machine.W64 Reg.R0 Reg.R0 (Imm 1L))
                StructuredAsm.Goto "loop_hdr"
            ])
            ("loop_exit", seqList [
                Ret
            ])
        ]
    let cfg = lowerToCfg "hot_cold_test" Map.empty s
    let _, _, _, labels, _ = emitWithRelocations backend cfg
    let hdrOff = labels.["loop_hdr"]
    let bodyOff = labels.["loop_body"]
    let gcChkOff = labels.["loop_gc_chk"]
    let latchOff = labels.["loop_latch"]
    let maxHotLoopOff = max (max hdrOff bodyOff) (max gcChkOff latchOff)
    let boundsColdOff = labels.["bounds_fail_cold"]
    let gcColdOff = labels.["gc_trig_slow"]
    expect "Hot/Cold layout sinks rt_gc & bounds_fail_cold strictly past entire hot loop body"
        (boundsColdOff > maxHotLoopOff
         && gcColdOff > maxHotLoopOff
         && StructuredAsm.diagColdBlocksSunk > savedSunk)

// ============================================================================
// 7. DBT Hot-Loop `SsaGraph` -> `Pipeline.dbtHotLoopPipeline` + `Arm64Peephole`
// ============================================================================

let private testDbtHotLoopPipeline () : int =
    // Simulate a hot Crysis-style x86_64 loop lifted to SsaFunc<unit>:
    //   - Loop-invariant constant/base computations inside loop body (LICM!)
    //   - Redundant expressions (GVN + InstCombine!)
    //   - Bounds check `0 <= i < len` (BCE -> trap deleted!)
    //   - `base + i * 8` addressing (LSR -> incremental pointer IV!)
    //   - Redundant load after non-aliasing store (MemOpt!)
    let fn =
        mkFunc 22 40 [| 0; 1; 2 |] [|
            // b0: preheader (v0 = basePtr, v1 = len, v2 = scaleArg)
            mkBlock 0 [||] [|
                mkInstr 0 (Const (ConstVal.CInt 0L)) 3 [||] Pure
                mkInstr 1 (Const (ConstVal.CInt 1L)) 4 [||] Pure
                mkInstr 2 (Const (ConstVal.CInt 8L)) 5 [||] Pure
            |] (Jump (BlockId.ofIndex 1))
            // b1: loop header (i = v6, acc = v7)
            mkBlock 1 [|
                { OrigVar = VRegId.ofIndex 6; Result = VRegId.ofIndex 6
                  Incoming = [| { Pred = BlockId.ofIndex 0; Value = VRegId.ofIndex 3 }; { Pred = BlockId.ofIndex 3; Value = VRegId.ofIndex 18 } |] }
                { OrigVar = VRegId.ofIndex 7; Result = VRegId.ofIndex 7
                  Incoming = [| { Pred = BlockId.ofIndex 0; Value = VRegId.ofIndex 3 }; { Pred = BlockId.ofIndex 3; Value = VRegId.ofIndex 17 } |] }
            |] [|
                mkInstr 3 CoreOp.CmpLt 8 [| 6; 1 |] Pure
            |] (Branch (VRegId.ofIndex 8, BlockId.ofIndex 2, BlockId.ofIndex 5))
            // b2: bounds check block (0 <= i < len)
            mkBlock 2 [||] [|
                mkInstr 4 CoreOp.UCmpLt 9 [| 6; 1 |] Pure
            |] (Branch (VRegId.ofIndex 9, BlockId.ofIndex 3, BlockId.ofIndex 4))
            // b3: hot loop body with invariant math, redundant CSE, and `base + i * 8` load!
            mkBlock 3 [||] [|
                mkInstr 5 CoreOp.Add 10 [| 2; 5 |] Pure       // loop-invariant!
                mkInstr 6 CoreOp.Add 11 [| 2; 5 |] Pure       // redundant GVN duplicate!
                mkInstr 7 CoreOp.Add 12 [| 10; 11 |] Pure     // loop-invariant!
                mkInstr 8 CoreOp.Mul 13 [| 6; 5 |] Pure       // i * 8 (LSR!)
                mkInstr 9 CoreOp.Add 14 [| 0; 13 |] Pure      // base + i * 8 (LSR!)
                mkInstr 10 CoreOp.Load 15 [| 14 |] ReadMemory
                mkInstr 11 CoreOp.Add 16 [| 15; 12 |] Pure
                mkInstr 12 CoreOp.Add 17 [| 7; 16 |] Pure
                mkInstr 13 CoreOp.Add 18 [| 6; 4 |] Pure
            |] (Jump (BlockId.ofIndex 1))
            // b4: bounds trap (should be deleted by BCE + SCCP + DCE+CFG!)
            mkBlock 4 [||] [||] Unreachable
            // b5: exit
            mkBlock 5 [||] [||] (SsaTerm.Return (ValueSome (VRegId.ofIndex 7)))
        |]

    let loopInstrsBefore =
        let cfg = SsaGraph.toCfgView fn
        let dom = Dominators.compute cfg
        let loops = Cfg.naturalLoops cfg dom
        let mutable cnt = 0
        for b in dom.RpoOrder do
            if loops.Length > 0 && DenseBitset.contains loops.[0].Body b then
                match DenseMap.tryGet fn.Blocks b with
                | ValueSome blk -> cnt <- cnt + blk.Instrs.Length
                | ValueNone -> ()
        cnt

    let dbtCfg =
        { Pipeline.defaultDbtHotLoopConfig OpTraits.unitTraits with
            VerifyAfterEveryPass = true }
    let opt = Pipeline.dbtHotLoopPipeline dbtCfg fn

    let loopInstrsAfter =
        let cfg = SsaGraph.toCfgView opt
        let dom = Dominators.compute cfg
        let loops = Cfg.naturalLoops cfg dom
        let mutable cnt = 0
        for b in dom.RpoOrder do
            if loops.Length > 0 && DenseBitset.contains loops.[0].Body b then
                match DenseMap.tryGet opt.Blocks b with
                | ValueSome blk -> cnt <- cnt + blk.Instrs.Length
                | ValueNone -> ()
        cnt

    let mulsAfter = totalOps (function CoreOp.Mul -> true | _ -> false) opt

    // Also run Arm64Peephole on lifted ARM64 loop words to verify end-to-end DBT codegen shrink!
    let armWords = [|
        A64.movReg true 8 1
        A64.lslImm true 8 8 3
        A64.addReg true 8 0 8     // -> add x8, x0, x1, lsl #3
        A64.ldrX 2 8 0
        A64.ldrX 3 8 8            // -> ldp x2, x3, [x8, #0]
        A64.mul true 9 2 3
        A64.addReg true 9 4 9     // -> madd x9, x2, x3, x4
        A64.movReg true 4 9
        A64.movReg true 4 4       // redundant self-mov
    |]
    let armStats = AP.createStats ()
    let armOpt = AP.optimizeWordsWithStats armStats armWords

    expect (sprintf "DBT hot-loop pipeline: loop instrs %d -> %d, Muls=%d, trap deleted, ARM64 words %d -> %d (VerifyAfterEveryPass=true)"
                loopInstrsBefore loopInstrsAfter mulsAfter armWords.Length armOpt.Length)
        (SsaGraph.verifyDetailed opt = []
         && loopInstrsAfter < loopInstrsBefore - 3
         && mulsAfter = 0
         && not (hasUnreachableBlock opt)
         && armOpt.Length <= 4
         && AP.totalFusions armStats >= 4)

// ============================================================================
// 8. LowIrToCore Dom-Tree Nested MultiLabel & WASM Builtin LICM/GVN Tests
// ============================================================================

let private testLowIrToCoreDomTreeAndWasmBuiltins () : int =
    let mutable fails = 0
    // Build a nested loop with outer live bindings (`inst`, `baseIdx`, `n`, `outerBias`)
    // and duplicate/loop-invariant `wasm_checked_effective(baseIdx, 16)` inside the inner loop!
    let inst = VReg.stated 0 ValueKind.RawAddr
    let baseIdx = VReg.stated 1 ValueKind.Int
    let n = VReg.stated 2 ValueKind.Int
    let outerBias = VReg.stated 3 ValueKind.Int
    let i = VReg.stated 4 ValueKind.Int
    let accOuter = VReg.stated 5 ValueKind.Int
    let j = VReg.stated 6 ValueKind.Int
    let accInner = VReg.stated 7 ValueKind.Int
    let cOuter = VReg.stated 8 ValueKind.Int
    let cInner = VReg.stated 9 ValueKind.Int
    let eff1 = VReg.stated 10 ValueKind.Int
    let eff2 = VReg.stated 11 ValueKind.Int
    let tSum = VReg.stated 12 ValueKind.Int
    let tBias = VReg.stated 13 ValueKind.Int
    let accInnerNext = VReg.stated 14 ValueKind.Int
    let jNext = VReg.stated 15 ValueKind.Int
    let iNext = VReg.stated 16 ValueKind.Int
    let inBounds = VReg.stated 17 ValueKind.Int
    let addr = VReg.stated 18 ValueKind.RawAddr
    let body =
        LetPrim(outerBias, LowOp(IAdd W64), [ Vreg n; Lit 7L ],
        MultiLabel [
            ("outer_entry", [], GotoArgs("outer_hdr", [ Lit 0L; Lit 0L ]))
            ("outer_hdr", [ i; accOuter ],
                LetPrim(cOuter, LowOp(ICmp(W64, Lt)), [ Vreg i; Vreg n ],
                CaseRawBool(Vreg cOuter,
                    GotoArgs("inner_hdr", [ Lit 0L; Vreg accOuter ]),
                    Return (Vreg accOuter))))
            ("inner_hdr", [ j; accInner ],
                LetPrim(cInner, LowOp(ICmp(W64, Lt)), [ Vreg j; Vreg n ],
                CaseRawBool(Vreg cInner,
                    LetPrim(eff1, LowBuiltin "wasm_checked_effective", [ Vreg baseIdx; Lit 16L ],
                    LetPrim(eff2, LowBuiltin "wasm_checked_effective", [ Vreg baseIdx; Lit 16L ],
                    LetPrim(inBounds, LowBuiltin "wasm_checked_in_bounds", [ Vreg inst; Vreg eff1; Lit 4L; Lit 8L ],
                    CaseRawBool(Vreg inBounds,
                        LetPrim(addr, LowBuiltin "wasm_checked_address", [ Vreg inst; Vreg eff2; Lit 4L; Lit 0L ],
                        Store(W32, Vreg addr, Vreg j,
                        LetPrim(tSum, LowOp(IAdd W64), [ Vreg eff1; Vreg eff2 ],
                        LetPrim(tBias, LowOp(IAdd W64), [ Vreg tSum; Vreg outerBias ],
                        LetPrim(accInnerNext, LowOp(IAdd W64), [ Vreg accInner; Vreg tBias ],
                        LetPrim(jNext, LowOp(IAdd W64), [ Vreg j; Lit 1L ],
                        GotoArgs("inner_hdr", [ Vreg jNext; Vreg accInnerNext ]))))))),
                        Return (Lit -1L))))),
                    LetPrim(iNext, LowOp(IAdd W64), [ Vreg i; Lit 1L ],
                    GotoArgs("outer_hdr", [ Vreg iNext; Vreg accInner ])))))
        ])
    let pars = [ inst; baseIdx; n ]
    let opt = Js.IR.LowIrToCore.optimizeBodyForce "wasm_nested_loop_test" pars body
    let kindErrs = Js.IR.LowIR.verifyKinds "wasm_nested_loop_test" pars opt

    // Inspect reconstructed MultiLabel structure:
    //  - must contain nested MultiLabel (dominator-tree nesting)
    //  - every non-entry MultiLabel block must have <= 2 params (only real SSA phis, NO synthetic extraLiveIns!)
    //  - `wasm_checked_effective` must appear at most once (GVN CSE + LICM hoist!)
    let mutable maxMlDepth = 0
    let mutable maxBlockParams = 0
    let mutable effectiveCalls = 0
    let rec walk (depth: int) (e: Expr) =
        match e with
        | MultiLabel blocks ->
            let d = depth + 1
            if d > maxMlDepth then maxMlDepth <- d
            for (_, ps, b) in blocks do
                if ps.Length > maxBlockParams then maxBlockParams <- ps.Length
                walk d b
        | LetPrim(_, prim, _, rest) ->
            match primopBuiltinName prim with
            | Some "wasm_checked_effective" -> effectiveCalls <- effectiveCalls + 1
            | _ -> ()
            walk depth rest
        | LetAtom(_, _, rest) | LetLoad(_, _, _, rest) | LetPtrAdd(_, _, _, rest)
        | LetStackAlloc(_, _, rest) | LetHeapLoad(_, _, _, _, rest) | LetHeapRecord(_, _, _, rest)
        | Store(_, _, _, rest) | HeapStore(_, _, _, _, rest)
        | Call(_, _, _, rest) | CallIndirect(_, _, _, rest) | CallDirect(_, _, _, rest)
        | Label(_, rest) -> walk depth rest
        | CaseRawBool(_, t, f) | CaseTaggedBool(_, t, f) -> walk depth t; walk depth f
        | _ -> ()
    walk 0 opt

    fails <- fails + expect
        (sprintf "LowIrToCore.optimizeBodyForce: nested MultiLabel depth=%d, maxParams=%d (<=2, 0 extraLiveIns), effective=%d (<=1), verifyKinds=[]"
            maxMlDepth maxBlockParams effectiveCalls)
        (not (obj.ReferenceEquals(opt, body))
         && List.isEmpty kindErrs
         && maxMlDepth >= 2
         && maxBlockParams <= 2
         && effectiveCalls = 1)
    fails

let runAll () : int =
    printfn "=== Wave 5 Core SSA (AliasAnalysis / BCE / LSR / DBT) + Backend ISel + Arm64Peephole + Hot/Cold Layout Tests ==="
    let mutable failures = 0
    failures <- failures + testAliasAnalysisSoundness ()
    failures <- failures + testBceSoundness ()
    failures <- failures + testLsrSoundness ()
    failures <- failures + testArm64Peephole ()
    failures <- failures + testX64IselAndBmi ()
    failures <- failures + testHotColdLayout ()
    failures <- failures + testDbtHotLoopPipeline ()
    failures <- failures + testLowIrToCoreDomTreeAndWasmBuiltins ()
    if failures = 0 then
        printfn "=== Wave5CoreIselTests: ALL PASSED (0 failures) ==="
    else
        printfn "=== Wave5CoreIselTests: %d FAILED ===" failures
    failures
