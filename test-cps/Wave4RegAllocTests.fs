/// Wave 4 — Multi-Class Coalescing RegAlloc, Rematerialization, Live-Range Splitting,
/// FP PostRaVerify, and Multi-Arch Register Pool / ABI Verification Tests.
module TestCps.Wave4RegAllocTests

open System
open System.Collections.Generic
open Rbt.Compiler.Core
open Js.Asm
open Js.Asm.Machine
open Js.Asm.StructuredAsm
open Js.IR
open Js.IR.Types
open Js.IR.LowIR

module LCG = Js.IR.LowCodeGen

let private expect label cond =
    if cond then
        printfn "  PASS: %s" label
        0
    else
        printfn "  FAIL: %s" label
        1

let private mkRange (v: int) (s: int) (e: int) (cls: int) : LiveRange =
    { VReg = VRegId.ofIndex v
      Start = InstrId.ofIndex s
      End = InstrId.ofIndex e
      RegClass = cls }

// ============================================================================
// 1. Core RegAlloc.colorCoalescing: Move Coalescing + Biased RegHints + Multi-Class
// ============================================================================

let private testColorCoalescingMoveAndRegHints () =
    let vCount = 8
    let ranges = DenseMap.createForVRegs vCount
    // GPR class (0): copy chain v0 -> v1 -> v2 (non-overlapping) + interfering v3
    // v0: [0, 3), v1: [3, 6), v2: [6, 9), v3: [0, 9)
    DenseMap.set ranges (VRegId.ofIndex 0) (mkRange 0 0 3 0)
    DenseMap.set ranges (VRegId.ofIndex 1) (mkRange 1 3 6 0)
    DenseMap.set ranges (VRegId.ofIndex 2) (mkRange 2 6 9 0)
    DenseMap.set ranges (VRegId.ofIndex 3) (mkRange 3 0 9 0)
    // FPR class (1): copy pair v4 -> v5 (non-overlapping) + interfering v6, v7
    DenseMap.set ranges (VRegId.ofIndex 4) (mkRange 4 0 4 1)
    DenseMap.set ranges (VRegId.ofIndex 5) (mkRange 5 4 8 1)
    DenseMap.set ranges (VRegId.ofIndex 6) (mkRange 6 0 8 1)
    DenseMap.set ranges (VRegId.ofIndex 7) (mkRange 7 2 7 1)

    let gprCfg : RegClassConfig =
        { ClassId = 0
          Regs = [| PhysReg.ofIndex 0; PhysReg.ofIndex 1; PhysReg.ofIndex 2 |]
          OccupancyTiers = [| 3 |]
          OccupancySpillThreshold = 0L }
    let fprCfg : RegClassConfig =
        { ClassId = 1
          Regs = [| PhysReg.ofIndex 10; PhysReg.ofIndex 11; PhysReg.ofIndex 12 |]
          OccupancyTiers = [| 3 |]
          OccupancySpillThreshold = 0L }

    let spillCosts = DenseMap.createForVRegs vCount
    for i = 0 to vCount - 1 do DenseMap.set spillCosts (VRegId.ofIndex i) 10L
    let precolored = DenseMap.createForVRegs vCount
    let rematSpecs = DenseMap.createForVRegs vCount

    let moveHints : MoveHint[] =
        [| { Src = VRegId.ofIndex 0; Dst = VRegId.ofIndex 1; Weight = 100L }
           { Src = VRegId.ofIndex 1; Dst = VRegId.ofIndex 2; Weight = 100L }
           { Src = VRegId.ofIndex 4; Dst = VRegId.ofIndex 5; Weight = 50L } |]
    let regHints : RegHint[] =
        [| { VReg = VRegId.ofIndex 0; Preferred = PhysReg.ofIndex 2; Weight = 80L }
           { VReg = VRegId.ofIndex 4; Preferred = PhysReg.ofIndex 12; Weight = 80L } |]

    let res =
        RegAlloc.colorCoalescing
            vCount ranges [| gprCfg; fprCfg |] spillCosts precolored moveHints regHints rematSpecs

    let noInterf =
        RegAlloc.verifyNoInterference false vCount ranges res.Allocations (DenseMap.createForVRegs vCount)

    let regOf v =
        match DenseMap.tryGet res.Allocations (VRegId.ofIndex v) with
        | ValueSome (Allocation.Reg pr) -> PhysReg.index pr
        | _ -> -1

    let chainCoalesced = regOf 0 = 2 && regOf 1 = 2 && regOf 2 = 2 && regOf 3 <> 2 && regOf 3 >= 0
    let fpCoalesced = regOf 4 = 12 && regOf 5 = 12 && regOf 6 <> 12 && regOf 7 <> 12 && regOf 6 <> regOf 7

    expect "colorCoalescing: zero spills, zero interference, full GPR+FPR move+reg coalescing"
        (noInterf && res.SpillCount = 0 && chainCoalesced && fpCoalesced && res.CoalescedMoves = 5)

// ============================================================================
// 2. Rematerialization Under High Pressure (Zero Spill Slots Consumed!)
// ============================================================================

let private testRematerializationZeroSpills () =
    // 8 simultaneously live VRegs with only 4 physical registers:
    //   v0..v3: hot loop accumulators (high spill cost = 1000, non-remat)
    //   v4..v7: cheap constants / frame addresses (RematConstInt, RematConstFloat, RematFrameAddr)
    let vCount = 8
    let ranges = DenseMap.createForVRegs vCount
    let spillCosts = DenseMap.createForVRegs vCount
    let rematSpecs = DenseMap.createForVRegs vCount
    for i = 0 to 7 do
        DenseMap.set ranges (VRegId.ofIndex i) (mkRange i 0 20 0)
    for i = 0 to 3 do
        DenseMap.set spillCosts (VRegId.ofIndex i) 1000L
    DenseMap.set spillCosts (VRegId.ofIndex 4) 10L
    DenseMap.set spillCosts (VRegId.ofIndex 5) 10L
    DenseMap.set spillCosts (VRegId.ofIndex 6) 10L
    DenseMap.set spillCosts (VRegId.ofIndex 7) 10L
    DenseMap.set rematSpecs (VRegId.ofIndex 4) { Kind = RematKind.RematConstInt; Payload = 42L; Cost = 2L }
    DenseMap.set rematSpecs (VRegId.ofIndex 5) { Kind = RematKind.RematConstInt; Payload = 0x55AA55AAL; Cost = 2L }
    DenseMap.set rematSpecs (VRegId.ofIndex 6) { Kind = RematKind.RematConstFloat; Payload = 0x3FF0000000000000L; Cost = 3L }
    DenseMap.set rematSpecs (VRegId.ofIndex 7) { Kind = RematKind.RematFrameAddr; Payload = -64L; Cost = 2L }

    let cfg : RegClassConfig =
        { ClassId = 0
          Regs = [| PhysReg.ofIndex 0; PhysReg.ofIndex 1; PhysReg.ofIndex 2; PhysReg.ofIndex 3 |]
          OccupancyTiers = [| 4 |]
          OccupancySpillThreshold = 0L }

    let res =
        RegAlloc.colorCoalescing
            vCount ranges [| cfg |] spillCosts (DenseMap.createForVRegs vCount) [||] [||] rematSpecs

    let noInterf =
        RegAlloc.verifyNoInterference false vCount ranges res.Allocations (DenseMap.createForVRegs vCount)
    let allHotInRegs =
        [ 0 .. 3 ] |> List.forall (fun i ->
            match DenseMap.tryGet res.Allocations (VRegId.ofIndex i) with
            | ValueSome (Allocation.Reg _) -> true
            | _ -> false)
    let allCheapRemat =
        [ 4 .. 7 ] |> List.forall (fun i ->
            DenseBitset.contains res.Rematerialized (VRegId.ofIndex i))

    expect "colorCoalescing rematerializes cheap constants/frame-addrs with 0 stack spills and keeps all 4 hot vars in regs"
        (noInterf && res.SpillCount = 0 && allHotInRegs && allCheapRemat)

// ============================================================================
// 3. Loop-Boundary / Call-Boundary Live-Range Splitting Planner
// ============================================================================

let private testLiveRangeSplittingPlan () =
    let vCount = 4
    let ranges = DenseMap.createForVRegs vCount
    // v0: [0, 60) crosses cold calls at 5 and 55 outside hot loop [20, 40] -> split!
    DenseMap.set ranges (VRegId.ofIndex 0) (mkRange 0 0 60 0)
    // v1: [20, 40) strictly inside hot loop, no cold calls -> no split needed
    DenseMap.set ranges (VRegId.ofIndex 1) (mkRange 1 20 40 0)
    // v2: [0, 35) crosses cold call at 5 before hot loop [20, 40] -> split (ColdBefore only)
    DenseMap.set ranges (VRegId.ofIndex 2) (mkRange 2 0 35 0)
    // v3: [0, 18) never enters hot loop -> no split
    DenseMap.set ranges (VRegId.ofIndex 3) (mkRange 3 0 18 0)

    let hotIntervals = [| struct (20, 40) |]
    let coldCalls = [| 5; 55 |]
    let splits = RegAlloc.planLiveRangeSplits vCount ranges hotIntervals coldCalls

    let hasV0 =
        splits |> Array.exists (fun sp ->
            VRegId.index sp.OriginalVReg = 0
            && InstrId.index sp.HotRange.Start = 20 && InstrId.index sp.HotRange.End = 40
            && sp.ColdBefore.IsSome && sp.ColdAfter.IsSome
            && sp.SplitPointBefore = 20 && sp.SplitPointAfter = 40)
    let hasV2 =
        splits |> Array.exists (fun sp ->
            VRegId.index sp.OriginalVReg = 2
            && sp.ColdBefore.IsSome && sp.ColdAfter.IsNone
            && sp.SplitPointBefore = 20)

    // When a call is inside the hot interval itself, no split is emitted for that interval
    let noSplitsWhenCallInHot =
        RegAlloc.planLiveRangeSplits vCount ranges hotIntervals [| 30 |]

    expect "planLiveRangeSplits identifies hot-loop / cold-call splits and skips calls inside hot loops"
        (splits.Length = 2 && hasV0 && hasV2 && noSplitsWhenCallInHot.Length = 0)

// ============================================================================
// 4. PostRaVerify FP Interference & FP Callee-Saved Verification
// ============================================================================

let private testPostRaVerifyFPAndPrologue () =
    let mutable failures = 0
    let v0 = VReg.stated 0 ValueKind.Float
    let v1 = VReg.stated 1 ValueKind.Float
    let v2 = VReg.stated 2 ValueKind.Float

    // 4a. Clean FP allocation passes
    let cleanHomes = Dictionary<VReg, PostRaVerify.AllocatedHome>()
    cleanHomes.[v0] <- PostRaVerify.FRegHome FReg.F2
    cleanHomes.[v1] <- PostRaVerify.FRegHome FReg.F8
    cleanHomes.[v2] <- PostRaVerify.FRegHome FReg.F2 // disjoint from v0
    let cleanLts : PostRaVerify.VRegLifetimeSpec[] =
        [| { VReg = v0; IsRoot = false; Ranges = [| struct (0, 5) |] }
           { VReg = v1; IsRoot = false; Ranges = [| struct (0, 12) |] }
           { VReg = v2; IsRoot = false; Ranges = [| struct (6, 12) |] } |]
    let usedCalleeF = HashSet<FReg>([ FReg.F8 ])
    let calleeFSlots = Dictionary<FReg, int>()
    calleeFSlots.[FReg.F8] <- -16
    let cleanErrs =
        PostRaVerify.verifyRegAllocWithFP
            "fp_clean" false cleanHomes cleanLts
            (HashSet<VReg>()) (HashSet<Reg>()) (HashSet<Reg>()) (Dictionary<Reg, int>())
            (HashSet<FReg>([ FReg.F2 ])) usedCalleeF calleeFSlots
            None Set.empty Set.empty (Set.ofList [ FReg.F8 ]) (Set.ofList [ FReg.F2 ])
    failures <- failures + expect "PostRaVerify.verifyRegAllocWithFP accepts clean FP allocation" cleanErrs.IsEmpty

    // 4b. Overlapping FReg interference caught
    let badLts : PostRaVerify.VRegLifetimeSpec[] =
        [| { VReg = v0; IsRoot = false; Ranges = [| struct (0, 7) |] }
           { VReg = v2; IsRoot = false; Ranges = [| struct (6, 12) |] } |]
    let interfErrs =
        PostRaVerify.verifyRegAllocWithFP
            "fp_interf" false cleanHomes badLts
            (HashSet<VReg>()) (HashSet<Reg>()) (HashSet<Reg>()) (Dictionary<Reg, int>())
            (HashSet<FReg>()) usedCalleeF calleeFSlots
            None Set.empty Set.empty (Set.ofList [ FReg.F8 ]) (Set.ofList [ FReg.F2 ])
    let caughtInterf =
        interfErrs |> List.exists (function PostRaVerify.FRegInterference _ -> true | _ -> false)
    failures <- failures + expect "PostRaVerify.verifyRegAllocWithFP catches overlapping FReg interference" caughtInterf

    // 4c. Untracked callee-saved FReg + missing save slot caught
    let untrackErrs =
        PostRaVerify.verifyRegAllocWithFP
            "fp_untracked" false cleanHomes cleanLts
            (HashSet<VReg>()) (HashSet<Reg>()) (HashSet<Reg>()) (Dictionary<Reg, int>())
            (HashSet<FReg>()) (HashSet<FReg>()) (Dictionary<FReg, int>())
            None Set.empty Set.empty (Set.ofList [ FReg.F8 ]) (Set.ofList [ FReg.F2 ])
    let caughtUntracked =
        untrackErrs |> List.exists (function PostRaVerify.UntrackedCalleeSavedFReg(_, _, FReg.F8) -> true | _ -> false)
    failures <- failures + expect "PostRaVerify.verifyRegAllocWithFP catches untracked callee-saved FReg" caughtUntracked

    // 4d. Call-crossing in unsaved caller-saved FReg caught
    let callCross = HashSet<VReg>([ v0 ])
    let callErrs =
        PostRaVerify.verifyRegAllocWithFP
            "fp_callcross" false cleanHomes cleanLts
            callCross (HashSet<Reg>()) (HashSet<Reg>()) (Dictionary<Reg, int>())
            (HashSet<FReg>()) usedCalleeF calleeFSlots
            None Set.empty Set.empty (Set.ofList [ FReg.F8 ]) (Set.ofList [ FReg.F2 ])
    let caughtCall =
        callErrs |> List.exists (function PostRaVerify.CallCrossingInUnsavedCallerFReg(_, _, FReg.F2) -> true | _ -> false)
    failures <- failures + expect "PostRaVerify.verifyRegAllocWithFP catches call-crossing unsaved caller FReg" caughtCall

    // 4e. X64 Prologue/Epilogue FP callee-save verification (movsd [rbp-16], xmm8 / movsd xmm8, [rbp-16])
    Target.withTarget Target.X64 (fun () ->
        let goodPro = Seq(Instr(Masm.fStore Machine.Double (Mem.at Reg.FP -16) FReg.F8), Nil)
        let goodEpi = Seq(Instr(Masm.fLoad Machine.Double FReg.F8 (Mem.at Reg.FP -16)), Nil)
        let okProEpi =
            PostRaVerify.verifyPrologueEpilogueCalleeSavesWithFP
                "fp_proepi_ok" (Dictionary<Reg, int>()) calleeFSlots goodPro goodEpi
        failures <- failures + expect "PostRaVerify.verifyPrologueEpilogueCalleeSavesWithFP accepts movsd save/restore" okProEpi.IsEmpty

        let badProEpi =
            PostRaVerify.verifyPrologueEpilogueCalleeSavesWithFP
                "fp_proepi_bad" (Dictionary<Reg, int>()) calleeFSlots Nil Nil
        let caughtMissingSave =
            badProEpi |> List.exists (function PostRaVerify.MissingPrologueCalleeFSave(_, FReg.F8, -16) -> true | _ -> false)
        let caughtMissingRest =
            badProEpi |> List.exists (function PostRaVerify.MissingEpilogueCalleeFRestore(_, FReg.F8, -16) -> true | _ -> false)
        failures <- failures + expect "PostRaVerify.verifyPrologueEpilogueCalleeSavesWithFP catches missing FP save/restore"
            (caughtMissingSave && caughtMissingRest))

    failures

// ============================================================================
// 5. Multi-Arch Wave 4 Verification (x86_64 + ARM64 + PPC64-BE + PPC32-BE)
// ============================================================================

let private buildWave4SyntheticLowIR () : Program =
    // Helper 1: 8-arg integer mixer (tests 6 GPR + 2 overflow on x64/PPC, 8 GPR on ARM64)
    let pInt = [| for i in 0 .. 7 -> VReg.stated (10 + i) ValueKind.Int |]
    let t0 = VReg.stated 30 ValueKind.Int
    let t1 = VReg.stated 31 ValueKind.Int
    let t2 = VReg.stated 32 ValueKind.Int
    let t3 = VReg.stated 33 ValueKind.Int
    let t4 = VReg.stated 34 ValueKind.Int
    let t5 = VReg.stated 35 ValueKind.Int
    let t6 = VReg.stated 36 ValueKind.Int
    let intHelperBody =
        LetPrim(t0, LowOp(IAdd W64), [ Vreg pInt.[0]; Vreg pInt.[1] ],
        LetPrim(t1, LowOp(IAdd W64), [ Vreg pInt.[2]; Vreg pInt.[3] ],
        LetPrim(t2, LowOp(IAdd W64), [ Vreg pInt.[4]; Vreg pInt.[5] ],
        LetPrim(t3, LowOp(IAdd W64), [ Vreg pInt.[6]; Vreg pInt.[7] ],
        LetPrim(t4, LowOp(IXor W64), [ Vreg t0; Vreg t1 ],
        LetPrim(t5, LowOp(IAdd W64), [ Vreg t2; Vreg t3 ],
        LetPrim(t6, LowOp(IAdd W64), [ Vreg t4; Vreg t5 ],
        Return (Vreg t6))))))))

    let intHelper : FunDef =
        { Name = "w4_int8"
          Params = pInt |> Array.toList
          ThisParam = false
          EnvParam = false
          DirectCallAbi = true
          Body = intHelperBody }

    // Helper 2: 8-arg FP64 mixer (tests 6 FPR + 2 overflow on SysV/ARM64/PPC, FP direct ops + FP return)
    let pFp = [| for i in 0 .. 7 -> VReg.stated (40 + i) ValueKind.Float |]
    let f0 = VReg.stated 60 ValueKind.Float
    let f1 = VReg.stated 61 ValueKind.Float
    let f2 = VReg.stated 62 ValueKind.Float
    let f3 = VReg.stated 63 ValueKind.Float
    let f4 = VReg.stated 64 ValueKind.Float
    let f5 = VReg.stated 65 ValueKind.Float
    let f6 = VReg.stated 66 ValueKind.Float
    let fpHelperBody =
        LetPrim(f0, LowIntrinsic FloatAdd, [ Vreg pFp.[0]; Vreg pFp.[1] ],
        LetPrim(f1, LowIntrinsic FloatMul, [ Vreg pFp.[2]; Vreg pFp.[3] ],
        LetPrim(f2, LowIntrinsic FloatSub, [ Vreg pFp.[4]; Vreg pFp.[5] ],
        LetPrim(f3, LowIntrinsic FloatAdd, [ Vreg pFp.[6]; Vreg pFp.[7] ],
        LetPrim(f4, LowIntrinsic FloatAdd, [ Vreg f0; Vreg f1 ],
        LetPrim(f5, LowIntrinsic FloatAdd, [ Vreg f2; Vreg f3 ],
        LetPrim(f6, LowIntrinsic FloatAdd, [ Vreg f4; Vreg f5 ],
        Return (Vreg f6))))))))

    let fpHelper : FunDef =
        { Name = "w4_fp8"
          Params = pFp |> Array.toList
          ThisParam = false
          EnvParam = false
          DirectCallAbi = true
          Body = fpHelperBody }

    // Helper 3: High-pressure 16-live-var heap-free function (tests unlocked GPRs across all arches)
    let vBase = VReg.stated 100 ValueKind.Int
    let vars = [| for i in 0 .. 15 -> VReg.stated (101 + i) ValueKind.Int |]
    let sums = [| for i in 0 .. 14 -> VReg.stated (120 + i) ValueKind.Int |]
    // Build full reduction of all 16 live vars so all 16 overlap simultaneously
    let rec buildReduce i prev =
        if i >= 16 then Return (Vreg prev)
        else
            let dst = sums.[i - 1]
            LetPrim(dst, LowOp(IXor W64), [ Vreg prev; Vreg vars.[i] ], buildReduce (i + 1) dst)
    let rec buildDefs i body =
        if i < 0 then body
        else
            let k = int64 (i * 7 + 3)
            buildDefs (i - 1) (LetPrim(vars.[i], LowOp(IAdd W64), [ Vreg vBase; Lit k ], body))
    let highPressureBody =
        buildDefs 15 (LetPrim(sums.[0], LowOp(IAdd W64), [ Vreg vars.[0]; Vreg vars.[1] ], buildReduce 2 sums.[0]))

    let highPressureHelper : FunDef =
        { Name = "w4_hp16"
          Params = [ vBase ]
          ThisParam = false
          EnvParam = false
          DirectCallAbi = true
          Body = highPressureBody }

    // Main: call all three helpers so all are direct-called and live
    let rInt = VReg.stated 200 ValueKind.Int
    let rHp = VReg.stated 201 ValueKind.Int
    let rFp = VReg.stated 202 ValueKind.Float
    let rFpInt = VReg.stated 203 ValueKind.Int
    let rOut = VReg.stated 204 ValueKind.Int
    let oneBits = BitConverter.DoubleToInt64Bits 1.5
    let twoBits = BitConverter.DoubleToInt64Bits 2.25
    let mainBody =
        Call(rInt, "w4_int8", [ for i in 1L .. 8L -> Lit i ],
        Call(rHp, "w4_hp16", [ Vreg rInt ],
        Call(rFp, "w4_fp8", [ Lit oneBits; Lit twoBits; Lit oneBits; Lit twoBits; Lit twoBits; Lit oneBits; Lit oneBits; Lit twoBits ],
        LetPrim(rFpInt, LowIntrinsic FloatToInt, [ Vreg rFp ],
        LetPrim(rOut, LowOp(IAdd W64), [ Vreg rHp; Vreg rFpInt ],
        Return (Vreg rOut))))))

    { Functions = [ intHelper; fpHelper; highPressureHelper ]
      Main = mainBody }

let private testMultiArchPoolsAndCompilation () =
    let mutable failures = 0
    let prog = buildWave4SyntheticLowIR ()
    let savedVerify = LCG.postRaVerifyEnabled
    LCG.postRaVerifyEnabled <- true
    try
        let arches =
            [ Target.X64, "x86_64", 12, 14, 6, true
              Target.Arm64, "ARM64", 22, 14, 8, true
              Target.Ppc64BE, "PPC64-BE", 22, 14, 6, true
              Target.Ppc32BE, "PPC32-BE", 9, 14, 6, false ]
        for (arch, name, expectedMaxGprs, expectedFprs, expectedIntArgs, expectUnlocked) in arches do
            Target.withTarget arch (fun () ->
                let extraCount = (Abi.extraAllocCallerSaved ()).Length + (Abi.extraAllocCalleeSaved ()).Length
                let heapUnlockCount = if Abi.canUnlockHeapRegs () then 3 else 0
                let totalMaxGprs = 9 + extraCount + heapUnlockCount
                let totalFprs = (Abi.allocCallerSavedFP ()).Length + (Abi.allocCalleeSavedFP ()).Length
                let intArgCount = (Abi.internalArgRegs ()).Length
                let fpArgCount = (Abi.internalFArgRegs ()).Length
                failures <- failures + expect
                    (sprintf "Multi-arch ABI pool [%s]: maxGPRs=%d (exp %d), FPRs=%d (exp %d), intArgs=%d, fpArgs=%d"
                        name totalMaxGprs expectedMaxGprs totalFprs expectedFprs intArgCount fpArgCount)
                    (totalMaxGprs = expectedMaxGprs && totalFprs = expectedFprs && intArgCount = expectedIntArgs && fpArgCount >= 4)

                LCG.resetWave4CodegenDiagCounters ()
                let code, _sites, labels =
                    LCG.compileProgramToBytesWithSites (Js.Asm.Backend.current ()) BuiltinRegistry.empty prog false
                let regCalls = LCG.diagWave4RegCallSites
                let fpVRegs = LCG.diagWave4FpRegVRegs
                let fpOps = LCG.diagWave4FpDirectOps
                let unlocked = LCG.diagWave4UnlockedRegVRegs
                let unlockedOk = if expectUnlocked then unlocked > 0L else true
                failures <- failures + expect
                    (sprintf "Multi-arch Wave 4 compile [%s] (PostRaVerify=true): bytes=%d, regCalls=%d, fpRegs=%d, fpOps=%d, unlocked=%d"
                        name code.Length regCalls fpVRegs fpOps unlocked)
                    (code.Length > 0 && labels.ContainsKey "<main>" && regCalls >= 3L && fpVRegs >= 6L && fpOps >= 5L && unlockedOk))
    finally
        LCG.postRaVerifyEnabled <- savedVerify
    failures

let runAll () =
    printfn "=== Wave 4 RegAlloc, FP PostRaVerify & Multi-Arch ABI Tests ==="
    let failures =
        testColorCoalescingMoveAndRegHints ()
        + testRematerializationZeroSpills ()
        + testLiveRangeSplittingPlan ()
        + testPostRaVerifyFPAndPrologue ()
        + testMultiArchPoolsAndCompilation ()
    printfn "=== Wave4RegAllocTests: %s (%d failures) ===" (if failures = 0 then "ALL PASSED" else "FAILED") failures
    failures
