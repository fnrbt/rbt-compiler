module TestNative.PostRaVerifyTests

open System.Collections.Generic
open Js.Asm
open Js.Asm.Machine
open Js.Asm.BackendInterface
open Js.Asm.StructuredAsm
open Js.IR.Types
open Js.IR.LowIR
open Js.IR.JitConvention
open Js.IR.PostRaVerify
open Js.IR.LowCodeGen
module Mc = Js.IR.HeapCodegen.Mc

let private expect (label: string) (cond: bool) : int =
    if cond then
        printfn "  PASS: %s" label
        0
    else
        printfn "  FAIL: %s" label
        1

/// Negative & Positive Regression Test 1: Wave 19B `callRaw` RBX (`Reg.R3`) Clobber-Before-Read Bug!
/// Before commit 095bdaf, `NativeHostPack.callRaw` executed `mov Reg.R3, Reg.SP` BEFORE reading
/// `args`/`code` via `loadAtomTo`, silently corrupting any argument allocated to `Reg.R3` (`RBX`).
let private testWave19bCallRawRbxClobberNegativeAndFixed () =
    let calleeSaved = Set.ofList calleeSavedAllocatableRegs
    let liveInputs = Set.ofList [ Reg.R3; Reg.R6 ] // arg0 in RBX (R3), code ptr in RSI (R6)

    // 1. EXACT Wave 19B BUGGY sequence: clobbers Reg.R3 with SP *before* reading arg0 from Reg.R3!
    let buggyCallRaw =
        seqList [
            Instr(Mc.push [ Reg.R3; Reg.R6 ])
            Instr(Masm.adjustSp -32)
            Instr(Mc.mov Reg.R3 Reg.SP)              // <-- BUG: clobbers R3 (RBX) BEFORE reading arg0!
            Instr(Mc.mov Reg.R1 Reg.R3)              // <-- loadAtomTo arg0 -> R1 reads clobbered R3!
            Instr(Mc.st64 Reg.SP 0 Reg.R1)
            Instr(Mc.mov Reg.R1 Reg.R6)              // loadAtomTo code -> R1
            Instr(Mc.st64 Reg.SP 24 Reg.R1)
            Instr(Mc.ld64 (Abi.arg 0) Reg.R3 0)
            Instr(Mc.ld64 Reg.R0 Reg.R3 24)
            Instr(Masm.callReg Reg.R0)
            Instr(Mc.mov Reg.SP Reg.R3)
            Instr(Masm.adjustSp 32)
            Instr(Mc.mov Reg.R0 (Abi.ret ()))
            Instr(Mc.pop [ Reg.R3; Reg.R6 ])
        ]
    let buggyEffects = flattenX64Effects buggyCallRaw
    let buggyErrs = verifyInlineClobbers "wave19b-buggy-callRaw" liveInputs calleeSaved false buggyEffects
    let caughtR3Clobber =
        buggyErrs |> List.exists (function ClobberedLiveInputBeforeRead(_, Reg.R3, _, _) -> true | _ -> false)

    // 2. FIXED Wave 19B sequence: stages arg0 (from Reg.R3) & code onto stack BEFORE `mov Reg.R3, Reg.SP`!
    let fixedCallRaw =
        seqList [
            Instr(Mc.push [ Reg.R3; Reg.R6 ])
            Instr(Masm.adjustSp -32)
            Instr(Mc.mov Reg.R1 Reg.R3)              // <-- reads arg0 from R3 FIRST!
            Instr(Mc.st64 Reg.SP 0 Reg.R1)
            Instr(Mc.mov Reg.R1 Reg.R6)              // <-- reads code from R6 FIRST!
            Instr(Mc.st64 Reg.SP 24 Reg.R1)
            Instr(Mc.mov Reg.R3 Reg.SP)              // <-- NOW safe to clobber R3 with SP!
            Instr(Mc.ld64 (Abi.arg 0) Reg.R3 0)
            Instr(Mc.ld64 Reg.R0 Reg.R3 24)
            Instr(Masm.callReg Reg.R0)
            Instr(Mc.mov Reg.SP Reg.R3)
            Instr(Masm.adjustSp 32)
            Instr(Mc.mov Reg.R0 (Abi.ret ()))
            Instr(Mc.pop [ Reg.R3; Reg.R6 ])
        ]
    let fixedEffects = flattenX64Effects fixedCallRaw
    let fixedErrs = verifyInlineClobbers "wave19b-fixed-callRaw" liveInputs calleeSaved false fixedEffects

    // 3. Also verify unbalanced push/pop and missing R3 restore are caught!
    let leakedPush =
        seqList [
            Instr(Mc.push [ Reg.R3 ])
            Instr(Mc.mov Reg.R3 Reg.SP)
            // Forgot `pop Reg.R3`!
        ]
    let leakedErrs = verifyInlineClobbers "leaked-r3" Set.empty calleeSaved false (flattenX64Effects leakedPush)
    let caughtUnrestored = leakedErrs |> List.exists (function UnrestoredCalleeSaved(_, Reg.R3) -> true | _ -> false)
    let caughtUnbalanced = leakedErrs |> List.exists (function UnbalancedPushPop _ -> true | _ -> false)

    expect "PostRaVerify: Wave 19B callRaw RBX (Reg.R3) clobber-before-read rejected; fixed sequence & pop-check pass"
        (caughtR3Clobber && fixedErrs.IsEmpty && caughtUnrestored && caughtUnbalanced)

/// Negative & Positive Regression Test 2: Wave 19B `processSwitch` missing callee-saved `R3`/`R13` save!
let private testWave19bProcessSwitchCalleeSavedNegativeAndFixed () =
    let calleeSaved = Set.ofList calleeSavedAllocatableRegs
    let liveInputs = Set.ofList [ Reg.R6; Reg.R7; Reg.R8 ]

    // 1. BUGGY processSwitch: saves only caller-saved R6 + R15, omitting R3 and R13!
    let buggySwitch =
        seqList [
            Instr(Mc.mov Reg.R0 Reg.R6)
            Instr(Mc.mov Reg.R1 Reg.R7)
            Instr(Mc.mov Reg.R2 Reg.R8)
            Instr(Mc.push [ Reg.R6; Reg.R15 ])
            Instr(Mc.st64 Reg.R1 0 Reg.SP)
            Instr(Mc.ld64 Reg.SP Reg.R2 0)
            Instr(Mc.pop [ Reg.R6; Reg.R15 ])
        ]
    let buggyErrs = verifyInlineClobbers "wave19b-buggy-processSwitch" liveInputs calleeSaved true (flattenX64Effects buggySwitch)
    let caughtR3 = buggyErrs |> List.exists (function UnrestoredCalleeSaved(_, Reg.R3) -> true | _ -> false)
    let caughtR13 = buggyErrs |> List.exists (function UnrestoredCalleeSaved(_, Reg.R13) -> true | _ -> false)

    // 2. FIXED processSwitch: saves & restores ALL calleeSavedAllocatableRegs (R3, R13, R15) alongside live caller regs!
    let fixedSwitch =
        seqList [
            Instr(Mc.mov Reg.R0 Reg.R6)
            Instr(Mc.mov Reg.R1 Reg.R7)
            Instr(Mc.mov Reg.R2 Reg.R8)
            Instr(Mc.push [ Reg.R6; Reg.R3; Reg.R13; Reg.R15 ])
            Instr(Mc.st64 Reg.R1 0 Reg.SP)
            Instr(Mc.ld64 Reg.SP Reg.R2 0)
            Instr(Mc.pop [ Reg.R6; Reg.R3; Reg.R13; Reg.R15 ])
        ]
    let fixedErrs = verifyInlineClobbers "wave19b-fixed-processSwitch" liveInputs calleeSaved true (flattenX64Effects fixedSwitch)

    expect "PostRaVerify: Wave 19B processSwitch missing R3/R13 save rejected; fixed save/restore passes"
        (caughtR3 && caughtR13 && fixedErrs.IsEmpty)

/// Negative & Positive Test 3: Live-Range Interference (Physical Reg, Core RegAlloc, Stack Slot, Root/Raw Overlap)
let private testPostRaInterferenceAndSlotOverlap () =
    let v0 = VReg.stated 0 ValueKind.Int
    let v1 = VReg.stated 1 ValueKind.Int
    let vRoot = VReg.stated 2 ValueKind.Ref
    let calleeSaved = Set.ofList calleeSavedAllocatableRegs
    let callerSaved = Set.ofList callerSavedAllocatableRegs

    // Overlapping physical register assignment: v0=[0..5], v1=[3..8] both in Reg.R6
    let badHomes = Dictionary<VReg, AllocatedHome>()
    badHomes.[v0] <- RegHome Reg.R6
    badHomes.[v1] <- RegHome Reg.R6
    let overlapLts =
        [| { VReg = v0; IsRoot = false; Ranges = [| struct (0, 5) |] }
           { VReg = v1; IsRoot = false; Ranges = [| struct (3, 8) |] } |]
    let regErrs =
        verifyRegAlloc "badRegOverlap" false badHomes overlapLts
            (HashSet()) (HashSet()) (HashSet()) (Dictionary()) None calleeSaved callerSaved
    let caughtRegInterf = regErrs |> List.exists (function RegisterInterference(_, 0, 1, Reg.R6) -> true | _ -> false)
    let caughtCoreInterf = regErrs |> List.exists (function CoreRegAllocInterference _ -> true | _ -> false)

    // Overlapping root vs raw stack slot: vRoot=[0..5], v1=[4..9] both in StackHome -16
    let badSlotHomes = Dictionary<VReg, AllocatedHome>()
    badSlotHomes.[vRoot] <- StackHome -16
    badSlotHomes.[v1] <- StackHome -16
    let slotLts =
        [| { VReg = vRoot; IsRoot = true; Ranges = [| struct (0, 5) |] }
           { VReg = v1; IsRoot = false; Ranges = [| struct (4, 9) |] } |]
    let slotErrs =
        verifyRegAlloc "badRootRawOverlap" false badSlotHomes slotLts
            (HashSet()) (HashSet()) (HashSet()) (Dictionary()) None calleeSaved callerSaved
    let caughtRootRaw = slotErrs |> List.exists (function RootNonRootSlotOverlap(_, 2, 1, -16) -> true | _ -> false)

    // Disjoint lifetimes sharing Reg.R6: v0=[0..3], v1=[4..8] -> MUST PASS!
    let disjointLts =
        [| { VReg = v0; IsRoot = false; Ranges = [| struct (0, 3) |] }
           { VReg = v1; IsRoot = false; Ranges = [| struct (4, 8) |] } |]
    let okErrs =
        verifyRegAlloc "disjointOk" false badHomes disjointLts
            (HashSet()) (HashSet()) (HashSet()) (Dictionary()) None calleeSaved callerSaved

    expect "PostRaVerify: catches register interference (incl. Core.RegAlloc), root/raw slot overlap; accepts disjoint reuse"
        (caughtRegInterf && caughtCoreInterf && caughtRootRaw && okErrs.IsEmpty)

/// Negative & Positive Test 4: Callee-Saved Slot Completeness, Collision, Call-Crossing Bank & Epilogue Restore
let private testCalleeSaveSlotsPrologueEpilogueAndCallCrossing () =
    let v0 = VReg.stated 10 ValueKind.Int
    let v1 = VReg.stated 11 ValueKind.Int
    let calleeSaved = Set.ofList calleeSavedAllocatableRegs
    let callerSaved = Set.ofList callerSavedAllocatableRegs

    // Case A: v10 uses callee-saved Reg.R3, not in UsedCalleeSaved, AND v11 crosses call in unsaved Reg.R6!
    let homesA = Dictionary<VReg, AllocatedHome>()
    homesA.[v0] <- RegHome Reg.R3
    homesA.[v1] <- RegHome Reg.R6
    let liveAcross = HashSet<VReg>([ v1 ])
    let errsA =
        verifyRegAlloc "untrackedCalleeAndCaller" false homesA [||]
            liveAcross (HashSet()) (HashSet()) (Dictionary()) None calleeSaved callerSaved
    let caughtUntracked = errsA |> List.exists (function UntrackedCalleeSavedReg(_, 10, Reg.R3) -> true | _ -> false)
    let caughtCallCross = errsA |> List.exists (function CallCrossingInUnsavedCallerReg(_, 11, Reg.R6) -> true | _ -> false)

    // Case B: UsedCalleeSaved has R3 & R13, R13 missing slot, R3 slot collides with v1's stack home -24!
    let homesB = Dictionary<VReg, AllocatedHome>()
    homesB.[v0] <- RegHome Reg.R3
    homesB.[v1] <- StackHome -24
    let usedCS = HashSet<Reg>([ Reg.R3; Reg.R13 ])
    let slotsB = Dictionary<Reg, int>()
    slotsB.[Reg.R3] <- -24
    let errsB =
        verifyRegAlloc "slotMissingAndCollide" false homesB [||]
            (HashSet()) (HashSet()) usedCS slotsB None calleeSaved callerSaved
    let caughtMissingSlot = errsB |> List.exists (function MissingCalleeSaveSlot(_, Reg.R13) -> true | _ -> false)
    let caughtSlotOverlap = errsB |> List.exists (function CalleeSaveSlotOverlap(_, Reg.R3, -24, _) -> true | _ -> false)

    // Case C: Prologue saves R3 to [FP-32], epilogue FORGETS to restore R3 -> rejected!
    let slotsC = Dictionary<Reg, int>()
    slotsC.[Reg.R3] <- -32
    let proC = seqList [ Frame.enter (); Instr(Mc.st64 Reg.FP -32 Reg.R3) ]
    let badEpiC = seqList [ Frame.leave () ]
    let errsBadEpi = verifyPrologueEpilogueCalleeSaves "missingRestore" slotsC proC badEpiC
    let caughtMissingRestore = errsBadEpi |> List.exists (function MissingEpilogueCalleeRestore(_, Reg.R3, -32) -> true | _ -> false)

    // Case D: Matching prologue save + epilogue restore -> passes!
    let goodEpiC = seqList [ Instr(Mc.ld64 Reg.R3 Reg.FP -32); Frame.leave () ]
    let errsGoodEpi = verifyPrologueEpilogueCalleeSaves "goodSaveRestore" slotsC proC goodEpiC

    expect "PostRaVerify: catches untracked callee-saved, call-crossing caller-saved, slot collision & missing epilogue restore"
        (caughtUntracked && caughtCallCross && caughtMissingSlot && caughtSlotOverlap
         && caughtMissingRestore && errsGoodEpi.IsEmpty)

/// Negative Test 5: LowCodeGen.loadAtom / loadAtomTo MUST throw a hard ICE on unallocated VReg!
let private testUnallocatedVRegThrowsHardIce () =
    let ghost = VReg.stated 9999 ValueKind.Int
    let defaultIsStrict = not allowUnallocatedVRegFallback
    let badFunLoadAtom : FunDef =
        { Name = "ice_missing_vreg_return"
          Params = []
          Body = Return (Vreg ghost)
          EnvParam = false
          ThisParam = false
          DirectCallAbi = true }
    let badFunLoadAtomTo : FunDef =
        { Name = "ice_missing_vreg_add"
          Params = []
          Body = LetPrim(VReg.stated 1 ValueKind.Int, LowOp (IAdd W64), [ Lit 1L; Vreg ghost ], Return (Vreg (VReg.stated 1 ValueKind.Int)))
          EnvParam = false
          ThisParam = false
          DirectCallAbi = true }
    let backend = Js.Asm.Backend.current ()
    let builtins = BuiltinRegistry.empty
    let loadAtomThrew =
        try
            ignore (compileFunctionToBytes backend builtins badFunLoadAtom)
            false
        with ex ->
            ex.Message.Contains("ICE [LowCodeGen]") && ex.Message.Contains("used before allocation")
    let loadAtomToThrew =
        try
            ignore (compileFunctionToBytes backend builtins badFunLoadAtomTo)
            false
        with ex ->
            ex.Message.Contains("ICE [LowCodeGen]") && ex.Message.Contains("used before allocation")

    expect "LowCodeGen: unallocated VReg in loadAtom/loadAtomTo throws hard ICE (no silent fallback)"
        (defaultIsStrict && loadAtomThrew && loadAtomToThrew)

let runAll () : int =
    printfn "\n  Post-RA & Calling-Convention / Clobber Verifier Tests"
    testWave19bCallRawRbxClobberNegativeAndFixed ()
    + testWave19bProcessSwitchCalleeSavedNegativeAndFixed ()
    + testPostRaInterferenceAndSlotOverlap ()
    + testCalleeSaveSlotsPrologueEpilogueAndCallCrossing ()
    + testUnallocatedVRegThrowsHardIce ()
