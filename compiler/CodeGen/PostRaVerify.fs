/// Post-Register-Allocation & Calling-Convention / Clobber Verifier.
///
/// Verifies three hard backend invariants on compiled LowIR functions and inline
/// native sequences (raw calls, context switches, runtime stubs):
///   1. Zero live-range interference in allocated physical registers and stack slots
///      (cross-checked via `Rbt.Compiler.Core.RegAlloc.verifyNoInterference`), plus
///      zero GC-root / raw-value slot overlap and sound call-crossing bank assignment.
///   2. Callee-saved register completeness: every allocatable callee-saved register
///      used in a function is tracked in `UsedCalleeSaved`, assigned a non-overlapping
///      FP-relative save slot, stored in the prologue, and restored in the epilogue.
///   3. Inline / raw-call / context-switch clobber soundness: decodes emitted x86-64
///      machine bytes from `StructuredAsm.S` and rejects clobbering any live input
///      register before it is read (the exact Wave 19B `callRaw` `RBX`/`Reg.R3` bug)
///      as well as missing callee-saved push/pop preservation across context switches
///      (the Wave 19B `processSwitch` `R3`/`R13` bug).
module Js.IR.PostRaVerify

open System
open System.Collections.Generic
open Js.Asm.Machine
open Js.IR.Types
open Js.IR.LowIR
open Js.Asm.StructuredAsm
open Rbt.Compiler.Core

[<Struct>]
type AllocatedHome =
    | RegHome of reg: Reg
    | FRegHome of freg: FReg
    | StackHome of offset: int
    | RematHome

type PostRaError =
    | RegisterInterference of funcName: string * vregA: int * vregB: int * reg: Reg
    | FRegInterference of funcName: string * vregA: int * vregB: int * freg: FReg
    | StackSlotInterference of funcName: string * vregA: int * vregB: int * slotOffset: int
    | RootNonRootSlotOverlap of funcName: string * rootVReg: int * rawVReg: int * slotOffset: int
    | UntrackedCalleeSavedReg of funcName: string * vreg: int * reg: Reg
    | UntrackedCalleeSavedFReg of funcName: string * vreg: int * freg: FReg
    | MissingCalleeSaveSlot of funcName: string * reg: Reg
    | MissingCalleeSaveFSlot of funcName: string * freg: FReg
    | CalleeSaveSlotOverlap of funcName: string * reg: Reg * slotOffset: int * conflictDesc: string
    | CalleeSaveFSlotOverlap of funcName: string * freg: FReg * slotOffset: int * conflictDesc: string
    | MissingPrologueCalleeSave of funcName: string * reg: Reg * expectedSlot: int
    | MissingEpilogueCalleeRestore of funcName: string * reg: Reg * expectedSlot: int
    | MissingPrologueCalleeFSave of funcName: string * freg: FReg * expectedSlot: int
    | MissingEpilogueCalleeFRestore of funcName: string * freg: FReg * expectedSlot: int
    | CallCrossingInUnsavedCallerReg of funcName: string * vreg: int * reg: Reg
    | CallCrossingInUnsavedCallerFReg of funcName: string * vreg: int * freg: FReg
    | CoreRegAllocInterference of funcName: string * detail: string
    | ClobberedLiveInputBeforeRead of context: string * reg: Reg * clobberStep: int * readStep: int
    | UnrestoredCalleeSaved of context: string * reg: Reg
    | UnbalancedPushPop of context: string * remainingStack: Reg list

let formatError (err: PostRaError) : string =
    match err with
    | RegisterInterference(fn, a, b, r) ->
        sprintf "RegisterInterference(%s: v%d and v%d overlap in %A)" fn a b r
    | FRegInterference(fn, a, b, fr) ->
        sprintf "FRegInterference(%s: v%d and v%d overlap in %A)" fn a b fr
    | StackSlotInterference(fn, a, b, off) ->
        sprintf "StackSlotInterference(%s: v%d and v%d overlap in [FP%+d])" fn a b off
    | RootNonRootSlotOverlap(fn, rv, raw, off) ->
        sprintf "RootNonRootSlotOverlap(%s: root v%d and raw v%d overlap in [FP%+d])" fn rv raw off
    | UntrackedCalleeSavedReg(fn, v, r) ->
        sprintf "UntrackedCalleeSavedReg(%s: v%d uses callee-saved %A not in UsedCalleeSaved)" fn v r
    | UntrackedCalleeSavedFReg(fn, v, fr) ->
        sprintf "UntrackedCalleeSavedFReg(%s: v%d uses callee-saved %A not in UsedCalleeSavedFRegs)" fn v fr
    | MissingCalleeSaveSlot(fn, r) ->
        sprintf "MissingCalleeSaveSlot(%s: callee-saved %A in UsedCalleeSaved has no save slot)" fn r
    | MissingCalleeSaveFSlot(fn, fr) ->
        sprintf "MissingCalleeSaveFSlot(%s: callee-saved %A in UsedCalleeSavedFRegs has no save slot)" fn fr
    | CalleeSaveSlotOverlap(fn, r, off, desc) ->
        sprintf "CalleeSaveSlotOverlap(%s: callee-saved %A slot [FP%+d] collides with %s)" fn r off desc
    | CalleeSaveFSlotOverlap(fn, fr, off, desc) ->
        sprintf "CalleeSaveFSlotOverlap(%s: callee-saved %A slot [FP%+d] collides with %s)" fn fr off desc
    | MissingPrologueCalleeSave(fn, r, off) ->
        sprintf "MissingPrologueCalleeSave(%s: callee-saved %A not stored to [FP%+d] in prologue)" fn r off
    | MissingEpilogueCalleeRestore(fn, r, off) ->
        sprintf "MissingEpilogueCalleeRestore(%s: callee-saved %A not restored from [FP%+d] in epilogue)" fn r off
    | MissingPrologueCalleeFSave(fn, fr, off) ->
        sprintf "MissingPrologueCalleeFSave(%s: callee-saved %A not stored to [FP%+d] in prologue)" fn fr off
    | MissingEpilogueCalleeFRestore(fn, fr, off) ->
        sprintf "MissingEpilogueCalleeFRestore(%s: callee-saved %A not restored from [FP%+d] in epilogue)" fn fr off
    | CallCrossingInUnsavedCallerReg(fn, v, r) ->
        sprintf "CallCrossingInUnsavedCallerReg(%s: call-crossing v%d assigned to unsaved caller-saved %A)" fn v r
    | CallCrossingInUnsavedCallerFReg(fn, v, fr) ->
        sprintf "CallCrossingInUnsavedCallerFReg(%s: call-crossing v%d assigned to unsaved caller-saved %A)" fn v fr
    | CoreRegAllocInterference(fn, detail) ->
        sprintf "CoreRegAllocInterference(%s: %s)" fn detail
    | ClobberedLiveInputBeforeRead(ctx, r, cs, rs) ->
        sprintf "ClobberedLiveInputBeforeRead(%s: live input %A clobbered at step %d before read at step %d)" ctx r cs rs
    | UnrestoredCalleeSaved(ctx, r) ->
        sprintf "UnrestoredCalleeSaved(%s: callee-saved %A modified/clobbered without save+restore)" ctx r
    | UnbalancedPushPop(ctx, rem) ->
        sprintf "UnbalancedPushPop(%s: unbalanced push/pop stack at exit: %A)" ctx rem

let formatFailure (stage: string) (errors: PostRaError list) : string =
    let lines = errors |> List.truncate 16 |> List.map (fun e -> "  - " + formatError e)
    sprintf "Post-RA/ABI verification failed [%s] (%d error(s)):\n%s" stage errors.Length (String.concat "\n" lines)

// ============================================================================
// 1. Post-RA Live-Range Interference & Callee-Save Slot Verification
// ============================================================================

type VRegLifetimeSpec =
    { VReg: VReg
      IsRoot: bool
      Ranges: struct (int * int)[] }

let private intervalsOverlap (a: struct (int * int)[]) (b: struct (int * int)[]) : bool =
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

[<Struct>]
type private SweepSpan =
    { Start: int
      End: int
      VRegId: int
      IsRoot: bool }

let private sweepSpanComparer =
    Comparison<SweepSpan>(fun a b ->
        let c = compare a.Start b.Start
        if c <> 0 then c
        else
            let c2 = compare a.End b.End
            if c2 <> 0 then c2
            else compare a.VRegId b.VRegId)

/// O(S log S) sort-by-Start sweep-line over all spans assigned to a single physical home
/// (GPR, FPR, or stack slot). Inclusive endpoints: [a0, a1] and [b0, b1] overlap iff
/// a0 <= b1 && b0 <= a1. In the common non-overlapping case this performs only a single
/// sort plus a linear maxEnd scan with zero extra heap allocations; if an overlap is
/// detected, it lazily collects active spans to report every distinct overlapping VReg pair.
let private sweepHomeOverlaps
    (items: ResizeArray<VRegLifetimeSpec>)
    (onDistinctOverlap: int -> bool -> int -> bool -> unit)
    (onAnySpanOverlap: unit -> unit) : unit =
    let mutable totalSpans = 0
    for i = 0 to items.Count - 1 do
        let rs = items.[i].Ranges
        for r = 0 to rs.Length - 1 do
            let struct (s, e) = rs.[r]
            if s <= e then totalSpans <- totalSpans + 1
    if totalSpans > 1 then
        let spans = Array.zeroCreate<SweepSpan> totalSpans
        let mutable idx = 0
        for i = 0 to items.Count - 1 do
            let lt = items.[i]
            let rs = lt.Ranges
            for r = 0 to rs.Length - 1 do
                let struct (s, e) = rs.[r]
                if s <= e then
                    spans.[idx] <- { Start = s; End = e; VRegId = lt.VReg.Id; IsRoot = lt.IsRoot }
                    idx <- idx + 1
        Array.Sort(spans, sweepSpanComparer)
        let mutable maxEnd = spans.[0].End
        let mutable reported = Unchecked.defaultof<HashSet<struct (int * int)>>
        let mutable active = Unchecked.defaultof<ResizeArray<SweepSpan>>
        for i = 1 to spans.Length - 1 do
            let cur = spans.[i]
            if cur.Start <= maxEnd then
                onAnySpanOverlap ()
                if isNull reported then
                    reported <- HashSet<struct (int * int)>()
                if isNull active then
                    active <- ResizeArray<SweepSpan>()
                    for j = 0 to i - 1 do
                        if spans.[j].End >= cur.Start then
                            active.Add spans.[j]
                let mutable w = 0
                for j = 0 to active.Count - 1 do
                    let prev = active.[j]
                    if prev.End >= cur.Start then
                        if prev.VRegId <> cur.VRegId then
                            let a, aRoot, b, bRoot =
                                if prev.VRegId < cur.VRegId then prev.VRegId, prev.IsRoot, cur.VRegId, cur.IsRoot
                                else cur.VRegId, cur.IsRoot, prev.VRegId, prev.IsRoot
                            if reported.Add(struct (a, b)) then
                                onDistinctOverlap a aRoot b bRoot
                        active.[w] <- prev
                        w <- w + 1
                if w < active.Count then
                    active.RemoveRange(w, active.Count - w)
                active.Add cur
            elif not (isNull active) then
                active.Clear()
            if cur.End > maxEnd then
                maxEnd <- cur.End

/// Verify post-RA home assignment invariants across both GPR (`RegClass = 0`) and
/// FP (`RegClass = 1`) register files, plus stack slots and callee-saved preservation.
let verifyRegAllocWithFP
    (funcName: string)
    (isMainEntry: bool)
    (vregHomes: IReadOnlyDictionary<VReg, AllocatedHome>)
    (lifetimes: VRegLifetimeSpec[])
    (vregsLiveAcrossCalls: HashSet<VReg>)
    (allocatedCallerSaved: HashSet<Reg>)
    (usedCalleeSaved: HashSet<Reg>)
    (calleeSaveSlots: IReadOnlyDictionary<Reg, int>)
    (allocatedCallerSavedFP: HashSet<FReg>)
    (usedCalleeSavedFP: HashSet<FReg>)
    (calleeSaveFSlots: IReadOnlyDictionary<FReg, int>)
    (exnChainSlot: int option)
    (calleeSavedRegs: Set<Reg>)
    (callerSavedRegs: Set<Reg>)
    (calleeSavedFRegs: Set<FReg>)
    (callerSavedFRegs: Set<FReg>) : PostRaError list =

    let errs = ResizeArray<PostRaError>()

    // 1. Group lifetimes by assigned home (RegHome / FRegHome / StackHome) and verify zero overlap
    //    via O(S log S) sort-by-Start sweep-line per physical register / FPR / stack slot.
    let byReg = Dictionary<Reg, ResizeArray<VRegLifetimeSpec>>()
    let byFReg = Dictionary<FReg, ResizeArray<VRegLifetimeSpec>>()
    let bySlot = Dictionary<int, ResizeArray<VRegLifetimeSpec>>()

    for lt in lifetimes do
        match vregHomes.TryGetValue lt.VReg with
        | true, RegHome reg ->
            let bucket =
                match byReg.TryGetValue reg with
                | true, b -> b
                | false, _ ->
                    let b = ResizeArray<VRegLifetimeSpec>()
                    byReg.[reg] <- b
                    b
            bucket.Add lt
        | true, FRegHome freg ->
            let bucket =
                match byFReg.TryGetValue freg with
                | true, b -> b
                | false, _ ->
                    let b = ResizeArray<VRegLifetimeSpec>()
                    byFReg.[freg] <- b
                    b
            bucket.Add lt
        | true, StackHome off ->
            let bucket =
                match bySlot.TryGetValue off with
                | true, b -> b
                | false, _ ->
                    let b = ResizeArray<VRegLifetimeSpec>()
                    bySlot.[off] <- b
                    b
            bucket.Add lt
        | true, RematHome
        | false, _ -> ()

    let mutable regOverlapDetected = false

    for KeyValue(reg, items) in byReg do
        sweepHomeOverlaps items
            (fun a _ b _ -> errs.Add(RegisterInterference(funcName, a, b, reg)))
            (fun () -> regOverlapDetected <- true)

    for KeyValue(freg, items) in byFReg do
        sweepHomeOverlaps items
            (fun a _ b _ -> errs.Add(FRegInterference(funcName, a, b, freg)))
            (fun () -> regOverlapDetected <- true)

    for KeyValue(off, items) in bySlot do
        sweepHomeOverlaps items
            (fun a aRoot b bRoot ->
                if aRoot <> bRoot then
                    let rootV, rawV = if aRoot then a, b else b, a
                    errs.Add(RootNonRootSlotOverlap(funcName, rootV, rawV, off))
                else
                    errs.Add(StackSlotInterference(funcName, a, b, off)))
            (fun () -> ())

    if regOverlapDetected then
        errs.Add(CoreRegAllocInterference(funcName, "GPR/FP register span overlap detected by sweep-line verifier"))

    // 2. Callee-saved tracking & call-crossing caller-saved tracking across all assigned homes
    let usedVRegSlots = Dictionary<int, int>()
    for KeyValue(vr, home) in vregHomes do
        match home with
        | RegHome reg ->
            if not isMainEntry && Set.contains reg calleeSavedRegs && not (usedCalleeSaved.Contains reg) then
                errs.Add(UntrackedCalleeSavedReg(funcName, vr.Id, reg))
            if vregsLiveAcrossCalls.Contains vr && Set.contains reg callerSavedRegs && not (allocatedCallerSaved.Contains reg) then
                errs.Add(CallCrossingInUnsavedCallerReg(funcName, vr.Id, reg))
        | FRegHome freg ->
            if Set.contains freg calleeSavedFRegs && not (usedCalleeSavedFP.Contains freg) then
                errs.Add(UntrackedCalleeSavedFReg(funcName, vr.Id, freg))
            if vregsLiveAcrossCalls.Contains vr && Set.contains freg callerSavedFRegs && not (allocatedCallerSavedFP.Contains freg) then
                errs.Add(CallCrossingInUnsavedCallerFReg(funcName, vr.Id, freg))
        | StackHome off ->
            if not (usedVRegSlots.ContainsKey off) then
                usedVRegSlots.[off] <- vr.Id
        | RematHome -> ()

    // 3. Callee-save slot completeness and disjointness from VReg slots, ExnChainSlot, and each other
    let seenCalleeSlots = Dictionary<int, string>()
    if calleeSaveSlots.Count > 0 || usedCalleeSaved.Count > 0 then
        for reg in usedCalleeSaved do
            match calleeSaveSlots.TryGetValue reg with
            | false, _ ->
                errs.Add(MissingCalleeSaveSlot(funcName, reg))
            | true, slot ->
                if slot >= 0 || (slot % 8 <> 0) then
                    errs.Add(CalleeSaveSlotOverlap(funcName, reg, slot, "invalid FP-relative slot alignment/sign"))
                match exnChainSlot with
                | Some exnOff when exnOff = slot ->
                    errs.Add(CalleeSaveSlotOverlap(funcName, reg, slot, "ExnChainSlot"))
                | _ -> ()
                match usedVRegSlots.TryGetValue slot with
                | true, vId ->
                    errs.Add(CalleeSaveSlotOverlap(funcName, reg, slot, sprintf "VReg v%d stack home" vId))
                | false, _ -> ()
                match seenCalleeSlots.TryGetValue slot with
                | true, otherDesc ->
                    errs.Add(CalleeSaveSlotOverlap(funcName, reg, slot, otherDesc))
                | false, _ ->
                    seenCalleeSlots.[slot] <- sprintf "callee-saved %A" reg

    if calleeSaveFSlots.Count > 0 || usedCalleeSavedFP.Count > 0 then
        for freg in usedCalleeSavedFP do
            match calleeSaveFSlots.TryGetValue freg with
            | false, _ ->
                errs.Add(MissingCalleeSaveFSlot(funcName, freg))
            | true, slot ->
                if slot >= 0 || (slot % 8 <> 0) then
                    errs.Add(CalleeSaveFSlotOverlap(funcName, freg, slot, "invalid FP-relative slot alignment/sign"))
                match exnChainSlot with
                | Some exnOff when exnOff = slot ->
                    errs.Add(CalleeSaveFSlotOverlap(funcName, freg, slot, "ExnChainSlot"))
                | _ -> ()
                match usedVRegSlots.TryGetValue slot with
                | true, vId ->
                    errs.Add(CalleeSaveFSlotOverlap(funcName, freg, slot, sprintf "VReg v%d stack home" vId))
                | false, _ -> ()
                match seenCalleeSlots.TryGetValue slot with
                | true, otherDesc ->
                    errs.Add(CalleeSaveFSlotOverlap(funcName, freg, slot, otherDesc))
                | false, _ ->
                    seenCalleeSlots.[slot] <- sprintf "callee-saved %A" freg

    errs |> Seq.toList

/// Backwards-compatible GPR-only wrapper around `verifyRegAllocWithFP`.
let verifyRegAlloc
    (funcName: string)
    (isMainEntry: bool)
    (vregHomes: IReadOnlyDictionary<VReg, AllocatedHome>)
    (lifetimes: VRegLifetimeSpec[])
    (vregsLiveAcrossCalls: HashSet<VReg>)
    (allocatedCallerSaved: HashSet<Reg>)
    (usedCalleeSaved: HashSet<Reg>)
    (calleeSaveSlots: IReadOnlyDictionary<Reg, int>)
    (exnChainSlot: int option)
    (calleeSavedRegs: Set<Reg>)
    (callerSavedRegs: Set<Reg>) : PostRaError list =
    verifyRegAllocWithFP
        funcName isMainEntry vregHomes lifetimes
        vregsLiveAcrossCalls allocatedCallerSaved usedCalleeSaved calleeSaveSlots
        (HashSet<FReg>()) (HashSet<FReg>()) (Dictionary<FReg, int>())
        exnChainSlot calleeSavedRegs callerSavedRegs Set.empty Set.empty

/// Verify planned live-range interference (GPR + FP + stack slots) before callee-save slots are finalized.
let verifyPlannedInterference
    (funcName: string)
    (vregHomes: IReadOnlyDictionary<VReg, AllocatedHome>)
    (lifetimes: VRegLifetimeSpec[]) : PostRaError list =
    verifyRegAllocWithFP
        funcName true vregHomes lifetimes
        (HashSet<VReg>()) (HashSet<Reg>()) (HashSet<Reg>())
        (Dictionary<Reg, int>())
        (HashSet<FReg>()) (HashSet<FReg>()) (Dictionary<FReg, int>())
        None Set.empty Set.empty Set.empty Set.empty

// ============================================================================
// 2. Machine-Level X86-64 Effect Decoder & Clobber / Callee-Save Verifier
// ============================================================================

type RegEffect =
    { Step: int
      Reads: Reg list
      Writes: Reg list
      Pushes: Reg list
      Pops: Reg list
      FpSlotSaves: (Reg * int) list
      FpSlotRestores: (Reg * int) list
      FpFRegSlotSaves: (FReg * int) list
      FpFRegSlotRestores: (FReg * int) list
      IsCall: bool
      IsContextSwitch: bool
      Note: string }

let private regOfInt (n: int) : Reg = enum<Reg> (n &&& 15)
let private fregOfInt (n: int) : FReg = enum<FReg> (n &&& 15)

let private readI32LE (b: byte[]) (pos: int) : int =
    int b.[pos]
    ||| (int b.[pos + 1] <<< 8)
    ||| (int b.[pos + 2] <<< 16)
    ||| (int b.[pos + 3] <<< 24)

/// Decode ModRM (+ optional SIB + disp) starting at `pos` inside `bytes`.
/// Returns `(nextPos, modBits, regField, rmReg, memReads, fpDispOpt)`.
let private decodeModRm (bytes: byte[]) (pos: int) (rexR: int) (rexX: int) (rexB: int) =
    let modrm = int bytes.[pos]
    let md = (modrm >>> 6) &&& 3
    let reg = ((modrm >>> 3) &&& 7) ||| (rexR <<< 3)
    let rm3 = modrm &&& 7
    let mutable nextPos = pos + 1
    if md = 3 then
        let rm = rm3 ||| (rexB <<< 3)
        nextPos, md, reg, rm, [], None
    else
        let mutable baseReg = rm3 ||| (rexB <<< 3)
        let mutable idxReg = -1
        if rm3 = 4 then
            // SIB byte
            let sib = int bytes.[nextPos]
            nextPos <- nextPos + 1
            let idx3 = (sib >>> 3) &&& 7
            let b3 = sib &&& 7
            baseReg <- b3 ||| (rexB <<< 3)
            let fullIdx = idx3 ||| (rexX <<< 3)
            if fullIdx <> 4 then idxReg <- fullIdx
        let mutable disp = 0
        let mutable isRipRel = false
        if md = 0 && (baseReg &&& 7) = 5 then
            // RIP-relative (or disp32 when SIB base=5)
            disp <- readI32LE bytes nextPos
            nextPos <- nextPos + 4
            if rm3 <> 4 then isRipRel <- true
        elif md = 1 then
            disp <- int (sbyte bytes.[nextPos])
            nextPos <- nextPos + 1
        elif md = 2 then
            disp <- readI32LE bytes nextPos
            nextPos <- nextPos + 4
        let memReads =
            [ if not isRipRel then yield regOfInt baseReg
              if idxReg >= 0 then yield regOfInt idxReg ]
        let fpDisp =
            if not isRipRel && baseReg = int Reg.FP && idxReg < 0 then Some disp
            else None
        nextPos, md, reg, -1, memReads, fpDisp

/// Decode a raw x86-64 machine byte buffer emitted by `X64Masm`/`Mc` into
/// per-instruction register read/write/push/pop/FP-slot/call effects.
let decodeX64Bytes (startStep: int) (bytes: byte[]) : RegEffect list =
    let out = ResizeArray<RegEffect>()
    let mutable pos = 0
    let mutable step = startStep
    let len = bytes.Length

    let emit reads writes pushes pops fpSaves fpRestores isCall note =
        out.Add
            { Step = step
              Reads = reads
              Writes = writes
              Pushes = pushes
              Pops = pops
              FpSlotSaves = fpSaves
              FpSlotRestores = fpRestores
              FpFRegSlotSaves = []
              FpFRegSlotRestores = []
              IsCall = isCall
              IsContextSwitch = false
              Note = note }
        step <- step + 1

    let emitSse reads fpFSaves fpFRestores note =
        out.Add
            { Step = step
              Reads = reads
              Writes = []
              Pushes = []
              Pops = []
              FpSlotSaves = []
              FpSlotRestores = []
              FpFRegSlotSaves = fpFSaves
              FpFRegSlotRestores = fpFRestores
              IsCall = false
              IsContextSwitch = false
              Note = note }
        step <- step + 1

    while pos < len do
        let instrStart = pos
        // Skip legacy prefixes (66, F2, F3, F0)
        let mutable has66 = false
        let mutable hasF2F3 = false
        let mutable scanningPfx = true
        while scanningPfx && pos < len do
            match bytes.[pos] with
            | 0x66uy -> has66 <- true; pos <- pos + 1
            | 0xF2uy | 0xF3uy -> hasF2F3 <- true; pos <- pos + 1
            | 0xF0uy -> pos <- pos + 1
            | _ -> scanningPfx <- false

        if pos >= len then
            pos <- len
        else
            // Optional REX prefix (0x40..0x4F)
            let mutable rexW = 0
            let mutable rexR = 0
            let mutable rexX = 0
            let mutable rexB = 0
            if bytes.[pos] >= 0x40uy && bytes.[pos] <= 0x4Fuy then
                let rx = int bytes.[pos]
                rexW <- (rx >>> 3) &&& 1
                rexR <- (rx >>> 2) &&& 1
                rexX <- (rx >>> 1) &&& 1
                rexB <- rx &&& 1
                pos <- pos + 1

            if pos >= len then
                pos <- len
            else
                let op = bytes.[pos]
                pos <- pos + 1
                match op with
                // PUSH r64 (50..57)
                | b when b >= 0x50uy && b <= 0x57uy ->
                    let r = regOfInt ((int b - 0x50) ||| (rexB <<< 3))
                    emit [] [] [ r ] [] [] [] false "push"
                // POP r64 (58..5F)
                | b when b >= 0x58uy && b <= 0x5Fuy ->
                    let r = regOfInt ((int b - 0x58) ||| (rexB <<< 3))
                    emit [] [] [] [ r ] [] [] false "pop"
                // MOV r/m, r (89) or MOV r/m8, r8 (88)
                | 0x89uy | 0x88uy when pos < len ->
                    let nextPos, md, reg, rm, memReads, fpDisp = decodeModRm bytes pos rexR rexX rexB
                    pos <- nextPos
                    let srcR = regOfInt reg
                    if md = 3 then
                        let dstR = regOfInt rm
                        emit [ srcR ] [ dstR ] [] [] [] [] false "mov r,r"
                    else
                        let fpSaves =
                            match fpDisp with
                            | Some d when op = 0x89uy && rexW = 1 -> [ srcR, d ]
                            | _ -> []
                        emit (srcR :: memReads) [] [] [] fpSaves [] false "mov [mem],r"
                // MOV r, r/m (8B) or MOV r8, r/m8 (8A)
                | 0x8Buy | 0x8Auy when pos < len ->
                    let nextPos, md, reg, rm, memReads, fpDisp = decodeModRm bytes pos rexR rexX rexB
                    pos <- nextPos
                    let dstR = regOfInt reg
                    if md = 3 then
                        let srcR = regOfInt rm
                        emit [ srcR ] [ dstR ] [] [] [] [] false "mov r,r"
                    else
                        let fpRestores =
                            match fpDisp with
                            | Some d when op = 0x8Buy && rexW = 1 -> [ dstR, d ]
                            | _ -> []
                        emit memReads [ dstR ] [] [] [] fpRestores false "mov r,[mem]"
                // LEA r, [mem] (8D)
                | 0x8Duy when pos < len ->
                    let nextPos, _md, reg, _rm, memReads, _ = decodeModRm bytes pos rexR rexX rexB
                    pos <- nextPos
                    emit memReads [ regOfInt reg ] [] [] [] [] false "lea"
                // XOR r/m, r (31) / XOR r, r/m (33)
                | 0x31uy | 0x33uy when pos < len ->
                    let nextPos, md, reg, rm, memReads, _ = decodeModRm bytes pos rexR rexX rexB
                    pos <- nextPos
                    if md = 3 then
                        let r1 = regOfInt reg
                        let r2 = regOfInt rm
                        if r1 = r2 then
                            emit [] [ r2 ] [] [] [] [] false "xor zero"
                        else
                            let dst = if op = 0x31uy then r2 else r1
                            emit [ r1; r2 ] [ dst ] [] [] [] [] false "xor"
                    else
                        let r = regOfInt reg
                        if op = 0x31uy then emit (r :: memReads) [] [] [] [] [] false "xor [m],r"
                        else emit (r :: memReads) [ r ] [] [] [] [] false "xor r,[m]"
                // ALU r/m, imm8 (83) or ALU r/m, imm32 (81)
                | 0x83uy | 0x81uy when pos < len ->
                    let nextPos, md, reg, rm, memReads, _ = decodeModRm bytes pos rexR rexX rexB
                    let immBytes = if op = 0x83uy then 1 elif has66 && rexW = 0 then 2 else 4
                    pos <- min len (nextPos + immBytes)
                    let subOp = reg &&& 7
                    if md = 3 then
                        let r = regOfInt rm
                        if subOp = 7 then emit [ r ] [] [] [] [] [] false "cmp imm"
                        else emit [ r ] [ r ] [] [] [] [] false "alu imm"
                    else
                        emit memReads [] [] [] [] [] false "alu [m],imm"
                // ALU r/m, r (01=add, 09=or, 21=and, 29=sub, 39=cmp) / r, r/m (03, 0B, 23, 2B, 3B)
                | 0x01uy | 0x09uy | 0x21uy | 0x29uy | 0x39uy | 0x03uy | 0x0Buy | 0x23uy | 0x2Buy | 0x3Buy when pos < len ->
                    let nextPos, md, reg, rm, memReads, _ = decodeModRm bytes pos rexR rexX rexB
                    pos <- nextPos
                    let isCmp = (op = 0x39uy || op = 0x3Buy)
                    let toMem = (op &&& 2uy) = 0uy
                    let r = regOfInt reg
                    if md = 3 then
                        let dst = if toMem then regOfInt rm else r
                        let writes = if isCmp then [] else [ dst ]
                        emit [ r; regOfInt rm ] writes [] [] [] [] false "alu"
                    else
                        let writes = if isCmp || toMem then [] else [ r ]
                        emit (r :: memReads) writes [] [] [] [] false "alu mem"
                // MOV r, imm32 / imm64 (B8..BF)
                | b when b >= 0xB8uy && b <= 0xBFuy ->
                    let r = regOfInt ((int b - 0xB8) ||| (rexB <<< 3))
                    let immBytes = if rexW = 1 then 8 elif has66 then 2 else 4
                    pos <- min len (pos + immBytes)
                    emit [] [ r ] [] [] [] [] false "mov imm"
                // MOV r/m, imm32 (C7 /0)
                | 0xC7uy when pos < len ->
                    let nextPos, md, _reg, rm, memReads, _ = decodeModRm bytes pos rexR rexX rexB
                    pos <- min len (nextPos + 4)
                    if md = 3 then emit [] [ regOfInt rm ] [] [] [] [] false "mov r,imm32"
                    else emit memReads [] [] [] [] [] false "mov [m],imm32"
                // Group 5 (FF): /2 = CALL r/m64, /4 = JMP r/m64, /6 = PUSH r/m64
                | 0xFFuy when pos < len ->
                    let nextPos, md, reg, rm, memReads, _ = decodeModRm bytes pos rexR rexX rexB
                    pos <- nextPos
                    let subOp = reg &&& 7
                    let reads = if md = 3 then [ regOfInt rm ] else memReads
                    if subOp = 2 then emit reads [] [] [] [] [] true "call r/m"
                    else emit reads [] [] [] [] [] false "ff-group"
                // CALL rel32 (E8)
                | 0xE8uy ->
                    pos <- min len (pos + 4)
                    emit [] [] [] [] [] [] true "call rel32"
                // RET (C3) / NOP (90) / LEAVE (C9)
                | 0xC3uy -> emit [] [] [] [] [] [] false "ret"
                | 0x90uy -> emit [] [] [] [] [] [] false "nop"
                | 0xC9uy -> emit [ Reg.FP ] [ Reg.SP; Reg.FP ] [] [] [] [] false "leave"
                // JMP rel8 (EB) / Jcc rel8 (70..7F)
                | 0xEBuy -> pos <- min len (pos + 1)
                | b when b >= 0x70uy && b <= 0x7Fuy -> pos <- min len (pos + 1)
                // JMP rel32 (E9)
                | 0xE9uy -> pos <- min len (pos + 4)
                // Two-byte opcode escape (0F ...)
                | 0x0Fuy when pos < len ->
                    let op2 = bytes.[pos]
                    pos <- pos + 1
                    if op2 >= 0x80uy && op2 <= 0x8Fuy then
                        pos <- min len (pos + 4) // Jcc rel32
                    elif op2 = 0x1Fuy && pos < len then
                        let nextPos, _, _, _, _, _ = decodeModRm bytes pos rexR rexX rexB
                        pos <- nextPos // multi-byte NOP
                    elif hasF2F3 || has66 then
                        // SSE/XMM op with ModRM (including movsd [rbp+disp], xmmN = F2 [REX] 0F 11
                        // and movsd xmmN, [rbp+disp] = F2 [REX] 0F 10)
                        if pos < len then
                            let nextPos, md, reg, _rm, memReads, fpDisp = decodeModRm bytes pos rexR rexX rexB
                            pos <- nextPos
                            let fSaves =
                                match fpDisp with
                                | Some d when md <> 3 && op2 = 0x11uy -> [ fregOfInt reg, d ]
                                | _ -> []
                            let fRestores =
                                match fpDisp with
                                | Some d when md <> 3 && op2 = 0x10uy -> [ fregOfInt reg, d ]
                                | _ -> []
                            if not memReads.IsEmpty || not fSaves.IsEmpty || not fRestores.IsEmpty then
                                emitSse memReads fSaves fRestores "sse"
                    else
                        // General 0F op with ModRM (movzx/movsx/cmov/imul)
                        if pos < len then
                            let nextPos, md, reg, rm, memReads, _ = decodeModRm bytes pos rexR rexX rexB
                            pos <- nextPos
                            let reads = if md = 3 then [ regOfInt rm ] else memReads
                            emit reads [ regOfInt reg ] [] [] [] [] false "0f-op"
                | _ ->
                    // Unknown / unhandled opcode: stop decoding remaining bytes conservatively
                    // (ensure forward progress past instrStart)
                    ignore instrStart
                    pos <- len
    out |> Seq.toList

/// Flatten a `StructuredAsm.S` tree (for straight-line sequences such as prologues,
/// epilogues, `callRaw`, and `processSwitch`) into decoded `RegEffect`s on X64.
let flattenX64Effects (stmt: S) : RegEffect list =
    let out = ResizeArray<RegEffect>()
    let mutable step = 0
    let rec walk (s: S) =
        match s with
        | Nil | Goto _ | Br _ | JumpTable _ | Ret | SafepointMark _ -> ()
        | Seq(a, b) -> walk a; walk b
        | LabelBlock items ->
            for _, body in items do walk body
        | Instr bytes ->
            for eff in decodeX64Bytes step bytes do
                out.Add eff
                step <- eff.Step + 1
        | SpillLoad(reg, off) ->
            out.Add
                { Step = step; Reads = [ Reg.FP ]; Writes = [ reg ]; Pushes = []; Pops = []
                  FpSlotSaves = []; FpSlotRestores = [ reg, off ]; FpFRegSlotSaves = []; FpFRegSlotRestores = []
                  IsCall = false; IsContextSwitch = false; Note = "SpillLoad" }
            step <- step + 1
        | SpillStore(off, reg) ->
            out.Add
                { Step = step; Reads = [ reg; Reg.FP ]; Writes = []; Pushes = []; Pops = []
                  FpSlotSaves = [ reg, off ]; FpSlotRestores = []; FpFRegSlotSaves = []; FpFRegSlotRestores = []
                  IsCall = false; IsContextSwitch = false; Note = "SpillStore" }
            step <- step + 1
        | CallSym _ | CallLabel _ | CallLeaf _ | CallAddr _ | CallRelative _ | CallExternalSym _ ->
            out.Add
                { Step = step; Reads = []; Writes = []; Pushes = []; Pops = []
                  FpSlotSaves = []; FpSlotRestores = []; FpFRegSlotSaves = []; FpFRegSlotRestores = []
                  IsCall = true; IsContextSwitch = false; Note = "Call" }
            step <- step + 1
        | MovAddrSlot(reg, _) | LeaLabel(reg, _) | LeaExternalSym(reg, _) | MovSymAddr(reg, _) ->
            out.Add
                { Step = step; Reads = []; Writes = [ reg ]; Pushes = []; Pops = []
                  FpSlotSaves = []; FpSlotRestores = []; FpFRegSlotSaves = []; FpFRegSlotRestores = []
                  IsCall = false; IsContextSwitch = false; Note = "AddrWrite" }
            step <- step + 1
    walk stmt
    out |> Seq.toList

/// Verify that a compiled function's prologue saves every GPR in `calleeSaveSlots` and every
/// FP register in `calleeSaveFSlots` to its designated `[FP + slot]` and its epilogue restores
/// every one before `Frame.leave()`.
let verifyPrologueEpilogueCalleeSavesWithFP
    (funcName: string)
    (calleeSaveSlots: IReadOnlyDictionary<Reg, int>)
    (calleeSaveFSlots: IReadOnlyDictionary<FReg, int>)
    (prologue: S)
    (epilogue: S) : PostRaError list =
    if calleeSaveSlots.Count = 0 && calleeSaveFSlots.Count = 0 then []
    else
        let proEffects = flattenX64Effects prologue
        let epiEffects = flattenX64Effects epilogue
        let saved = HashSet<Reg * int>()
        let restored = HashSet<Reg * int>()
        let savedF = HashSet<FReg * int>()
        let restoredF = HashSet<FReg * int>()
        for eff in proEffects do
            for pair in eff.FpSlotSaves do saved.Add pair |> ignore
            for pair in eff.FpFRegSlotSaves do savedF.Add pair |> ignore
        for eff in epiEffects do
            for pair in eff.FpSlotRestores do restored.Add pair |> ignore
            for pair in eff.FpFRegSlotRestores do restoredF.Add pair |> ignore
        let errs = ResizeArray<PostRaError>()
        for KeyValue(reg, slot) in calleeSaveSlots do
            if not (saved.Contains(reg, slot)) then
                errs.Add(MissingPrologueCalleeSave(funcName, reg, slot))
            if not (restored.Contains(reg, slot)) then
                errs.Add(MissingEpilogueCalleeRestore(funcName, reg, slot))
        for KeyValue(freg, slot) in calleeSaveFSlots do
            if not (savedF.Contains(freg, slot)) then
                errs.Add(MissingPrologueCalleeFSave(funcName, freg, slot))
            if not (restoredF.Contains(freg, slot)) then
                errs.Add(MissingEpilogueCalleeFRestore(funcName, freg, slot))
        errs |> Seq.toList

/// Backwards-compatible GPR-only wrapper around `verifyPrologueEpilogueCalleeSavesWithFP`.
let verifyPrologueEpilogueCalleeSaves
    (funcName: string)
    (calleeSaveSlots: IReadOnlyDictionary<Reg, int>)
    (prologue: S)
    (epilogue: S) : PostRaError list =
    verifyPrologueEpilogueCalleeSavesWithFP funcName calleeSaveSlots (Dictionary<FReg, int>()) prologue epilogue

/// Verify register-clobber and callee-saved preservation invariants on an inline native
/// sequence (such as `NativeHostPack.callRaw`, `NativeHostPack.processSwitch`, or a raw stub):
///   1. No register in `liveInputRegs` may be clobbered before its live input value is read
///      (directly catches Wave 19B's `mov Reg.R3, Reg.SP` clobbering an argument in `RBX`!).
///   2. Every register in `calleeSavedToPreserve` that is written (or clobbered by a context
///      switch) must be saved on the stack prior to modification and restored via matching `pop`
///      before exit (directly catches Wave 19B's `processSwitch` missing `R3`/`R13` save!).
///   3. Push/pop stack must be balanced on exit.
let verifyInlineClobbers
    (context: string)
    (liveInputRegs: Set<Reg>)
    (calleeSavedToPreserve: Set<Reg>)
    (isContextSwitch: bool)
    (effects: RegEffect list) : PostRaError list =

    let errs = ResizeArray<PostRaError>()
    let unconsumedInputs = HashSet<Reg>(liveInputRegs)
    let clobberedBeforeRead = Dictionary<Reg, int>()
    let mutable pushStack : Reg list = []
    let savedDepth = Dictionary<Reg, int>()
    let dirtyCalleeSaved = HashSet<Reg>()
    let reportedUnrestored = HashSet<Reg>()
    let mutable seenCall = false

    let depthOf (r: Reg) =
        match savedDepth.TryGetValue r with
        | true, d -> d
        | false, _ -> 0

    for eff in effects do
        // 1. Check reads against live inputs that were clobbered before being consumed
        if not seenCall then
            for r in eff.Reads do
                match clobberedBeforeRead.TryGetValue r with
                | true, clobStep ->
                    errs.Add(ClobberedLiveInputBeforeRead(context, r, clobStep, eff.Step))
                | false, _ ->
                    unconsumedInputs.Remove r |> ignore

        // 2. Pushes save registers (do NOT consume live inputs; increment save depth)
        for r in eff.Pushes do
            pushStack <- r :: pushStack
            savedDepth.[r] <- depthOf r + 1

        // 3. Writes check both live-input clobbering and callee-saved preservation
        for r in eff.Writes do
            if not seenCall && unconsumedInputs.Contains r && not (clobberedBeforeRead.ContainsKey r) then
                clobberedBeforeRead.[r] <- eff.Step
            if Set.contains r calleeSavedToPreserve then
                if depthOf r = 0 then
                    if reportedUnrestored.Add r then
                        errs.Add(UnrestoredCalleeSaved(context, r))
                else
                    dirtyCalleeSaved.Add r |> ignore

        // 4. Context switches clobber ALL callee-saved registers on the foreign stack
        if isContextSwitch && (eff.IsContextSwitch || eff.Note = "ret" || (eff.Writes |> List.contains Reg.SP)) then
            for r in calleeSavedToPreserve do
                if depthOf r = 0 then
                    if reportedUnrestored.Add r then
                        errs.Add(UnrestoredCalleeSaved(context, r))
                else
                    dirtyCalleeSaved.Add r |> ignore

        // 5. Call boundary ends argument-staging phase
        if eff.IsCall then
            seenCall <- true

        // 6. Pops restore saved registers
        for r in eff.Pops do
            match pushStack with
            | top :: rest when top = r ->
                pushStack <- rest
                let d = max 0 (depthOf r - 1)
                savedDepth.[r] <- d
                if d = 0 then dirtyCalleeSaved.Remove r |> ignore
            | _ ->
                // Mismatched pop
                if depthOf r > 0 then
                    savedDepth.[r] <- depthOf r - 1
                    if savedDepth.[r] = 0 then dirtyCalleeSaved.Remove r |> ignore
                pushStack <- r :: pushStack

    // If this is a context switch, verify every callee-saved reg was saved+restored at least once
    if isContextSwitch then
        // Re-scan: did every callee-saved reg appear in both Pushes and Pops?
        let pushedSet = HashSet<Reg>()
        let poppedSet = HashSet<Reg>()
        for eff in effects do
            for r in eff.Pushes do pushedSet.Add r |> ignore
            for r in eff.Pops do poppedSet.Add r |> ignore
        for r in calleeSavedToPreserve do
            if not (pushedSet.Contains r && poppedSet.Contains r) then
                if reportedUnrestored.Add r then
                    errs.Add(UnrestoredCalleeSaved(context, r))

    for r in dirtyCalleeSaved do
        if reportedUnrestored.Add r then
            errs.Add(UnrestoredCalleeSaved(context, r))

    if not pushStack.IsEmpty then
        errs.Add(UnbalancedPushPop(context, pushStack))

    errs |> Seq.toList
